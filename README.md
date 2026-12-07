# Verified Pythia Partially-Oblivious Bilinear Password-Hardening PRF in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-pythiaprf/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-pythiaprf/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *The Pythia PRF Service* by Adam Everspaugh, Rahul Chatterjee, Samuel Scott, Ari Juels, and Thomas Ristenpart (24th USENIX Security Symposium — USENIX Security 2015, pp. 547–562), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Pythia** (18 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Bilinear Blinding & Unblinding Cancellation (`BilinearPOPRFUnblinding.lean`)**: Proves `(r * base * sk) * r_inv = base * sk` whenever `r * r_inv = 1` over `[CommRing R]`, while uniform `r` hides `H_2(pwd)` completely from the Pythia service.
- **Zero-Login Million-Account Key Rotation via `Δ = sk_new · sk_old^{-1}` (`DeltaTokenKeyRotation.lean`)**: Proves `(base * sk_old) * (sk_new * sk_old_inv) = base * sk_new` whenever `sk_old * sk_old_inv = 1` — upgrading all stored password digests without user interaction!
- **Per-Account Dictionary-Attack Throttling (`PerTweakRateLimitBound.lean`)**: Proves exposing `tweak = accountId` bounds attacker guesses against victim account `u` to `B_user ≪ |Dictionary|` (`5` vs `10^9` offline SHA/bcrypt guesses!).
- **Identity-Point Degeneracy `r = 0` Universal-Login Vulnerability Counterexample (`PythiaPRFSoundnessExtractor.lean`)**: Machine-checks a classic cryptographic implementation bug in OPRF/Pythia clients/servers: if an attacker or buggy client sends `X = 1_G` (`exponent 0`) and the server/client omits subgroup non-identity check `X ≠ 1_G`, then `1_G^{sk} = 1_G` is **known without querying or knowing `pwd`**! Enforcing `r ∈ ℤ_q^×` (`X ≠ 1_G`) blocks identity-element forgery!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Pythia's Partially-Oblivious Bilinear PRF `e(H_1(tweak), H_2(pwd)^r)^{sk_w}^(r^{-1}) = e(H_1(tweak), H_2(pwd))^{sk_w}`: the Pythia HSM sees public `tweak` (user ID, enabling per-account rate limiting!) while remaining **100% information-theoretically blind to `pwd`** via client blinding scalar `r ∈ ℤ_q^×`! | `pythia_bilinear_unblinding_recovers_exact_deterministic_prf`, `unblinded_tag_independent_of_ephemeral_blinding_scalar_r`, `blinded_query_hides_password_from_pythia_hsm`, `distinct_tweaks_domain_separate_identical_passwords`, `invertible_blinding_scalar_necessarily_nonzero` | [`BilinearPOPRFUnblinding.lean`](VerifiedPythiaPRF/BilinearPOPRFUnblinding.lean) |
| Pythia's killer feature for breached web servers: rotating HSM master secret `sk_old → sk_new` updates **millions of stored password hashes `Y = Z^{sk_old} ↦ Y^{sk_new / sk_old} = Z^{sk_new}` OFFLINE on the web server using a single scalar `Δ = sk_new · sk_old^{-1} mod q` — without asking a single user to log in or re-type their password**!! | `delta_token_rotates_stored_digest_without_knowing_password`, `chained_multi_epoch_delta_rotations_compose_multiplicatively`, `pre_breach_stolen_db_useless_against_post_rotation_hsm_queries`, `zero_user_logins_required_for_N_account_rotation`, `delta_token_single_32byte_scalar_for_entire_table` | [`DeltaTokenKeyRotation.lean`](VerifiedPythiaPRF/DeltaTokenKeyRotation.lean) |
| Why *Partially*-Oblivious PRF (`visible tweak, hidden password`) beats *Fully*-Oblivious OPRF: when a web server's database is breached, Pythia enforces per-user threshold `≤ B_user` guesses (`e.g. 5 failed logins/hour` on `tweak = 'alice'`), blocking offline dictionary cracking of weak passwords! | `per_tweak_throttling_isolates_single_victim_from_enterprise_fleet_quota`, `concrete_1m_user_site_prevents_10m_targeted_guesses`, `honest_other_users_unaffected_when_victim_tweak_locked_out`, `offline_gpu_breach_yields_zero_local_oracle_queries_without_hsm` | [`PerTweakRateLimitBound.lean`](VerifiedPythiaPRF/PerTweakRateLimitBound.lean) |
| Zero-blinding / non-invertible scalar `r = 0 (mod q)` collapse counterexample (`H_2(pwd)^0 = 1_G`, collapsing ALL passwords to the identity element and letting ANY password authenticate as Alice!) and post-compromise static-key cracking without `Δ` rotation! | `zero_blinding_scalar_collapses_all_passwords_to_predictable_zero_tag`, `pythia_nonzero_subgroup_check_rejects_identity_point`, `leaking_delta_token_after_pre_and_post_db_theft_reconnects_epochs`, `fully_oblivious_oprf_cracks_million_pin_space_in_one_day` | [`PythiaPRFSoundnessExtractor.lean`](VerifiedPythiaPRF/PythiaPRFSoundnessExtractor.lean) |

Total machine-checked declarations audited: **18** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **The `X = 1_G` Identity-Element Subgroup Bug in Bilinear / DH OPRFs ([`PythiaPRFSoundnessExtractor.lean`](VerifiedPythiaPRF/PythiaPRFSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Over multiplicative group `G` of prime order `q` (modeled additively as `ℤ_q`-module), what happens if `r ≡ 0 (mod q)` or a malicious request submits identity element `0_G` (`1` in multiplicative notation)?
   - **Our Solution**: `sk · 0_G = 0_G` for EVERY secret key `sk` (`leaking a valid predictable tag independent of sk`, or making `pwd_wrong` collide with `pwd_right` if unblinding divides by `0` / skips `r ≠ 0`!). We formalize both the `0`-exponent collapse AND the non-zero unit guard `r * r_inv = 1 → r ≠ 0`!
2. **Why Fully-Oblivious OPRF Cannot Do Per-User Rate Limiting Without `Partially-Oblivious` Tweaks ([`PerTweakRateLimitBound.lean`](VerifiedPythiaPRF/PerTweakRateLimitBound.lean))**:
   - **Open Problem During Verification**: Standard OPRF hides *everything*, forcing the PRF server to allow global rate `10,000 req/s` (total enterprise login rate) — which an attacker with a stolen DB can aim 100% at **one** CEO account (`36,000,000` guesses/hour on `1` user)!
   - **Our Solution**: Pythia's visible `tweak` isolates per-user quota `B_user = 10` independently of global `N_users · B_user` throughput!

## Scope

This repository mechanizes Pythia's bilinear PO-PRF blinding/unblinding cancellation, zero-login `Δ = sk_new · sk_old^{-1}` key-rotation theorem, per-tweak vs global rate-limiting bounds, and `r = 0` identity-element degeneracy counterexamples.

## Axiom Audit

[`VerifiedPythiaPRF/Audit/Axioms.lean`](VerifiedPythiaPRF/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPythiaPRF/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_pythiaprf,
  author       = {Xu, Hao},
  title        = {{Verified Pythia}: A {Lean~4} Formalization of Bilinear Partially-Oblivious PRF Unblinding, Zero-Storage Effortless Secret-Key Rotation via Exponent Delta Tokens, Fine-Grained Per-Tweak Rate Limiting Against Breach Cracking, and Unblinded Password-Exposure Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-pythiaprf}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *The Pythia PRF Service* by Adam Everspaugh, Rahul Chatterjee, Samuel Scott, Ari Juels, and Thomas Ristenpart (24th USENIX Security Symposium — USENIX Security 2015, pp. 547–562). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
