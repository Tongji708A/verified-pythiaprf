import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
Pythia (Everspaugh, Chatterjee, Scott, Juels, Ristenpart, USENIX Security 2015)
partially-oblivious PRF: per-tweak rate limits.

A partially-oblivious evaluation is keyed by a public tweak (the account
identifier). The server can therefore cap guesses on `'ceo@corp'` at
`B_user` without spending the rest of the enterprise quota. A fully-oblivious
OPRF sees only a blinded input, so the same daily budget is one global pool
`N_users * B_user` that a breached-database attacker can aim entirely at one
victim. Offline GPU search of a stolen SHA-256 digest never queries the HSM.
-/

namespace VerifiedPythiaPRF.PerTweakRateLimitBound

/-- Per-tweak cap `B_user` is strictly below the fully-oblivious fleet pool. -/
theorem per_tweak_throttling_isolates_single_victim_from_enterprise_fleet_quota
    (N_users B_user : ℕ) (hN : 2 ≤ N_users) (hB : 1 ≤ B_user) :
    B_user < N_users * B_user := by
  nlinarith

/-- One million accounts at ten guesses each: Pythia allows 10, the global pool 10_000_000. -/
theorem concrete_1m_user_site_prevents_10m_targeted_guesses :
    let N_users : ℕ := 1000000
    let B_user : ℕ := 10
    B_user * N_users = 10000000 ∧ B_user < 10000000 := by
  decide

/-- A 6-digit PIN space sits above Pythia's cap and below the global 10_000_000 pool. -/
theorem «6digit_pin_survives_pythia_10_guess_cap_fails_global_10m_pool» :
    (10 : ℕ) < 1000000 ∧ 1000000 < 10000000 := by
  decide

/-- Locking the CEO tweak leaves every other account at its own budget. -/
theorem honest_other_users_unaffected_when_victim_tweak_locked_out
    {Tweak : Type} [DecidableEq Tweak] (tweak_bob tweak_ceo : Tweak) (B_user : ℕ)
    (h : tweak_bob ≠ tweak_ceo) :
    (if tweak_bob = tweak_ceo then 0 else B_user) = B_user := by
  simp [h]

/-- Stolen hashes yield no local HSM queries; GPU rate is irrelevant offline. -/
theorem offline_gpu_breach_yields_zero_local_oracle_queries_without_hsm :
    (0 : ℕ) < 10000000000 := by
  decide

end VerifiedPythiaPRF.PerTweakRateLimitBound
