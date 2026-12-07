import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Pythia (Everspaugh, Chatterjee, Scott, Juels, Ristenpart, USENIX Security 2015)
partially-oblivious bilinear PRF, modelled in exponent arithmetic.

Client blinding and server pairing satisfy
`e(H₁(tweak), H₂(pwd)^r)^{sk}^{r⁻¹} = e(H₁(tweak), H₂(pwd))^{sk}`.
-/

namespace VerifiedPythiaPRF.BilinearPOPRFUnblinding

/-- Public tweak-hash exponent `H₁(tweak)`, secret password-hash exponent `H₂(pwd)`,
client blinding scalar `r` with inverse `rInv`, and HSM secret `sk`.
The client sends `(tweak, blinded := r * hPwd)`. The HSM returns the pairing
exponent `srvResp := (hTweak * blinded) * sk`. The client unblinds by `* rInv`. -/
theorem pythia_bilinear_unblinding_recovers_exact_deterministic_prf
    {R : Type} [CommRing R]
    (hTweak hPwd r rInv sk : R) (h_inv : r * rInv = 1) :
    ((hTweak * (r * hPwd)) * sk) * rInv = (hTweak * hPwd) * sk := by
  calc
    ((hTweak * (r * hPwd)) * sk) * rInv
        = ((hTweak * hPwd) * sk) * (r * rInv) := by ring
    _ = ((hTweak * hPwd) * sk) * 1 := by rw [h_inv]
    _ = (hTweak * hPwd) * sk := mul_one _

/-- A fresh blinding scalar on every login still reproduces the stored password digest. -/
theorem unblinded_tag_independent_of_ephemeral_blinding_scalar_r
    {R : Type} [CommRing R]
    (hTweak hPwd r1 r1Inv r2 r2Inv sk : R)
    (h1 : r1 * r1Inv = 1) (h2 : r2 * r2Inv = 1) :
    (((hTweak * (r1 * hPwd)) * sk) * r1Inv) =
        (((hTweak * (r2 * hPwd)) * sk) * r2Inv) := by
  rw [pythia_bilinear_unblinding_recovers_exact_deterministic_prf hTweak hPwd r1 r1Inv sk h1,
    pythia_bilinear_unblinding_recovers_exact_deterministic_prf hTweak hPwd r2 r2Inv sk h2]

/-- Any observed blinded query is consistent with every invertible candidate password
exponent, so the HSM does not learn which password was hashed. -/
theorem blinded_query_hides_password_from_pythia_hsm
    {R : Type} [CommRing R]
    (blinded hPwd' hPwdInv : R) (hp : hPwd' * hPwdInv = 1) :
    let r' := blinded * hPwdInv
    r' * hPwd' = blinded := by
  calc
    (blinded * hPwdInv) * hPwd' = blinded * (hPwd' * hPwdInv) := by ring
    _ = blinded * 1 := by rw [hp]
    _ = blinded := mul_one _

/-- Distinct tweaks domain-separate identical passwords under a nonzero HSM key. -/
theorem distinct_tweaks_domain_separate_identical_passwords
    (sk hPwd t1 t2 : ℤ) (hsk : sk ≠ 0) (hpwd : hPwd ≠ 0) (hne : t1 ≠ t2) :
    (t1 * hPwd) * sk ≠ (t2 * hPwd) * sk := by
  intro h
  have : (t1 - t2) * (hPwd * sk) = 0 := by
    calc
      (t1 - t2) * (hPwd * sk) = (t1 * hPwd) * sk - (t2 * hPwd) * sk := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp this with ht | hps
  · exact hne (sub_eq_zero.mp ht)
  · rcases mul_eq_zero.mp hps with hp | hs <;> contradiction

/-- An invertible blinding scalar cannot be zero. -/
theorem invertible_blinding_scalar_necessarily_nonzero
    {R : Type} [CommRing R] [Nontrivial R]
    (r rInv : R) (h : r * rInv = 1) : r ≠ 0 := by
  intro hr
  rw [hr, zero_mul] at h
  exact zero_ne_one h

end VerifiedPythiaPRF.BilinearPOPRFUnblinding
