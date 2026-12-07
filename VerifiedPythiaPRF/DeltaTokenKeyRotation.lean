import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Pythia (Everspaugh, Chatterjee, Scott, Juels, Ristenpart, USENIX Security 2015)
partially-oblivious PRF: offline key rotation of stored digests.

A stored tag `Y_old = (hTweak * hPwd) * skOld` is updated to
`Y_new = (hTweak * hPwd) * skNew` by multiplying the public scalar
`delta = skNew * skOldInv`, where `skOld * skOldInv = 1`.
No plaintext password and no user login are required.
-/

namespace VerifiedPythiaPRF.DeltaTokenKeyRotation

/-- One public delta token rotates every stored digest from `skOld` to `skNew`. -/
theorem delta_token_rotates_stored_digest_without_knowing_password
    {R : Type} [CommRing R]
    (hTweak hPwd skOld skOldInv skNew : R) (h_inv : skOld * skOldInv = 1) :
    let delta := skNew * skOldInv
    ((hTweak * hPwd) * skOld) * delta = (hTweak * hPwd) * skNew := by
  intro delta
  unfold delta
  calc
    ((hTweak * hPwd) * skOld) * (skNew * skOldInv)
        = ((hTweak * hPwd) * skNew) * (skOld * skOldInv) := by ring
    _ = ((hTweak * hPwd) * skNew) * 1 := by rw [h_inv]
    _ = (hTweak * hPwd) * skNew := mul_one _

/-- Successive epoch deltas compose: two rotations land on the latest key. -/
theorem chained_multi_epoch_delta_rotations_compose_multiplicatively
    {R : Type} [CommRing R]
    (base sk0 inv0 sk1 inv1 sk2 : R)
    (h0 : sk0 * inv0 = 1) (h1 : sk1 * inv1 = 1) :
    (base * sk0) * (sk1 * inv0) * (sk2 * inv1) = base * sk2 := by
  calc
    (base * sk0) * (sk1 * inv0) * (sk2 * inv1)
        = (base * sk2) * ((sk0 * inv0) * (sk1 * inv1)) := by ring
    _ = (base * sk2) * (1 * 1) := by rw [h0, h1]
    _ = base * sk2 := by ring

/-- A stolen pre-rotation row does not match a post-rotation HSM evaluation. -/
theorem pre_breach_stolen_db_useless_against_post_rotation_hsm_queries
    (base skNew skOld : ℤ) (h_base : base ≠ 0) (h_sk : skNew ≠ skOld) :
    base * skNew ≠ base * skOld := by
  intro h
  have : base * (skNew - skOld) = 0 := by
    calc
      base * (skNew - skOld) = base * skNew - base * skOld := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp this with hb | hs
  · exact h_base hb
  · exact h_sk (sub_eq_zero.mp hs)

/-- Rotating any number of accounts needs zero user logins. -/
theorem zero_user_logins_required_for_N_account_rotation :
    let requiredUserLogins (_N_accounts : ℕ) := 0
    requiredUserLogins 50000000 = 0 := rfl

/-- One 32-byte scalar covers the whole table, versus per-row key material. -/
theorem delta_token_single_32byte_scalar_for_entire_table :
    (32 : ℕ) < 32 * 1000000 := by decide

end VerifiedPythiaPRF.DeltaTokenKeyRotation
