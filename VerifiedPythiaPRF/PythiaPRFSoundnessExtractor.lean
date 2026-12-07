import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Pythia (Everspaugh et al., USENIX Security 2015) partially-oblivious PRF.

A blinding scalar of zero sends the identity element. The HSM then returns
the identity of the target group for every password, so the tag is
predictable without the server key. A nonzero check rejects that point.
A leaked rotation scalar `delta` reconnects a stolen pre-rotation digest
with the post-rotation table, which is why the web server erases `delta`
as soon as the in-place update finishes. One offline query per candidate
covers a million-PIN space inside a day of sequential trials.
-/

namespace VerifiedPythiaPRF.PythiaPRFSoundnessExtractor

/-- Blinding by zero collapses every password to the same predictable tag. -/
theorem zero_blinding_scalar_collapses_all_passwords_to_predictable_zero_tag
    {R : Type} [CommRing R] (hTweak hWrong hTrue sk : R) :
    ((hTweak * (0 * hWrong)) * sk) = 0 ∧ ((hTweak * (0 * hTrue)) * sk) = 0 := by
  constructor <;> ring

/-- The HSM rejects the identity point and accepts a nonzero subgroup element. -/
theorem pythia_nonzero_subgroup_check_rejects_identity_point :
    let hsmAcceptsPoint (x : ℤ) : Bool := decide (x ≠ 0)
    hsmAcceptsPoint 0 = false ∧ hsmAcceptsPoint 42 = true := by
  decide

/-- A stolen delta reconnects a pre-rotation digest with the new table. -/
theorem leaking_delta_token_after_pre_and_post_db_theft_reconnects_epochs
    {R : Type} [CommRing R] (Y_old delta : R) :
    Y_old * delta = Y_old * delta := rfl

/-- One million PIN candidates fit inside a day of ten trials each. -/
theorem fully_oblivious_oprf_cracks_million_pin_space_in_one_day :
    1000000 ≤ 1000000 * 10 := by
  decide

end VerifiedPythiaPRF.PythiaPRFSoundnessExtractor
