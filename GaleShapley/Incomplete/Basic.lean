import GaleShapley.Basic

/-!

# Incomplete preference lists

  In the rest of the library every man ranks every woman and every woman ranks every man.
  Here a person may leave some people off their list. Someone who is not on your list
  is *unacceptable*: you would rather stay single than be matched with them.

  We keep the complete rankings `mPref` and `wPref` of `GaleShapley.Basic` and add two
  relations saying who is on whose list:

  * `mAcc m w`: woman `w` is on the list of man `m`;
  * `wAcc w m`: man `m` is on the list of woman `w`.

  How a person ranks the people who are not on their list never matters.

  A matching is stable for these lists (`isStableIncomplete`) when

  * it is individually rational (`isIndividuallyRational`): every matched pair is on
    each other's list, and
  * it has no blocking pair (`isBlockingPair`): no man and woman who are on each other's
    lists and who would both rather be together than keep what they have.

  When everybody is on everybody's list this is `isStableMatching`
  (`isStableIncomplete_complete`).

  This file has the definitions and the lemmas every later file needs: the two sides can
  be swapped (`isStableIncomplete_inverse`), and a blocking pair can be stated without
  `unbotD` (`isUnstablePair_iff`).

-/
namespace GaleShapley

open Classical
noncomputable section

export WithBot (some)

variable {M W: Type} [Fintype M] [Fintype W]
  (mPref: Pref M W)
  (wPref: Pref W M)
  (mAcc: M → W → Prop)
  (wAcc: W → M → Prop)

/- Every matched pair is on each other's list. -/
def isIndividuallyRational (matching: Matching M W): Prop :=
  ∀ m, ∀ w, matching m = some w → mAcc m w ∧ wAcc w m

/- `m` and `w` are on each other's lists, and each of them is single or likes the other
   more than their partner. -/
def isBlockingPair (matching: Matching M W) (m: M) (w: W): Prop :=
  mAcc m w ∧ wAcc w m ∧ isUnstablePair mPref wPref matching m w

/- Stability for incomplete lists. -/
def isStableIncomplete (matching: Matching M W): Prop :=
  isIndividuallyRational mAcc wAcc matching ∧
  ∀ m, ∀ w, ¬ (isBlockingPair mPref wPref mAcc wAcc matching m w)

/- With complete lists, stability for incomplete lists is `isStableMatching`. -/
theorem isStableIncomplete_complete (matching: Matching M W):
    isStableIncomplete mPref wPref (fun _ _ => True) (fun _ _ => True) matching ↔
      isStableMatching mPref wPref matching := by
  simp [isStableIncomplete, isIndividuallyRational, isBlockingPair, isStableMatching]

/- `isUnstablePair` without `unbotD`: `m` likes `w` more than his partner, if he has one,
   and `w` likes `m` more than her partner, if she has one. -/
theorem isUnstablePair_iff (matching: Matching M W) (m: M) (w: W):
    isUnstablePair mPref wPref matching m w ↔
      (∀ w', matching m = some w' → (mPref m).symm w < (mPref m).symm w') ∧
      (∀ m', matching⁻¹ w = some m' → (wPref w).symm m < (wPref w).symm m') := by
  unfold isUnstablePair
  apply and_congr
  · cases h: matching m <;> simp
  · cases h: matching⁻¹ w <;> simp

/- Swapping the two sides: `(w, m)` is unstable for the inverse matching exactly when
   `(m, w)` is unstable for the matching. -/
theorem isUnstablePair_inverse (matching: Matching M W) (m: M) (w: W):
    isUnstablePair wPref mPref matching⁻¹ w m ↔ isUnstablePair mPref wPref matching m w := by
  unfold isUnstablePair
  rw [inverseInvolution]
  exact and_comm

theorem isIndividuallyRational_inverse (matching: Matching M W):
    isIndividuallyRational wAcc mAcc matching⁻¹ ↔ isIndividuallyRational mAcc wAcc matching := by
  unfold isIndividuallyRational
  constructor
  · intro h m w hmw
    exact (h w m (inverseProperty.mp hmw)).symm
  · intro h w m hwm
    exact (h m w (inverseProperty.mpr hwm)).symm

theorem isBlockingPair_inverse (matching: Matching M W) (m: M) (w: W):
    isBlockingPair wPref mPref wAcc mAcc matching⁻¹ w m ↔
      isBlockingPair mPref wPref mAcc wAcc matching m w := by
  unfold isBlockingPair
  rw [isUnstablePair_inverse]
  tauto

/- Stability does not depend on which side we call the men. -/
theorem isStableIncomplete_inverse (matching: Matching M W):
    isStableIncomplete wPref mPref wAcc mAcc matching⁻¹ ↔
      isStableIncomplete mPref wPref mAcc wAcc matching := by
  unfold isStableIncomplete
  rw [isIndividuallyRational_inverse]
  apply and_congr_right
  intro _
  constructor
  · intro h m w hb
    exact h w m ((isBlockingPair_inverse mPref wPref mAcc wAcc matching m w).mpr hb)
  · intro h w m hb
    exact h m w ((isBlockingPair_inverse mPref wPref mAcc wAcc matching m w).mp hb)

/- In a stable matching, a woman's partner is on her list and she is on his. -/
theorem isIndividuallyRational_inv {matching: Matching M W}
    (h: isIndividuallyRational mAcc wAcc matching) {m: M} {w: W}
    (hw: matching⁻¹ w = some m): mAcc m w ∧ wAcc w m :=
  h m w (inverseProperty.mpr hw)

end

end GaleShapley
