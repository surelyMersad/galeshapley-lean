import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import GaleShapley.Incomplete.Basic

/-!

# Incomplete lists as complete lists with dummies

  The Gale-Shapley algorithm of `GaleShapley.Basic` wants complete lists. This file turns
  a market with incomplete lists into a market with complete lists, in such a way that
  the stable matchings of the two markets are the same.

  ## The padded market

  We add one new woman for every man. The men are still `M`, the women are `W ⊕ M`:
  `Sum.inl w` is the real woman `w`, and `Sum.inr m` is the *dummy* of man `m`. Being
  matched with your own dummy stands for staying single.

  The lists of the padded market are complete:

  * Man `m` (`padMPref`) puts first the real women who are on his list and have him on
    theirs, in his original order; then his own dummy; then everybody else.
  * A real woman (`padWPref`) keeps the list she had.
  * The dummy of `m` (`padWPref`) puts `m` first.

  The lists are built by sorting by a number (`sortByKey`). After the three facts about
  a man's padded list (`padMPref_inl_lt_inl`, `padMPref_inl_lt_dummy`,
  `padMPref_dummy_lt_inl` with `padMPref_dummy_lt_inr`) and the one fact about a dummy's
  list (`padWPref_dummy_lt`), nothing else looks at how the lists were built.

  ## Moving matchings between the two markets

  * `liftMatching` takes a matching of the original market to the padded market: a single
    man gets his dummy.
  * `projMatching` takes a matching of the padded market back: a man whose partner is not
    a real woman becomes single.

  ## What is proved

  * `liftMatching_stable`: a matching that is stable for the incomplete lists lifts to a
    stable matching of the padded market.
  * `projMatching_stable`: a stable matching of the padded market projects to a matching
    that is stable for the incomplete lists.
  * `projMatching_liftMatching`: lifting and then projecting gives the matching back.

-/
namespace GaleShapley

open Classical
noncomputable section

export WithBot (some)

variable {M W: Type} [Fintype M] [Fintype W]

/- The list of a finite type sorted by an injective key: the smaller the key, the earlier
   the position. -/
def sortByKey {α: Type} [Fintype α] (key: α → ℕ) (inj: Function.Injective key):
    Fin (Fintype.card α) ≃ α :=
  letI: LinearOrder α := LinearOrder.lift' key inj
  (Fintype.orderIsoFinOfCardEq α rfl).toEquiv

/- In the sorted list, `x` is before `y` exactly when the key of `x` is smaller. -/
theorem sortByKey_symm_lt_iff {α: Type} [Fintype α] (key: α → ℕ)
    (inj: Function.Injective key) (x y: α):
    (sortByKey key inj).symm x < (sortByKey key inj).symm y ↔ key x < key y := by
  letI: LinearOrder α := LinearOrder.lift' key inj
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.lt_iff_lt

variable
  (mPref: Pref M W)
  (wPref: Pref W M)
  (mAcc: M → W → Prop)
  (wAcc: W → M → Prop)

/- The key that sorts the padded list of man `m`. From small to large: the real women who
   are on his list and have him on theirs, in his original order; his own dummy; the
   other real women; the other dummies. -/
def padMKey (m: M): W ⊕ M → ℕ
  | Sum.inl w =>
      if mAcc m w ∧ wAcc w m then (mPref m).symm w
      else Fintype.card W + 1 + (mPref m).symm w
  | Sum.inr m' =>
      if m' = m then Fintype.card W
      else 2 * Fintype.card W + 1 + Fintype.equivFin M m'

/- Two different women of the padded market have different keys. -/
theorem padMKey_injective (m: M): Function.Injective (padMKey mPref mAcc wAcc m) := by
  intro x y h
  rcases x with w | m1 <;> rcases y with w' | m2
  · have := ((mPref m).symm w).isLt
    have := ((mPref m).symm w').isLt
    have eq: ((mPref m).symm w: ℕ) = (mPref m).symm w' := by
      simp only [padMKey] at h
      split_ifs at h <;> omega
    rw [(mPref m).symm.injective (Fin.ext eq)]
  · have := ((mPref m).symm w).isLt
    simp only [padMKey] at h
    split_ifs at h <;> omega
  · have := ((mPref m).symm w').isLt
    simp only [padMKey] at h
    split_ifs at h <;> omega
  · simp only [padMKey] at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · omega
    · omega
    · have eq: (Fintype.equivFin M m1: ℕ) = Fintype.equivFin M m2 := by omega
      rw [(Fintype.equivFin M).injective (Fin.ext eq)]

/- The complete list of man `m` in the padded market. -/
def padMPref: Pref M (W ⊕ M) :=
  fun m => sortByKey (padMKey mPref mAcc wAcc m) (padMKey_injective mPref mAcc wAcc m)

/- Man `m` ranks `x` before `y` exactly when the key of `x` is smaller. Only the facts
   below use this. -/
theorem padMPref_symm_lt_iff (m: M) (x y: W ⊕ M):
    (padMPref mPref mAcc wAcc m).symm x < (padMPref mPref mAcc wAcc m).symm y ↔
      padMKey mPref mAcc wAcc m x < padMKey mPref mAcc wAcc m y :=
  sortByKey_symm_lt_iff _ _ x y

/- First fact about a man's padded list: two real women who are on his list and have him
   on theirs are in the same order as in his original list. -/
theorem padMPref_inl_lt_inl {m: M} {w w': W}
    (hw: mAcc m w ∧ wAcc w m) (hw': mAcc m w' ∧ wAcc w' m):
    (padMPref mPref mAcc wAcc m).symm (Sum.inl w) <
        (padMPref mPref mAcc wAcc m).symm (Sum.inl w') ↔
      (mPref m).symm w < (mPref m).symm w' := by
  rw [padMPref_symm_lt_iff]
  simp only [padMKey, hw, hw', and_self, if_true, Fin.lt_def]

/- Second fact: such a woman is before his dummy. -/
theorem padMPref_inl_lt_dummy {m: M} {w: W} (hw: mAcc m w ∧ wAcc w m):
    (padMPref mPref mAcc wAcc m).symm (Sum.inl w) <
      (padMPref mPref mAcc wAcc m).symm (Sum.inr m) := by
  rw [padMPref_symm_lt_iff]
  simp only [padMKey, hw, and_self, if_true]
  exact ((mPref m).symm w).isLt

/- Third fact, for real women: his dummy is before every other real woman. -/
theorem padMPref_dummy_lt_inl {m: M} {w: W} (hw: ¬ (mAcc m w ∧ wAcc w m)):
    (padMPref mPref mAcc wAcc m).symm (Sum.inr m) <
      (padMPref mPref mAcc wAcc m).symm (Sum.inl w) := by
  rw [padMPref_symm_lt_iff]
  simp only [padMKey, hw, if_true, if_false]
  omega

/- Third fact, for dummies: his dummy is before the dummy of every other man. -/
theorem padMPref_dummy_lt_inr {m m': M} (h: m' ≠ m):
    (padMPref mPref mAcc wAcc m).symm (Sum.inr m) <
      (padMPref mPref mAcc wAcc m).symm (Sum.inr m') := by
  rw [padMPref_symm_lt_iff]
  simp only [padMKey, h, if_true, if_false]
  omega

/- The key that sorts the list of the dummy of `m`: `m` first, then the other men. -/
def dummyKey (m: M): M → ℕ :=
  fun m' => if m' = m then 0 else 1 + Fintype.equivFin M m'

/- Two different men have different keys. -/
theorem dummyKey_injective (m: M): Function.Injective (dummyKey m) := by
  intro m1 m2 h
  simp only [dummyKey] at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · omega
  · omega
  · have eq: (Fintype.equivFin M m1: ℕ) = Fintype.equivFin M m2 := by omega
    rw [(Fintype.equivFin M).injective (Fin.ext eq)]

/- The complete lists of the women in the padded market: a real woman keeps her list, and
   the dummy of `m` puts `m` first. -/
def padWPref: Pref (W ⊕ M) M :=
  fun x => match x with
    | Sum.inl w => wPref w
    | Sum.inr m => sortByKey (dummyKey m) (dummyKey_injective m)

/- A real woman keeps her list. -/
@[simp]
theorem padWPref_inl (w: W): padWPref wPref (Sum.inl w) = wPref w := rfl

/- The one fact about a dummy's list: the dummy of `m` likes `m` more than any other
   man. -/
theorem padWPref_dummy_lt {m m': M} (h: m' ≠ m):
    (padWPref wPref (Sum.inr m)).symm m < (padWPref wPref (Sum.inr m)).symm m' := by
  simp only [padWPref]
  rw [sortByKey_symm_lt_iff]
  simp only [dummyKey, h, if_true, if_false]
  omega

/- Lift a matching to the padded market: a matched man keeps his partner, and a single
   man is matched with his dummy. -/
def liftMatching (f: Matching M W): Matching M (W ⊕ M) where
  matching := fun m => match f m with
    | ⊥ => some (Sum.inr m)
    | some w => some (Sum.inl w)
  matchingCondition := by
    unfold isMatching
    intro m1 m2 _ h
    cases h1: f m1 <;> cases h2: f m2 <;> simp [h1, h2] at h
    · exact h
    · rw [h] at h1
      exact matchingCondition' h1 h2

/- In the lift, a single man is matched with his dummy. -/
theorem liftMatching_of_bot {f: Matching M W} {m: M} (h: f m = ⊥):
    liftMatching f m = some (Sum.inr m) := by
  simp [liftMatching, h]

/- In the lift, a matched man keeps his partner. -/
theorem liftMatching_of_some {f: Matching M W} {m: M} {w: W} (h: f m = some w):
    liftMatching f m = some (Sum.inl w) := by
  simp [liftMatching, h]

/- Forget a dummy partner: a real woman stays, anything else becomes "single". -/
def dropDummy (x: WithBot (W ⊕ M)): WithBot W :=
  match x with
  | some (Sum.inl w) => some w
  | _ => ⊥

/- What is left is `w` exactly when the partner was the real woman `w`. -/
omit [Fintype M] [Fintype W] in
theorem dropDummy_eq_some {x: WithBot (W ⊕ M)} {w: W}:
    dropDummy x = some w ↔ x = some (Sum.inl w) := by
  cases x with
  | bot => simp [dropDummy]
  | coe x => rcases x with w' | m' <;> simp [dropDummy]

/- Project a matching of the padded market to the original market: a man matched with a
   real woman keeps her, and every other man is single. -/
def projMatching (f': Matching M (W ⊕ M)): Matching M W where
  matching := fun m => dropDummy (f' m)
  matchingCondition := by
    unfold isMatching
    intro m1 m2 ⟨w, hw⟩ h
    rw [hw] at h
    exact matchingCondition' (dropDummy_eq_some.mp h) (dropDummy_eq_some.mp hw)

/- A man has a partner in the projection exactly when she was his partner in the padded
   market. -/
theorem projMatching_eq_some {f': Matching M (W ⊕ M)} {m: M} {w: W}:
    projMatching f' m = some w ↔ f' m = some (Sum.inl w) :=
  dropDummy_eq_some

/- Lifting a matching and then projecting it gives the matching back. -/
theorem projMatching_liftMatching (f: Matching M W): projMatching (liftMatching f) = f := by
  apply matching_coe_injective
  funext m
  cases h: f m with
  | bot =>
    change dropDummy (liftMatching f m) = ⊥
    rw [liftMatching_of_bot h]
    rfl
  | coe w => exact projMatching_eq_some.mpr (liftMatching_of_some h)

/- In a stable matching of the padded market, every man is matched with his own dummy or
   with a real woman who is on his list and has him on hers. Otherwise he and his dummy
   would both rather be together: he ranks her above everything else, and she ranks him
   first. -/
theorem stablePartner {f': Matching M (W ⊕ M)}
    (hf': isStableMatching (padMPref mPref mAcc wAcc) (padWPref wPref) f') (m: M):
    f' m = some (Sum.inr m) ∨ ∃ w, f' m = some (Sum.inl w) ∧ mAcc m w ∧ wAcc w m := by
  by_contra bad
  apply hf' m (Sum.inr m)
  rw [isUnstablePair_iff]
  constructor
  · intro x hx
    rcases x with w | m'
    · exact padMPref_dummy_lt_inl mPref mAcc wAcc (fun hw => bad (Or.inr ⟨w, hx, hw⟩))
    · apply padMPref_dummy_lt_inr
      rintro rfl
      exact bad (Or.inl hx)
  · intro m' hm'
    apply padWPref_dummy_lt
    rintro rfl
    exact bad (Or.inl (inverseProperty.mpr hm'))

/- A stable matching of the padded market projects to a matching that is stable for the
   incomplete lists. -/
theorem projMatching_stable {f': Matching M (W ⊕ M)}
    (hf': isStableMatching (padMPref mPref mAcc wAcc) (padWPref wPref) f'):
    isStableIncomplete mPref wPref mAcc wAcc (projMatching f') := by
  constructor
  · -- a real partner is on his list and has him on hers
    intro m w hmw
    rw [projMatching_eq_some] at hmw
    rcases stablePartner mPref wPref mAcc wAcc hf' m with h | ⟨w0, h, acc⟩
    · simp [hmw] at h
    · have eq: w = w0 := by simpa [hmw] using h
      rw [eq]
      exact acc
  · -- a blocking pair of the projection would be an unstable pair of the padded market
    intro m w ⟨hm, hw, unstable⟩
    obtain ⟨h1, h2⟩ := (isUnstablePair_iff _ _ _ _ _).mp unstable
    apply hf' m (Sum.inl w)
    rw [isUnstablePair_iff]
    constructor
    · intro x hx
      rcases stablePartner mPref wPref mAcc wAcc hf' m with h | ⟨w0, h, acc⟩
      · have eq: x = Sum.inr m := by simpa [hx] using h
        rw [eq]
        exact padMPref_inl_lt_dummy mPref mAcc wAcc ⟨hm, hw⟩
      · have eq: x = Sum.inl w0 := by simpa [hx] using h
        rw [eq, padMPref_inl_lt_inl mPref mAcc wAcc ⟨hm, hw⟩ acc]
        exact h1 w0 (projMatching_eq_some.mpr h)
    · intro m' hm'
      rw [padWPref_inl]
      apply h2 m'
      rw [← inverseProperty] at hm' ⊢
      exact projMatching_eq_some.mpr hm'

/- In the lift of an individually rational matching, every man has a partner, and he
   likes her at least as much as his dummy. -/
theorem liftMatching_partner_le_dummy {f: Matching M W}
    (hf: isIndividuallyRational mAcc wAcc f) (m: M):
    ∃ x, liftMatching f m = some x ∧
      (padMPref mPref mAcc wAcc m).symm x ≤ (padMPref mPref mAcc wAcc m).symm (Sum.inr m) := by
  cases h: f m with
  | bot => exact ⟨Sum.inr m, liftMatching_of_bot h, le_refl _⟩
  | coe w =>
    exact ⟨Sum.inl w, liftMatching_of_some h,
      le_of_lt (padMPref_inl_lt_dummy mPref mAcc wAcc (hf m w h))⟩

/- A matching that is stable for the incomplete lists lifts to a stable matching of the
   padded market. -/
theorem liftMatching_stable {f: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f):
    isStableMatching (padMPref mPref mAcc wAcc) (padWPref wPref) (liftMatching f) := by
  intro m x unstable
  obtain ⟨h1, h2⟩ := (isUnstablePair_iff _ _ _ _ _).mp unstable
  -- `m` likes `x` more than his partner, so more than his dummy
  obtain ⟨x0, hx0, le_dummy⟩ := liftMatching_partner_le_dummy mPref mAcc wAcc hf.1 m
  have lt_dummy := lt_of_lt_of_le (h1 x0 hx0) le_dummy
  rcases x with w | m'
  · by_cases acc: mAcc m w ∧ wAcc w m
    · -- a real woman on his list who has him on hers: `(m, w)` would block `f`
      apply hf.2 m w
      refine ⟨acc.1, acc.2, ?_⟩
      rw [isUnstablePair_iff]
      constructor
      · intro w' hw'
        have := h1 (Sum.inl w') (liftMatching_of_some hw')
        rwa [padMPref_inl_lt_inl mPref mAcc wAcc acc (hf.1 m w' hw')] at this
      · intro m' hm'
        have := h2 m' (by
          rw [← inverseProperty] at hm' ⊢
          exact liftMatching_of_some hm')
        rwa [padWPref_inl] at this
    · -- any other real woman is below his dummy
      exact lt_asymm lt_dummy (padMPref_dummy_lt_inl mPref mAcc wAcc acc)
  · by_cases eq: m' = m
    · -- his own dummy
      rw [eq] at lt_dummy
      exact lt_irrefl _ lt_dummy
    · -- the dummy of another man is below his own dummy
      exact lt_asymm lt_dummy (padMPref_dummy_lt_inr mPref mAcc wAcc eq)

end

end GaleShapley
