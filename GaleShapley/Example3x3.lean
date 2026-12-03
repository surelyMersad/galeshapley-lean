import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.WithTopBot
import GaleShapley.Optimality

/-!

# A worked example with three men and three women

  This file uses the definitions of the library on one small example, so that a reader can
  see how preference lists, matchings and stability are written, and how the main theorems
  are used. Nothing here is needed by the rest of the library.

  The men and the women are both `Fin 3`. Each list has the favourite first:

      m0 : w0 > w1 > w2        w0 : m1 > m0 > m2
      m1 : w1 > w0 > w2        w1 : m0 > m1 > m2
      m2 : w0 > w1 > w2        w2 : m0 > m1 > m2

  What the file shows:

  * how to write the lists (`toyM`, `toyW`) and three matchings (`straight`, `swapped`,
    `broken`);
  * `straight` and `swapped` are both stable, so there can be more than one stable matching
    (`straight_stable`, `swapped_stable`), and `broken` is not stable (`broken_not_stable`);
  * the algorithm, with the men proposing, returns `straight` (`galeShapley_toy`);
  * man 0 likes his partner in `straight` more and woman 0 likes her partner in `swapped`
    more: what is best for the men, who propose, is worst for the women
    (`man0_prefers_straight`, `woman0_prefers_swapped`);
  * there is no other stable matching (`stable_iff`).

  One thing to know before reading. The library is `noncomputable`, and the inverse matching
  `matching⁻¹` is defined with classical choice. So `decide` cannot compute `matching⁻¹ w`,
  and it cannot run `galeShapley`. In this file

  * `decide` computes `matching m` and the positions in the lists, which are plain data;
  * the value of `matching⁻¹ w` comes from `inverseProperty`;
  * the output of the algorithm comes from the theorems about it.

-/
namespace GaleShapley.Example3x3

/-! ## The preference lists -/

/- The lists of the men. `toyM m i` is the woman in position `i` of the list of man `m`,
   and position 0 is his favourite. -/
def toyM: Pref (Fin 3) (Fin 3) := fun m =>
  match m with
  | 0 => List.Nodup.getEquivOfForallMemList [0, 1, 2] (by decide) (by decide)
  | 1 => List.Nodup.getEquivOfForallMemList [1, 0, 2] (by decide) (by decide)
  | 2 => List.Nodup.getEquivOfForallMemList [0, 1, 2] (by decide) (by decide)

/- The lists of the women. -/
def toyW: Pref (Fin 3) (Fin 3) := fun w =>
  match w with
  | 0 => List.Nodup.getEquivOfForallMemList [1, 0, 2] (by decide) (by decide)
  | 1 => List.Nodup.getEquivOfForallMemList [0, 1, 2] (by decide) (by decide)
  | 2 => List.Nodup.getEquivOfForallMemList [0, 1, 2] (by decide) (by decide)

/- The favourite of man 1 is woman 1. -/
example: toyM 1 0 = 1 := by decide

/- `(toyM m).symm w` is the position of woman `w` in the list of man `m`: woman 0 is in
   position 1 of the list of man 1. A smaller position means he likes her more. -/
example: (toyM 1).symm 0 = 1 := by decide

/- Man 1 likes woman 1 more than woman 0. -/
example: (toyM 1).symm 1 < (toyM 1).symm 0 := by decide

/-! ## Three matchings -/

/- Man `i` is matched with woman `i`. A `Matching` is a function to `WithBot (Fin 3)`,
   where `⊥` means single, with a proof that no woman is given to two men. -/
def straight: Matching (Fin 3) (Fin 3) := {
  matching := fun m => match m with
    | 0 => some 0
    | 1 => some 1
    | 2 => some 2
  matchingCondition := by
    simp [isMatching]
    decide
}

/- Men 0 and 1 exchange their partners. -/
def swapped: Matching (Fin 3) (Fin 3) := {
  matching := fun m => match m with
    | 0 => some 1
    | 1 => some 0
    | 2 => some 2
  matchingCondition := by
    simp [isMatching]
    decide
}

/- Men 1 and 2 exchange their partners. -/
def broken: Matching (Fin 3) (Fin 3) := {
  matching := fun m => match m with
    | 0 => some 0
    | 1 => some 2
    | 2 => some 1
  matchingCondition := by
    simp [isMatching]
    decide
}

/- The partner of a man is computed by `decide`. -/
theorem straight_apply (m: Fin 3): straight m = some m := by
  revert m
  decide

/- The partner of a woman is not: `swapped⁻¹` is defined with classical choice. We say who
   her partner is, and `inverseProperty` turns the question into one about `swapped`. -/
example: swapped⁻¹ 0 = some 1 := inverseProperty.mp (by decide)

/-! ## Stability -/

/- `isUnstablePair` without the inverse matching and without `unbotD`: `m` likes `w` more
   than his partner, if he has one, and `w` likes `m` more than her partner, if she has one.
   For a concrete matching `decide` can check the right-hand side.
   This holds for any `M` and `W`. -/
theorem unstablePair_iff {M W: Type} [Fintype M] [Fintype W] (mPref: Pref M W) (wPref: Pref W M)
    (matching: Matching M W) (m: M) (w: W):
    isUnstablePair mPref wPref matching m w ↔
      (∀ w', matching m = some w' → (mPref m).symm w < (mPref m).symm w') ∧
      (∀ m', matching m' = some w → (wPref w).symm m < (wPref w).symm m') := by
  unfold isUnstablePair
  apply and_congr
  · cases h: matching m <;> simp
  · simp only [inverseProperty (matching := matching) (w := w)]
    cases h: matching⁻¹ w <;> simp

/- `straight` is stable: none of the 9 pairs is unstable. -/
theorem straight_stable: isStableMatching toyM toyW straight := by
  simp only [isStableMatching, unstablePair_iff]
  decide

/- `swapped` is stable too, so a stable matching is not unique. -/
theorem swapped_stable: isStableMatching toyM toyW swapped := by
  simp only [isStableMatching, unstablePair_iff]
  decide

/- In `broken`, man 1 has woman 2 and woman 1 has man 2. Each of man 1 and woman 1 likes
   the other more than that. -/
theorem broken_unstablePair: isUnstablePair toyM toyW broken 1 1 := by
  rw [unstablePair_iff]
  decide

/- So `broken` is not stable. -/
theorem broken_not_stable: ¬ isStableMatching toyM toyW broken :=
  fun stable => stable 1 1 broken_unstablePair

/-! ## The algorithm -/

/- The main theorem of `GaleShapley.Basic` on the example: the algorithm returns a stable
   matching. This does not say which one. -/
theorem galeShapley_toy_stable: isStableMatching toyM toyW (galeShapley toyM toyW) :=
  galeShapleyGivesStableMatching toyM toyW

/- `proposerOptimal` compared with `straight`: the algorithm matches every man, with a woman
   he likes at least as much as woman `m`, his partner in `straight`. -/
lemma galeShapley_ge_straight (m: Fin 3):
    ∃ w, galeShapley toyM toyW m = some w ∧ (toyM m).symm w ≤ (toyM m).symm m := by
  have optimal := proposerOptimal toyM toyW straight straight_stable m
  cases h: galeShapley toyM toyW m with
  | bot => simp [h, straight_apply] at optimal
  | coe w =>
    rw [h] at optimal
    exact ⟨w, rfl, optimal m (straight_apply m)⟩

/- The algorithm returns `straight`. We do not run it. Men 0 and 1 have their favourite
   in `straight`, so by `galeShapley_ge_straight` the algorithm gives them the same woman.
   A matching does not give one woman to two men, so woman 2 is left for man 2. -/
theorem galeShapley_toy: galeShapley toyM toyW = straight := by
  obtain ⟨w0, h0, le0⟩ := galeShapley_ge_straight 0
  obtain ⟨w1, h1, le1⟩ := galeShapley_ge_straight 1
  obtain ⟨w2, h2, -⟩ := galeShapley_ge_straight 2
  -- men 0 and 1: only the favourite is at least as good as the favourite
  have fav0: ∀ w, (toyM 0).symm w ≤ (toyM 0).symm 0 → w = 0 := by decide
  have fav1: ∀ w, (toyM 1).symm w ≤ (toyM 1).symm 1 → w = 1 := by decide
  obtain rfl := fav0 w0 le0
  obtain rfl := fav1 w1 le1
  -- man 2: women 0 and 1 are taken
  have ne0: w2 ≠ 0 := by
    rintro rfl
    exact absurd (matchingCondition' h2 h0) (by decide)
  have ne1: w2 ≠ 1 := by
    rintro rfl
    exact absurd (matchingCondition' h2 h1) (by decide)
  obtain rfl: w2 = 2 := by omega
  -- the two matchings agree on the three men
  exact Matching.ext (funext fun m => match m with | 0 => h0 | 1 => h1 | 2 => h2)

/-! ## Best for the men, worst for the women

  `proposerOptimal` says that every man likes his partner in the output of the algorithm at
  least as much as in any other stable matching, and `receiverPessimal` says the opposite
  for the women. Here the output is `straight` and the other stable matching is `swapped`.
-/

/- Man 0 has woman 0 in `straight` and woman 1 in `swapped`, and he likes woman 0 more. -/
theorem man0_prefers_straight:
    straight 0 = some 0 ∧ swapped 0 = some 1 ∧ (toyM 0).symm 0 < (toyM 0).symm 1 := by
  decide

/- Woman 0 has man 0 in `straight` and man 1 in `swapped`, and she likes man 1 more. -/
theorem woman0_prefers_swapped:
    straight⁻¹ 0 = some 0 ∧ swapped⁻¹ 0 = some 1 ∧ (toyW 0).symm 1 < (toyW 0).symm 0 :=
  ⟨inverseProperty.mp (by decide), inverseProperty.mp (by decide), by decide⟩

/-! ## All the stable matchings -/

/- `straight` and `swapped` are the only stable matchings. For the direction from left to
   right we keep only the function `g` of the matching `f` and the fact `hg` that it gives no
   woman to two men. There are 64 functions `g`, and `decide` tries them all. -/
theorem stable_iff (f: Matching (Fin 3) (Fin 3)):
    isStableMatching toyM toyW f ↔ f = straight ∨ f = swapped := by
  constructor
  · intro stable
    simp only [isStableMatching, unstablePair_iff] at stable
    simp only [Matching.ext_iff]
    obtain ⟨g, hg⟩ := f
    unfold isMatching at hg
    dsimp only at stable ⊢
    revert g
    decide
  · rintro (rfl | rfl)
    · exact straight_stable
    · exact swapped_stable

end GaleShapley.Example3x3
