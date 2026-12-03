import GaleShapley.Example3x3
import GaleShapley.Incomplete.RuralHospitals
import GaleShapley.Incomplete.Algorithm

/-!

# The example with three men and three women, with an incomplete list

  This file continues `GaleShapley.Example3x3` with the definitions of
  `GaleShapley.Incomplete.Basic`. The rankings `toyM` and `toyW` are the same:

      m0 : w0 > w1 > w2        w0 : m1 > m0 > m2
      m1 : w1 > w0 > w2        w1 : m0 > m1 > m2
      m2 : w0 > w1 > w2        w2 : m0 > m1 > m2

  The change is that man 2 leaves woman 2 off his list: he would rather be single than be
  matched with her. Everybody else is on every list. The relations `toyMAcc` and `toyWAcc`
  say who is on whose list.

  What the file shows:

  * `straight` is not stable for these lists, because it matches man 2 with woman 2
    (`straight_not_stableIncomplete`);
  * the same matching with man 2 and woman 2 left single is stable (`straightInc_stable`),
    and so is `swapped` with man 2 and woman 2 left single (`swappedInc_stable`);
  * man 2 and woman 2 are both single there and do not block, because a blocking pair must
    be on each other's lists;
  * by the rural hospitals theorem, man 2 and woman 2 are single in every stable matching
    for these lists (`man2_single`, `woman2_single`);
  * the algorithm for incomplete lists returns `straightInc` (`galeShapleyIncomplete_toy`).

-/
namespace GaleShapley.Example3x3

/- Who is on the list of a man: every woman, except that woman 2 is not on the list of
   man 2. -/
def toyMAcc: Fin 3 → Fin 3 → Prop := fun m w => ¬ (m = 2 ∧ w = 2)

/- Who is on the list of a woman: every man. -/
def toyWAcc: Fin 3 → Fin 3 → Prop := fun _ _ => True

/- `straight` with man 2 single, and so also woman 2. -/
def straightInc: Matching (Fin 3) (Fin 3) := {
  matching := fun m => match m with
    | 0 => some 0
    | 1 => some 1
    | 2 => ⊥
  matchingCondition := by
    simp [isMatching]
    decide
}

/- `swapped` with man 2 single, and so also woman 2. -/
def swappedInc: Matching (Fin 3) (Fin 3) := {
  matching := fun m => match m with
    | 0 => some 1
    | 1 => some 0
    | 2 => ⊥
  matchingCondition := by
    simp [isMatching]
    decide
}

/- `straightInc` is stable for the incomplete lists. We unfold the definitions, state the
   unstable pairs without the inverse matching (`unstablePair_iff`), and `decide` checks
   the 9 pairs. -/
theorem straightInc_stable: isStableIncomplete toyM toyW toyMAcc toyWAcc straightInc := by
  simp only [isStableIncomplete, isIndividuallyRational, isBlockingPair, unstablePair_iff,
    toyMAcc, toyWAcc]
  decide

/- `swappedInc` is stable for the incomplete lists, in the same way. -/
theorem swappedInc_stable: isStableIncomplete toyM toyW toyMAcc toyWAcc swappedInc := by
  simp only [isStableIncomplete, isIndividuallyRational, isBlockingPair, unstablePair_iff,
    toyMAcc, toyWAcc]
  decide

/- Man 2 and woman 2 are both single in `straightInc`, so with complete lists they would
   be an unstable pair. -/
example: isUnstablePair toyM toyW straightInc 2 2 := by
  rw [unstablePair_iff]
  decide

/- They are not a blocking pair, because woman 2 is not on the list of man 2. -/
example: ¬ isBlockingPair toyM toyW toyMAcc toyWAcc straightInc 2 2 :=
  fun blocking => blocking.1 ⟨rfl, rfl⟩

/- `straight` is not individually rational: it matches man 2 with woman 2, who is not on
   his list. -/
theorem straight_not_individuallyRational: ¬ isIndividuallyRational toyMAcc toyWAcc straight :=
  fun rational => (rational 2 2 (straight_apply 2)).1 ⟨rfl, rfl⟩

/- So `straight`, which is stable for the complete lists, is not stable for these lists. -/
theorem straight_not_stableIncomplete:
    ¬ isStableIncomplete toyM toyW toyMAcc toyWAcc straight :=
  fun stable => straight_not_individuallyRational stable.1

/- When everybody is on every list, nothing changes: `straight` is stable as before. -/
example: isStableIncomplete toyM toyW (fun _ _ => True) (fun _ _ => True) straight :=
  (isStableIncomplete_complete toyM toyW straight).mpr straight_stable

/- Rural hospitals on the example. Man 2 is single in `straightInc`, which is stable. So he
   is single in every stable matching for these lists. -/
theorem man2_single {f: Matching (Fin 3) (Fin 3)}
    (stable: isStableIncomplete toyM toyW toyMAcc toyWAcc f): f 2 = ⊥ :=
  (ruralHospitalsM stable straightInc_stable 2).mpr (by decide)

/- The same for woman 2. No man is matched with her in `straightInc`, so `inversePropertyNone`
   says she is single there. -/
theorem woman2_single {f: Matching (Fin 3) (Fin 3)}
    (stable: isStableIncomplete toyM toyW toyMAcc toyWAcc f): f⁻¹ 2 = ⊥ :=
  (ruralHospitalsW stable straightInc_stable 2).mpr ((inversePropertyNone 2).mp (by decide))

/- The algorithm for incomplete lists returns `straightInc`. As in `galeShapley_toy` we do
   not run it. Men 0 and 1 have their favourite in `straightInc`, so by
   `proposerOptimalIncomplete` the algorithm gives them the same woman. The result is stable
   (`galeShapleyIncompleteStable`), so man 2 is single in it (`man2_single`). -/
theorem galeShapleyIncomplete_toy:
    galeShapleyIncomplete toyM toyW toyMAcc toyWAcc = straightInc := by
  obtain ⟨w0, h0, le0⟩ := proposerOptimalIncomplete toyM toyW toyMAcc toyWAcc
    straightInc straightInc_stable 0 0 (by decide)
  obtain ⟨w1, h1, le1⟩ := proposerOptimalIncomplete toyM toyW toyMAcc toyWAcc
    straightInc straightInc_stable 1 1 (by decide)
  -- men 0 and 1: only the favourite is at least as good as the favourite
  have fav0: ∀ w, (toyM 0).symm w ≤ (toyM 0).symm 0 → w = 0 := by decide
  have fav1: ∀ w, (toyM 1).symm w ≤ (toyM 1).symm 1 → w = 1 := by decide
  obtain rfl := fav0 w0 le0
  obtain rfl := fav1 w1 le1
  -- man 2 is single in every stable matching
  have h2 := man2_single (galeShapleyIncompleteStable toyM toyW toyMAcc toyWAcc)
  exact Matching.ext (funext fun m => match m with | 0 => h0 | 1 => h1 | 2 => h2)

end GaleShapley.Example3x3
