import GaleShapley.Incomplete.Padding
import GaleShapley.Optimality

/-!

# Gale-Shapley algorithm for incomplete lists

  We do not write a new algorithm. `GaleShapley.Incomplete.Padding` turns a market with
  incomplete lists into a market with complete lists by giving every man a dummy woman
  who stands for "he stays single". Here we run the algorithm of `GaleShapley.Basic` on
  that padded market and then drop the dummies (`galeShapleyIncomplete`).

  The two theorems are carried over from the complete case, and nothing about the
  algorithm itself is proved again:

  * `galeShapleyIncompleteStable`: the result is stable for the incomplete lists. The
    algorithm gives a stable matching of the padded market
    (`galeShapleyGivesStableMatching`), and a stable matching of the padded market
    projects to a stable matching (`projMatching_stable`).
  * `proposerOptimalIncomplete`: the result is the best stable matching for the men. Any
    stable matching lifts to a stable matching of the padded market
    (`liftMatching_stable`), and there the algorithm gives every man a partner he likes
    at least as much (`proposerOptimal`).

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

/- Gale–Shapley for incomplete lists: run Hwa's algorithm on the padded market, then
   drop the dummies. -/
def galeShapleyIncomplete: Matching M W :=
  projMatching (galeShapley (padMPref mPref mAcc wAcc) (padWPref wPref))

/- The algorithm gives a matching that is stable for the incomplete lists. -/
theorem galeShapleyIncompleteStable:
    isStableIncomplete mPref wPref mAcc wAcc (galeShapleyIncomplete mPref wPref mAcc wAcc) :=
  projMatching_stable mPref wPref mAcc wAcc
    (galeShapleyGivesStableMatching (padMPref mPref mAcc wAcc) (padWPref wPref))

/- Proposer optimality: in any stable matching, a matched man is also matched by the
   algorithm, to someone he likes at least as much. -/
theorem proposerOptimalIncomplete (matching: Matching M W)
    (stable: isStableIncomplete mPref wPref mAcc wAcc matching) (m: M) (w': W)
    (h: matching m = some w'):
    ∃ w, galeShapleyIncomplete mPref wPref mAcc wAcc m = some w ∧
      (mPref m).symm w ≤ (mPref m).symm w' := by
  -- `w'` is on the list of `m` and has him on hers, and she is his partner in the lift
  have acc' := stable.1 m w' h
  have lift_m := liftMatching_of_some h
  -- in the padded market the algorithm is at least as good for `m` as the lift
  have optimal := proposerOptimal (padMPref mPref mAcc wAcc) (padWPref wPref)
    (liftMatching matching) (liftMatching_stable mPref wPref mAcc wAcc stable) m
  -- there the algorithm gives `m` his dummy or a real woman
  rcases stablePartner mPref wPref mAcc wAcc
    (galeShapleyGivesStableMatching (padMPref mPref mAcc wAcc) (padWPref wPref)) m
    with gs_m | ⟨w, gs_m, acc⟩
  · -- not his dummy: he likes `w'` more than his dummy
    simp only [gs_m] at optimal
    exact absurd (padMPref_inl_lt_dummy mPref mAcc wAcc acc')
      (not_lt_of_ge (optimal (Sum.inl w') lift_m))
  · -- a real woman `w`, and the two lists of `m` order `w` and `w'` in the same way
    refine ⟨w, projMatching_eq_some.mpr gs_m, ?_⟩
    simp only [gs_m] at optimal
    have le := optimal (Sum.inl w') lift_m
    rw [← not_lt] at le ⊢
    rwa [padMPref_inl_lt_inl mPref mAcc wAcc acc' acc] at le

end

end GaleShapley
