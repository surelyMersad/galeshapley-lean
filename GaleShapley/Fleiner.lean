import Mathlib.Order.FixedPoints

/-!
# Stable sets of contracts, by the Knaster–Tarski fixed point theorem

Two sides, say men and women, are offered contracts from a set `E`. Each side has a
*choice function* `C : Set E → Set E`: from a set `S` of contracts on offer it keeps `C S`
and rejects the rest, `S \ C S`. A set `μ` of contracts is *stable* when each side keeps
all of `μ`, and no contract outside `μ` would be kept by both sides if it were added to `μ`.

This file proves that a stable set exists as soon as both choice functions are well behaved
(`IsChoice`). The proof is the lattice argument of Fleiner. It runs no algorithm and
needs no finiteness assumption. With `E` the set of pairs of a man and a woman, and each
person keeping the best pair on offer, this gives the theorem of Gale and Shapley that a
stable matching exists.

## Main definitions

* `IsChoice C`: the choice function `C` only keeps contracts that are on offer
  (`IsChoice.subset`), a contract rejected from a set is still rejected from any larger set
  (`IsChoice.substitutes`), and removing rejected contracts does not change the choice
  (`IsChoice.consistent`).
* `IsStableSet CM CW μ`: the set `μ` is stable for the choice functions `CM` and `CW`.
* `IsChoice.rejected hC`: the map `S ↦ S \ C S`, which is monotone.
* `IsChoice.fleinerHom hM hW`: the monotone map on `Set E` whose fixed points give stable
  sets.

## Main statements

* `IsChoice.isStableSet_of_isFixedPt`: if `A` is a fixed point of `IsChoice.fleinerHom hM hW`,
  then `CM A` is stable. This holds for every fixed point, so in particular for the least one
  (`OrderHom.lfp`) and for the greatest one (`OrderHom.gfp`).
* `exists_isStableSet`: a stable set exists.

## Idea of the proof

Think of `A` as the set of contracts that are offered to the men. The men reject
`A \ CM A`. Offer the women everything the men did not reject, `B = (A \ CM A)ᶜ`. The women
reject `B \ CW B`. Offer the men everything the women did not reject, `(B \ CW B)ᶜ`. This is
the new set `IsChoice.fleinerHom hM hW A`.

A larger `A` makes the men reject more, so `B` is smaller, so the women reject less, so the
new set is larger. Hence the map is monotone, and since `Set E` is a complete lattice, the
Knaster–Tarski theorem gives a set `A` that the map sends to itself.

For such an `A`, every contract is in `A` or in `B`, and the men keep from `A` exactly the
contracts that the women keep from `B`, namely `μ = A ∩ B`. By consistency each side keeps
all of `μ`. A contract `e` outside `μ` is in `A` or in `B`. If it is in `A`, the men reject it
from `A`, so by consistency they reject it from `insert e μ`. If it is in `B`, the women do.

## References

* Tamás Fleiner, *A fixed-point approach to stable matchings and some applications*,
  Mathematics of Operations Research 28 (2003)
* John William Hatfield and Paul R. Milgrom, *Matching with contracts*,
  American Economic Review 95 (2005)

## Tags

stable matching, stable marriage, choice function, matching with contracts, fixed point
-/

open Set

variable {E : Type*} {C CM CW : Set E → Set E}

/-- A well-behaved choice function on sets of contracts: `C S` are the contracts that are
kept when the contracts in `S` are on offer. -/
structure IsChoice (C : Set E → Set E) : Prop where
  /-- Only contracts that are on offer can be kept. -/
  subset : ∀ S, C S ⊆ S
  /-- Substitutes: a contract rejected from a set is still rejected from any larger set. -/
  substitutes : ∀ ⦃S T⦄, S ⊆ T → S \ C S ⊆ T \ C T
  /-- Consistency: removing rejected contracts does not change the choice. -/
  consistent : ∀ ⦃S T⦄, C T ⊆ S → S ⊆ T → C S = C T

/-- The set `μ` of contracts is stable: each side keeps all of `μ`, and no contract outside
`μ` would be kept by both sides if it were added. -/
def IsStableSet (CM CW : Set E → Set E) (μ : Set E) : Prop :=
  CM μ = μ ∧ CW μ = μ ∧ ∀ e, e ∉ μ → ¬ (e ∈ CM (insert e μ) ∧ e ∈ CW (insert e μ))

namespace IsChoice

/-- Choosing again from the chosen contracts changes nothing. -/
theorem idem (hC : IsChoice C) (S : Set E) : C (C S) = C S :=
  hC.consistent subset_rfl (hC.subset S)

/-- A contract that is rejected from `S` is still rejected when it is offered together with
the contracts that were kept from `S`. -/
theorem notMem_insert (hC : IsChoice C) {S : Set E} {e : E} (heS : e ∈ S) (he : e ∉ C S) :
    e ∉ C (insert e (C S)) := by
  rwa [hC.consistent (subset_insert e (C S)) (insert_subset heS (hC.subset S))]

/-- The rejected contracts `S \ C S`, as a monotone function of the set `S` on offer. -/
def rejected (hC : IsChoice C) : Set E →o Set E where
  toFun S := S \ C S
  monotone' _ _ h := hC.substitutes h

@[simp]
theorem rejected_apply (hC : IsChoice C) (S : Set E) : hC.rejected S = S \ C S :=
  rfl

/-- Every contract is on offer or was not rejected. -/
theorem union_compl_rejected (hC : IsChoice C) (S : Set E) : S ∪ (hC.rejected S)ᶜ = univ :=
  eq_univ_of_forall fun e ↦ (em (e ∈ S)).imp_right fun h h' ↦ h h'.1

/-- The contracts that are on offer and not rejected are the chosen ones. -/
theorem inter_compl_rejected (hC : IsChoice C) (S : Set E) : S ∩ (hC.rejected S)ᶜ = C S := by
  rw [rejected_apply, ← sdiff_eq, sdiff_sdiff_cancel_left (hC.subset S)]

/-- If every contract is in `A` or in `B`, and the first side keeps from `A` the same set `μ`
that the second side keeps from `B`, then `μ` is stable. -/
theorem isStableSet_of_union_eq_univ (hM : IsChoice CM) (hW : IsChoice CW) {A B μ : Set E}
    (hAB : A ∪ B = univ) (hA : CM A = μ) (hB : CW B = μ) : IsStableSet CM CW μ := by
  refine ⟨hA ▸ hM.idem A, hB ▸ hW.idem B, fun e he ⟨heM, heW⟩ ↦ ?_⟩
  rcases (hAB ▸ mem_univ e : e ∈ A ∪ B) with h | h
  · exact hM.notMem_insert h (hA ▸ he) (hA ▸ heM)
  · exact hW.notMem_insert h (hB ▸ he) (hB ▸ heW)

/-- Fleiner's monotone map. Offer the men the contracts in `A`. Offer the women the contracts
`B` that the men did not reject. The result is the set of contracts that the women did not
reject. Its fixed points give stable sets, see `IsChoice.isStableSet_of_isFixedPt`. -/
def fleinerHom (hM : IsChoice CM) (hW : IsChoice CW) : Set E →o Set E where
  toFun A := (hW.rejected (hM.rejected A)ᶜ)ᶜ
  monotone' _ _ h :=
    compl_subset_compl.2 <| hW.rejected.mono <| compl_subset_compl.2 <| hM.rejected.mono h

theorem fleinerHom_apply (hM : IsChoice CM) (hW : IsChoice CW) (A : Set E) :
    fleinerHom hM hW A = (hW.rejected (hM.rejected A)ᶜ)ᶜ :=
  rfl

/-- Every fixed point `A` of Fleiner's map gives a stable set, namely what the first side
keeps from `A`. -/
theorem isStableSet_of_isFixedPt (hM : IsChoice CM) (hW : IsChoice CW) {A : Set E}
    (hA : Function.IsFixedPt (fleinerHom hM hW) A) : IsStableSet CM CW (CM A) := by
  rw [Function.IsFixedPt, fleinerHom_apply] at hA
  refine isStableSet_of_union_eq_univ hM hW (hM.union_compl_rejected A) rfl ?_
  rw [← hW.inter_compl_rejected, hA, inter_comm, hM.inter_compl_rejected]

end IsChoice

/-- **Existence of a stable set** (Fleiner): two well-behaved choice functions always have a
stable set of contracts. -/
theorem exists_isStableSet (hM : IsChoice CM) (hW : IsChoice CW) : ∃ μ, IsStableSet CM CW μ :=
  ⟨_, hM.isStableSet_of_isFixedPt hW (hM.fleinerHom hW).isFixedPt_lfp⟩
