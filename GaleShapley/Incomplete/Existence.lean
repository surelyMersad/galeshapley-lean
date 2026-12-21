import GaleShapley.Fleiner
import GaleShapley.Incomplete.Basic

/-!

# A stable matching exists: a proof without the algorithm

  We prove that a stable matching exists when people may leave others off their lists
  (`exists_isStableIncomplete`), and so also when all lists are complete
  (`exists_isStableMatching`). The Gale-Shapley algorithm is not used anywhere. The proof
  applies `exists_isStableSet` from `GaleShapley.Fleiner`: two well-behaved choice functions
  always have a stable set. That theorem rests on the Knaster-Tarski fixed point theorem.

  The idea. A *pair* is a man together with a woman, and we work with sets of pairs.
  From a set `S` of pairs, each man keeps his favourite pair among the pairs of his in `S`
  whose woman is on his list, and all other pairs are rejected. This is the men's choice
  `mChoice`. The women's choice `wChoice` is the same with the two sides swapped.
  Both are well-behaved choice functions (`mChoice_isChoice`, `wChoice_isChoice`), so
  `exists_isStableSet` gives a set `μ` of pairs such that

  * the men keep all of `μ`, and so do the women, and
  * no pair outside `μ` would be kept by both its man and its woman if it were added to `μ`.

  Since the men keep all of `μ`, every man is in at most one pair of `μ` and the woman of
  that pair is on his list. The same holds for the women. So `μ` is a matching in which
  every matched pair is on each other's list (`exists_matching_of_pairs`). A blocking pair
  of this matching would be a pair outside `μ` that both its man and its woman keep when
  it is added to `μ`, and there is no such pair (`isStableIncomplete_of_isStableSet`).

-/
namespace GaleShapley

open Classical
noncomputable section

export WithBot (some)

variable {M W: Type}

/-! ### The choice of one side -/

/- The choice of one side from a set `S` of pairs. `own p` is the person of this side in
   the pair `p`, `acc p` says that the other person of `p` is on their list, and `rank p` is
   the position of the other person on that list (smaller is better).
   Each person keeps the best pair of theirs in `S`, among the pairs whose other person is
   on their list. -/
def bestChoice {A ι: Type} [LinearOrder ι] (own: M × W → A) (acc: M × W → Prop)
    (rank: M × W → ι) (S: Set (M × W)): Set (M × W) :=
  {p | p ∈ S ∧ acc p ∧ ∀ q ∈ S, own q = own p → acc q → rank p ≤ rank q}

/- `bestChoice` is a well-behaved choice function. Consistency needs that a person with
   some pair on their list in `T` has a best such pair, which holds because the ranks are
   well-ordered (later they are positions on a finite list). -/
theorem bestChoice_isChoice {A ι: Type} [LinearOrder ι] [WellFoundedLT ι] (own: M × W → A)
    (acc: M × W → Prop) (rank: M × W → ι): IsChoice (bestChoice own acc rank) where
  subset := fun _ _ hp => hp.1
  substitutes := fun _ _ hST _ ⟨hpS, hp⟩ =>
    ⟨hST hpS, fun ⟨_, ha, h⟩ => hp ⟨hpS, ha, fun q hq => h q (hST hq)⟩⟩
  consistent := by
    intro S T hTS hST
    ext p
    constructor
    · rintro ⟨hpS, ha, h⟩
      -- `q` is the best pair of the same person in `T`. It is chosen from `T`, so it is in `S`.
      obtain ⟨q, ⟨hqT, hqp, hqa⟩, hq⟩ := (InvImage.wf rank wellFounded_lt).has_min
        {q | q ∈ T ∧ own q = own p ∧ acc q} ⟨p, hST hpS, rfl, ha⟩
      have hq: ∀ r ∈ T, own r = own p → acc r → rank q ≤ rank r :=
        fun r hr hrp hra => not_lt.mp (hq r ⟨hr, hrp, hra⟩)
      have hqS: q ∈ S := hTS ⟨hqT, hqa, fun r hr hrq => hq r hr (hrq.trans hqp)⟩
      exact ⟨hST hpS, ha, fun r hr hrp hra => (h q hqS hqp hqa).trans (hq r hr hrp hra)⟩
    · rintro ⟨hpT, ha, h⟩
      exact ⟨hTS ⟨hpT, ha, h⟩, ha, fun q hq => h q (hST hq)⟩

/- If a side keeps all of `μ`, then two pairs of the same person in `μ` have the same rank. -/
theorem bestChoice_rank_eq {A ι: Type} [LinearOrder ι] {own: M × W → A} {acc: M × W → Prop}
    {rank: M × W → ι} {μ: Set (M × W)} (h: bestChoice own acc rank μ = μ) {p q: M × W}
    (hp: p ∈ μ) (hq: q ∈ μ) (hpq: own p = own q): rank p = rank q := by
  have hp': p ∈ bestChoice own acc rank μ := h.symm ▸ hp
  have hq': q ∈ bestChoice own acc rank μ := h.symm ▸ hq
  exact le_antisymm (hp'.2.2 q hq hpq.symm hq'.2.1) (hq'.2.2 p hp hpq hp'.2.1)

/-! ### From a set of pairs to a matching -/

/- A set of pairs in which every man and every woman is in at most one pair is a matching. -/
theorem exists_matching_of_pairs {μ: Set (M × W)}
    (uniqueW: ∀ {m w w'}, (m, w) ∈ μ → (m, w') ∈ μ → w = w')
    (uniqueM: ∀ {m m' w}, (m, w) ∈ μ → (m', w) ∈ μ → m = m'):
    ∃ matching: Matching M W, ∀ m w, matching m = some w ↔ (m, w) ∈ μ := by
  -- the partner of `m` is some woman `w` with `(m, w) ∈ μ`, if there is one
  let partner: M → WithBot W := fun m => if h: ∃ w, (m, w) ∈ μ then some (choose h) else ⊥
  have partner_iff: ∀ m w, partner m = some w ↔ (m, w) ∈ μ := by
    intro m w
    by_cases h: ∃ w, (m, w) ∈ μ
    · simp only [partner, h, dite_true, WithBot.coe_inj]
      exact ⟨fun e => e ▸ choose_spec h, fun hw => uniqueW (choose_spec h) hw⟩
    · simp only [partner, h, dite_false, WithBot.bot_ne_coe, false_iff]
      exact fun hw => h ⟨w, hw⟩
  refine ⟨⟨partner, ?_⟩, partner_iff⟩
  intro m1 m2 ⟨w, h2⟩ h12
  rw [h2] at h12
  exact uniqueM ((partner_iff m1 w).mp h12) ((partner_iff m2 w).mp h2)

/-! ### The choice of the men and the choice of the women -/

variable [Fintype M] [Fintype W]
  (mPref: Pref M W)
  (wPref: Pref W M)
  (mAcc: M → W → Prop)
  (wAcc: W → M → Prop)

/- The men's choice from a set `S` of pairs: each man keeps his favourite pair among the
   pairs of his in `S` whose woman is on his list. See `mem_mChoice`. -/
def mChoice: Set (M × W) → Set (M × W) :=
  bestChoice (fun p => p.1) (fun p => mAcc p.1 p.2) (fun p => (mPref p.1).symm p.2)

/- The women's choice from a set `S` of pairs: each woman keeps her favourite pair among the
   pairs of hers in `S` whose man is on her list. See `mem_wChoice`. -/
def wChoice: Set (M × W) → Set (M × W) :=
  bestChoice (fun p => p.2) (fun p => wAcc p.2 p.1) (fun p => (wPref p.2).symm p.1)

/- The men's choice, written out. -/
theorem mem_mChoice {S: Set (M × W)} {m: M} {w: W}:
    (m, w) ∈ mChoice mPref mAcc S ↔ (m, w) ∈ S ∧ mAcc m w ∧
      ∀ w', (m, w') ∈ S → mAcc m w' → (mPref m).symm w ≤ (mPref m).symm w' := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h w' hw' => h (m, w') hw' rfl, ?_⟩
  rintro h ⟨m', w'⟩ hq rfl
  exact h w' hq

/- The women's choice, written out. -/
theorem mem_wChoice {S: Set (M × W)} {m: M} {w: W}:
    (m, w) ∈ wChoice wPref wAcc S ↔ (m, w) ∈ S ∧ wAcc w m ∧
      ∀ m', (m', w) ∈ S → wAcc w m' → (wPref w).symm m ≤ (wPref w).symm m' := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h m' hm' => h (m', w) hm' rfl, ?_⟩
  rintro h ⟨m', w'⟩ hq rfl
  exact h m' hq

/- Both are well-behaved choice functions, because positions on a list are well-ordered. -/
theorem mChoice_isChoice: IsChoice (mChoice mPref mAcc) :=
  bestChoice_isChoice _ _ _

theorem wChoice_isChoice: IsChoice (wChoice wPref wAcc) :=
  bestChoice_isChoice _ _ _

/- If the men keep all of `μ`, then every man is in at most one pair of `μ`. -/
theorem mChoice_unique {μ: Set (M × W)} (h: mChoice mPref mAcc μ = μ) {m: M} {w w': W}
    (hw: (m, w) ∈ μ) (hw': (m, w') ∈ μ): w = w' :=
  (mPref m).symm.injective (bestChoice_rank_eq h hw hw' rfl)

/- If the women keep all of `μ`, then every woman is in at most one pair of `μ`. -/
theorem wChoice_unique {μ: Set (M × W)} (h: wChoice wPref wAcc μ = μ) {m m': M} {w: W}
    (hm: (m, w) ∈ μ) (hm': (m', w) ∈ μ): m = m' :=
  (wPref w).symm.injective (bestChoice_rank_eq h hm hm' rfl)

/-! ### A stable set of pairs is a stable matching -/

/- A matching whose pairs are the pairs of a stable set `μ` is stable. -/
theorem isStableIncomplete_of_isStableSet {μ: Set (M × W)}
    (stable: IsStableSet (mChoice mPref mAcc) (wChoice wPref wAcc) μ) {matching: Matching M W}
    (h: ∀ m w, matching m = some w ↔ (m, w) ∈ μ):
    isStableIncomplete mPref wPref mAcc wAcc matching := by
  obtain ⟨keepM, keepW, noBlock⟩ := stable
  have hInv: ∀ m w, matching⁻¹ w = some m ↔ (m, w) ∈ μ :=
    fun m w => inverseProperty.symm.trans (h m w)
  constructor
  · -- a matched pair is kept by its man and by its woman, so they are on each other's list
    intro m w hmw
    have hμ := (h m w).mp hmw
    exact ⟨((mem_mChoice mPref mAcc).mp (keepM.symm ▸ hμ)).2.1,
      ((mem_wChoice wPref wAcc).mp (keepW.symm ▸ hμ)).2.1⟩
  · -- a blocking pair `(m, w)` is not in `μ`, and both sides keep it when it is added to `μ`
    rintro m w ⟨mAcc_w, wAcc_m, unstable⟩
    obtain ⟨m_prefers, w_prefers⟩ := (isUnstablePair_iff mPref wPref matching m w).mp unstable
    have not_mem: (m, w) ∉ μ := fun hμ => lt_irrefl _ (m_prefers w ((h m w).mpr hμ))
    refine noBlock (m, w) not_mem ⟨?_, ?_⟩
    · refine (mem_mChoice mPref mAcc).mpr ⟨Set.mem_insert _ _, mAcc_w, fun w' hw' _ => ?_⟩
      rcases hw' with heq | hμ
      · rw [(Prod.mk.inj heq).2]
      · exact (m_prefers w' ((h m w').mpr hμ)).le
    · refine (mem_wChoice wPref wAcc).mpr ⟨Set.mem_insert _ _, wAcc_m, fun m' hm' _ => ?_⟩
      rcases hm' with heq | hμ
      · rw [(Prod.mk.inj heq).1]
      · exact (w_prefers m' ((hInv m' w).mpr hμ)).le

/-! ### Existence -/

/- A stable matching exists for incomplete lists. -/
theorem exists_isStableIncomplete:
    ∃ matching: Matching M W, isStableIncomplete mPref wPref mAcc wAcc matching := by
  obtain ⟨μ, stable⟩ :=
    exists_isStableSet (mChoice_isChoice mPref mAcc) (wChoice_isChoice wPref wAcc)
  obtain ⟨matching, h⟩ := exists_matching_of_pairs
    (mChoice_unique mPref mAcc stable.1) (wChoice_unique wPref wAcc stable.2.1)
  exact ⟨matching, isStableIncomplete_of_isStableSet mPref wPref mAcc wAcc stable h⟩

/- Existence for complete lists, without running the algorithm. -/
theorem exists_isStableMatching:
    ∃ matching: Matching M W, isStableMatching mPref wPref matching := by
  obtain ⟨matching, stable⟩ :=
    exists_isStableIncomplete mPref wPref (fun _ _ => True) (fun _ _ => True)
  exact ⟨matching, (isStableIncomplete_complete mPref wPref matching).mp stable⟩

end

end GaleShapley
