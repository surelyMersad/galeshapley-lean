import GaleShapley.Incomplete.Basic
import GaleShapley.TwoStableMatchings

/-!

# The rural hospitals theorem

  With incomplete preference lists a stable matching can leave people single. The rural
  hospitals theorem says that it is always the same people: someone who is single in one
  stable matching is single in every stable matching (`ruralHospitalsM` for the men,
  `ruralHospitalsW` for the women). In particular every stable matching has the same
  number of couples (`sameNumberMatchedM`, `sameNumberMatchedW`).

  For complete lists this is the theorem of Gale and Sotomayor that is proved in
  `TwoStableMatchings` as `sameSinglesM`. The proof here follows the same plan, and
  `sameSinglesM_of_ruralHospitals` gets the complete case back from the general one.

  The proof. Fix two stable matchings `f` and `g`.

  * A person *prefers `f` to `g`* (`prefersMatching`) if `f` gives them a partner, and
    `g` leaves them single or gives them a partner they like less. Let `P` be the set of
    men who prefer `f` to `g` and `Q` the set of women who prefer `g` to `f`
    (`allPrefer`). For the women we read `f` and `g` from their side, so "woman `w`
    prefers `g` to `f`" is written `prefersMatching wPref g⁻¹ f⁻¹ w`.
  * Step 1 (`prefersMatching_partner`). If `m` is in `P`, his partner `w` in `f` is in `Q`.
    Otherwise `m` and `w` would block `g`: they are on each other's lists because `f`
    matches them, `m` would rather have `w` than what `g` gives him, and `w` would
    rather have `m` than what `g` gives her.
  * Step 2 (`prefersMatching_partner_inverse`). If `w` is in `Q`, her partner in `g` is
    in `P`. This is step 1 with the two sides swapped and `f` swapped with `g`.
  * Step 3 (`allPrefer_bijOn`, `allPrefer_bijOn_inverse`). So `f` sends `P` into `Q` and
    `g⁻¹` sends `Q` into `P`. A matching never gives two people the same partner, so both
    maps are injective. The sets are finite, so they have the same size
    (`allPrefer_card_eq`) and both maps are bijections.
  * Step 4 (`single_of_single`). Take a man `m` who is single in `g` but matched in `f`.
    He is in `P`. By step 3 some woman in `Q` has him as her partner in `g`. But he is
    single in `g`, a contradiction.

  Swapping `f` with `g` gives the other direction, and swapping the two sides gives the
  theorem for the women.

-/
namespace GaleShapley

open Classical
noncomputable section

export WithBot (some)

variable {M W: Type} [Fintype M] [Fintype W]
  {mPref: Pref M W}
  {wPref: Pref W M}
  {mAcc: M → W → Prop}
  {wAcc: W → M → Prop}

/- The inverse of a stable matching is stable, with the two sides swapped. -/
theorem stableIncompleteSymmetry {f: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f):
    isStableIncomplete wPref mPref wAcc mAcc f⁻¹ :=
  (isStableIncomplete_inverse mPref wPref mAcc wAcc f).mpr hf

/- `m` prefers `f` to `g`: `f` gives him a partner `w`, and he likes `w` more than his
   partner in `g`, if he has one.

   The same definition serves for the women: woman `w` prefers `g` to `f` when
   `prefersMatching wPref g⁻¹ f⁻¹ w`. -/
def prefersMatching (mPref: Pref M W) (f g: Matching M W) (m: M): Prop :=
  ∃ w, f m = some w ∧ ∀ w', g m = some w' → (mPref m).symm w < (mPref m).symm w'

/- The same thing said with "single or": `m` has a partner `w` in `f`, and in `g` he is
   single or has a partner he likes less than `w`. -/
theorem prefersMatching_iff (mPref: Pref M W) (f g: Matching M W) (m: M):
    prefersMatching mPref f g m ↔
      ∃ w, f m = some w ∧
        (g m = ⊥ ∨ ∃ w', g m = some w' ∧ (mPref m).symm w < (mPref m).symm w') := by
  unfold prefersMatching
  cases h: g m <;> simp

/- Someone who prefers `f` to `g` has a partner in `f`. -/
theorem prefersMatching_matched {f g: Matching M W} {m: M}
    (hm: prefersMatching mPref f g m): ∃ w, f m = some w :=
  let ⟨w, hfm, _⟩ := hm
  ⟨w, hfm⟩

/- A man who is matched in `f` and single in `g` prefers `f` to `g`. -/
theorem prefersMatching_of_single (mPref: Pref M W) {f g: Matching M W} {m: M} {w: W}
    (hfm: f m = some w) (hgm: g m = ⊥): prefersMatching mPref f g m :=
  ⟨w, hfm, by simp [hgm]⟩

/- Step 1. If `m` prefers `f` to `g`, then his partner `w` in `f` prefers `g` to `f`.
   Otherwise `m` and `w` would block `g`. -/
theorem prefersMatching_partner {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g)
    {m: M} {w: W} (hm: prefersMatching mPref f g m) (hfm: f m = some w):
    prefersMatching wPref g⁻¹ f⁻¹ w := by
  -- `m` likes `w` more than his partner in `g`, if he has one
  obtain ⟨w₀, hw₀, m_likes_w⟩ := hm
  obtain rfl: w = w₀ := WithBot.coe_injective (hfm.symm.trans hw₀)
  by_contra w_not_g
  -- `m` and `w` are on each other's lists because `f` matches them
  obtain ⟨m_accepts_w, w_accepts_m⟩ := hf.1 m w hfm
  -- so it is enough to show that `w` likes `m` more than her partner `m'` in `g`
  refine hg.2 m w ⟨m_accepts_w, w_accepts_m,
    (isUnstablePair_iff mPref wPref g m w).mpr ⟨m_likes_w, ?_⟩⟩
  intro m' hgw
  -- `m'` is not `m`, because `m` likes `w` more than his partner in `g`
  have m_ne_m': m ≠ m' := by
    rintro rfl
    exact lt_irrefl _ (m_likes_w w (inverseProperty.mpr hgw))
  -- `w` does not like `m'` more than `m`, because she does not prefer `g` to `f`
  have w_likes_m: (wPref w).symm m ≤ (wPref w).symm m' := by
    refine not_lt.mp (fun w_likes_m' => w_not_g ⟨m', hgw, ?_⟩)
    intro m'' hfw
    obtain rfl: m'' = m := WithBot.coe_injective (hfw.symm.trans (inverseProperty.mp hfm))
    exact w_likes_m'
  -- her ranking is injective, so she likes `m` strictly more than `m'`
  exact lt_of_le_of_ne w_likes_m (fun h => m_ne_m' ((wPref w).symm.injective h))

/- Step 2. If `w` prefers `g` to `f`, then her partner `m` in `g` prefers `f` to `g`.
   This is step 1 with the two sides swapped and `f` swapped with `g`. -/
theorem prefersMatching_partner_inverse {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g)
    {m: M} {w: W} (hw: prefersMatching wPref g⁻¹ f⁻¹ w) (hgw: g⁻¹ w = some m):
    prefersMatching mPref f g m := by
  simpa only [inverseInvolution] using prefersMatching_partner
    (stableIncompleteSymmetry hg) (stableIncompleteSymmetry hf) hw hgw

/- The set of all men who prefer `f` to `g`. The set of all women who prefer `g` to `f`
   is `allPrefer wPref g⁻¹ f⁻¹`. -/
def allPrefer (mPref: Pref M W) (f g: Matching M W): Finset M :=
  {m | prefersMatching mPref f g m}

@[simp] lemma mem_allPrefer {f g: Matching M W} {m: M}:
    m ∈ allPrefer mPref f g ↔ prefersMatching mPref f g m := by
  simp [allPrefer]

/- Step 3, first half: `f` sends the men who prefer `f` to the women who prefer `g`. -/
theorem allPrefer_mapsTo {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g):
    Set.MapsTo f (allPrefer mPref f g) (some '' (allPrefer wPref g⁻¹ f⁻¹: Set W)) := by
  intro m hm
  rw [Finset.mem_coe, mem_allPrefer] at hm
  obtain ⟨w, hfm⟩ := prefersMatching_matched hm
  exact ⟨w, by simpa using prefersMatching_partner hf hg hm hfm, hfm.symm⟩

/- Step 3, second half: `f` is injective on the men who prefer `f`, because they all
   have a partner in `f` and a matching never gives two men the same partner. -/
theorem allPrefer_injOn (mPref: Pref M W) (f g: Matching M W):
    Set.InjOn f (allPrefer mPref f g) := by
  intro m₁ _ m₂ hm₂ eq
  rw [Finset.mem_coe, mem_allPrefer] at hm₂
  exact f.matchingCondition (prefersMatching_matched hm₂) eq

/- There are at most as many men who prefer `f` as women who prefer `g`. -/
theorem allPrefer_card_le {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g):
    (allPrefer mPref f g).card ≤ (allPrefer wPref g⁻¹ f⁻¹).card := by
  have := Finset.card_le_card_of_injOn (t := (allPrefer wPref g⁻¹ f⁻¹).image some) f
    (by simpa only [Finset.coe_image] using allPrefer_mapsTo hf hg)
    (allPrefer_injOn mPref f g)
  rwa [Finset.card_image_of_injective _ WithBot.coe_injective] at this

/- Step 3, the counting: there are as many men who prefer `f` as women who prefer `g`. -/
theorem allPrefer_card_eq {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g):
    (allPrefer mPref f g).card = (allPrefer wPref g⁻¹ f⁻¹).card := by
  apply le_antisymm (allPrefer_card_le hf hg)
  simpa only [inverseInvolution] using
    allPrefer_card_le (stableIncompleteSymmetry hg) (stableIncompleteSymmetry hf)

/- Step 3. `f` is a bijection from the men who prefer `f` to the women who prefer `g`. -/
theorem allPrefer_bijOn {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g):
    Set.BijOn f (allPrefer mPref f g) (some '' (allPrefer wPref g⁻¹ f⁻¹: Set W)) := by
  refine ⟨allPrefer_mapsTo hf hg, allPrefer_injOn mPref f g, ?_⟩
  -- an injective map between finite sets of the same size is surjective
  rw [← Finset.coe_image]
  apply Finset.surjOn_of_injOn_of_card_le f
  · rw [Finset.coe_image]
    exact allPrefer_mapsTo hf hg
  · exact allPrefer_injOn mPref f g
  · rw [Finset.card_image_of_injective _ WithBot.coe_injective, allPrefer_card_eq hf hg]

/- Step 3, the other side. `g⁻¹` is a bijection from the women who prefer `g` to the
   men who prefer `f`. -/
theorem allPrefer_bijOn_inverse {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g):
    Set.BijOn g⁻¹ (allPrefer wPref g⁻¹ f⁻¹) (some '' (allPrefer mPref f g: Set M)) := by
  simpa only [inverseInvolution] using
    allPrefer_bijOn (stableIncompleteSymmetry hg) (stableIncompleteSymmetry hf)

/- Step 4. A man who is single in `g` is single in `f`. Otherwise he prefers `f`, so by
   step 3 he is the partner in `g` of some woman. -/
theorem single_of_single {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g)
    {m: M} (hgm: g m = ⊥): f m = ⊥ := by
  by_contra hfm
  obtain ⟨w, hfm⟩ := WithBot.ne_bot_iff_exists.mp hfm
  have m_f: prefersMatching mPref f g m := prefersMatching_of_single mPref hfm.symm hgm
  obtain ⟨w', -, hgw'⟩ := (allPrefer_bijOn_inverse hf hg).surjOn ⟨m, by simpa using m_f, rfl⟩
  rw [← inverseProperty, hgm] at hgw'
  exact WithBot.bot_ne_coe hgw'

/- Rural hospitals theorem, men: a man single in one stable matching is single in all. -/
theorem ruralHospitalsM {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g) (m: M):
    f m = ⊥ ↔ g m = ⊥ :=
  ⟨single_of_single hg hf, single_of_single hf hg⟩

/- Rural hospitals theorem, women. This is the theorem for the men with the two sides
   swapped. -/
theorem ruralHospitalsW {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g) (w: W):
    f⁻¹ w = ⊥ ↔ g⁻¹ w = ⊥ :=
  ruralHospitalsM (stableIncompleteSymmetry hf) (stableIncompleteSymmetry hg) w

/- Every stable matching matches the same number of men. -/
theorem sameNumberMatchedM {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g):
    Finset.card {m | f m ≠ ⊥} = Finset.card {m | g m ≠ ⊥} := by
  simp only [ne_eq, ruralHospitalsM hf hg]

/- Every stable matching matches the same number of women. -/
theorem sameNumberMatchedW {f g: Matching M W}
    (hf: isStableIncomplete mPref wPref mAcc wAcc f)
    (hg: isStableIncomplete mPref wPref mAcc wAcc g):
    Finset.card {w | f⁻¹ w ≠ ⊥} = Finset.card {w | g⁻¹ w ≠ ⊥} :=
  sameNumberMatchedM (stableIncompleteSymmetry hf) (stableIncompleteSymmetry hg)

/- Sanity check: with complete lists we get back `sameSinglesM` of `TwoStableMatchings`. -/
theorem sameSinglesM_of_ruralHospitals (tsm: TwoStableMatchings M W) (m: M):
    tsm.f m = ⊥ ↔ tsm.g m = ⊥ :=
  ruralHospitalsM
    ((isStableIncomplete_complete tsm.mPref tsm.wPref tsm.f).mpr tsm.f_stable)
    ((isStableIncomplete_complete tsm.mPref tsm.wPref tsm.g).mpr tsm.g_stable) m

/- The same check for the women: `sameSinglesW` of `TwoStableMatchings`. -/
theorem sameSinglesW_of_ruralHospitals (tsm: TwoStableMatchings M W) (w: W):
    tsm.f⁻¹ w = ⊥ ↔ tsm.g⁻¹ w = ⊥ :=
  ruralHospitalsW
    ((isStableIncomplete_complete tsm.mPref tsm.wPref tsm.f).mpr tsm.f_stable)
    ((isStableIncomplete_complete tsm.mPref tsm.wPref tsm.g).mpr tsm.g_stable) w

end

end GaleShapley
