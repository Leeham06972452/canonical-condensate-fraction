import BoseEinstein.VacancyMeshGeometry
import BoseEinstein.CanonicalLongOccupationTerminalCount
import BoseEinstein.LocalCellSelection
import BoseEinstein.SparseFieldTimeCut
import BoseEinstein.StaticProbeRootReplantIntegrated

/-!
# Occupation of the concentric sparse probes

The probes are the concentric subcubes of selected physical mesh cells.
The half-open convention keeps even full-size probes disjoint at the seams.
-/

namespace BoseEinstein

open MeasureTheory Set Function
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- A concentric probe with side `relativeSide` times the physical mesh width. -/
def sparseProbeCell (L : SideLength) {m : ℕ} (i : Fin 3 → Fin m) (relativeSide : ℝ) : Set (Torus L) :=
  torusTrimmedMeshCell L i ((1 - relativeSide) / 2)

/-- The union of the probes belonging to the selected fine sites. -/
def sparseProbeRegion (L : SideLength) {m : ℕ} (S : Finset (Fin 3 → Fin m)) (relativeSide : ℝ) :
    Set (Torus L) :=
  ⋃ i ∈ S, sparseProbeCell L i relativeSide

theorem measurableSet_sparseProbeCell (L : SideLength) {m : ℕ} (i : Fin 3 → Fin m) (relativeSide : ℝ) :
    MeasurableSet (sparseProbeCell L i relativeSide) :=
  measurableSet_torusTrimmedMeshCell L i _

theorem measurableSet_sparseProbeRegion (L : SideLength) {m : ℕ}
    (S : Finset (Fin 3 → Fin m)) (relativeSide : ℝ) : MeasurableSet (sparseProbeRegion L S relativeSide) :=
  S.measurableSet_biUnion fun i _ ↦ measurableSet_sparseProbeCell L i relativeSide

theorem mem_sparseProbeRegion_iff (L : SideLength) {m : ℕ} (S : Finset (Fin 3 → Fin m))
    (relativeSide : ℝ) (x : Torus L) : x ∈ sparseProbeRegion L S relativeSide ↔ ∃ i ∈ S, x ∈ sparseProbeCell L i relativeSide := by
  simp only [sparseProbeRegion, mem_iUnion, exists_prop]

theorem sparseProbeCell_subset_meshCell (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i : Fin 3 → Fin m) {relativeSide : ℝ} (hSide : relativeSide ≤ 1) : sparseProbeCell L i relativeSide ⊆ torusMeshCell L i :=
  torusTrimmedMeshCell_subset L hm i (by linarith)

theorem pairwise_disjoint_sparseProbeCell (L : SideLength) {m : ℕ} (hm : 0 < m)
    {relativeSide : ℝ} (hSide : relativeSide ≤ 1) :
    Pairwise (Disjoint on (fun i : Fin 3 → Fin m ↦ sparseProbeCell L i relativeSide)) :=
  pairwise_disjoint_torusTrimmedMeshCell L hm (by linarith)

/-- Each point in the region has exactly one selected probe index. -/
theorem existsUnique_mem_sparseProbeCell (L : SideLength) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1) {x : Torus L}
    (hx : x ∈ sparseProbeRegion L S relativeSide) : ∃! i, i ∈ S ∧ x ∈ sparseProbeCell L i relativeSide := by
  obtain ⟨i, hi, hx⟩ := (mem_sparseProbeRegion_iff L S relativeSide x).mp hx
  refine ⟨i, ⟨hi, hx⟩, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_sparseProbeCell L hm hSide hne) hj.2 hx

/-- Choosing an occupied position in each of several probes gives distinct positions. -/
theorem sparseProbe_positions_injective (L : SideLength) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1) (x : S → Torus L)
    (hx : ∀ i, x i ∈ sparseProbeCell L i.val relativeSide) : Injective x := by
  intro i j hEq
  apply Subtype.ext
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_sparseProbeCell L hm hSide hne)
    (hx i) (hEq.symm ▸ hx j)

theorem sparseProbe_centers_injective (L : SideLength) {m : ℕ} (hm : 0 < m) :
    Injective (torusMeshCenter L : (Fin 3 → Fin m) → Torus L) := by
  intro i j hEq
  by_contra hne
  have hDistance := torusMeshWidth_le_dist_centers L hm hne
  rw [hEq, torusDistance, show (∑ k : Fin 3,
    dist (torusMeshCenter L j k) (torusMeshCenter L j k) ^ 2) = 0 by simp, Real.sqrt_zero] at hDistance
  exact (div_pos L.property (Nat.cast_pos.mpr hm)).not_ge hDistance

theorem volume_sparseProbeCell (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i : Fin 3 → Fin m) {relativeSide : ℝ} (hSide₀ : 0 ≤ relativeSide) (hSide₁ : relativeSide ≤ 1) :
    (volume : Measure (Torus L)) (sparseProbeCell L i relativeSide) =
      ENNReal.ofReal ((relativeSide * torusMeshWidth L m) ^ 3) := by
  unfold sparseProbeCell
  rw [volume_torusTrimmedMeshCell L hm i (by linarith : 0 ≤ (1 - relativeSide) / 2)
    (by linarith : (1 - relativeSide) / 2 ≤ 1 / 2), show 1 - 2 * ((1 - relativeSide) / 2) = relativeSide by ring, mul_comm]

/-- The physical volume is exactly the number of sites times the probe volume. -/
theorem volume_sparseProbeRegion (L : SideLength) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide₀ : 0 ≤ relativeSide) (hSide₁ : relativeSide ≤ 1) :
    (volume : Measure (Torus L)) (sparseProbeRegion L S relativeSide) =
      (S.card : ℝ≥0∞) * ENNReal.ofReal ((relativeSide * torusMeshWidth L m) ^ 3) := by
  have hDisjoint : (↑S : Set (Fin 3 → Fin m)).PairwiseDisjoint (fun i ↦ sparseProbeCell L i relativeSide) :=
    fun _ _ _ _ hij ↦ pairwise_disjoint_sparseProbeCell L hm hSide₁ hij
  unfold sparseProbeRegion
  rw [measure_biUnion_finset hDisjoint (fun i _ ↦ measurableSet_sparseProbeCell L i relativeSide)]
  simp only [volume_sparseProbeCell L hm _ hSide₀ hSide₁, Finset.sum_const, nsmul_eq_mul]

theorem volumeReal_sparseProbeRegion (L : SideLength) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide₀ : 0 ≤ relativeSide) (hSide₁ : relativeSide ≤ 1) :
    (volume : Measure (Torus L)).real (sparseProbeRegion L S relativeSide) =
      (S.card : ℝ) * (relativeSide * torusMeshWidth L m) ^ 3 := by
  have hWidth : 0 ≤ torusMeshWidth L m := div_nonneg L.property.le (Nat.cast_nonneg _)
  rw [Measure.real, volume_sparseProbeRegion L hm S hSide₀ hSide₁, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hSide₀ hWidth) 3)]

theorem indicator_sparseProbeRegion_eq_sum {α : Type*} [AddCommMonoid α]
    (L : SideLength) {m : ℕ} (hm : 0 < m) (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1)
    (f : Torus L → α) (x : Torus L) :
    (sparseProbeRegion L S relativeSide).indicator f x = ∑ i ∈ S, (sparseProbeCell L i relativeSide).indicator f x := by
  by_cases hx : x ∈ sparseProbeRegion L S relativeSide
  · obtain ⟨i, ⟨hi, hxi⟩, hUnique⟩ := existsUnique_mem_sparseProbeCell L hm S hSide hx
    rw [indicator_of_mem hx, Finset.sum_eq_single_of_mem i hi]
    · exact (indicator_of_mem hxi f).symm
    · intro j hj hji
      exact indicator_of_notMem (fun hxj ↦ hji (hUnique j ⟨hj, hxj⟩)) f
  · rw [indicator_of_notMem hx]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    exact indicator_of_notMem (fun hxi ↦ hx ((mem_sparseProbeRegion_iff L S relativeSide x).mpr ⟨i, hi, hxi⟩)) f

/-- Every replant indicator can be integrated over its own probe before summing. -/
theorem lintegral_indicator_sparseProbeRegion_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    (L : SideLength) {m : ℕ} (hm : 0 < m) (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1)
    (μ : Measure Ω) {x : Ω → Torus L} (hx : Measurable x) {weight : Torus L → ℝ≥0∞}
    (hWeight : Measurable weight) :
    (∫⁻ p, (sparseProbeRegion L S relativeSide).indicator weight (x p) ∂μ) =
      ∑ i ∈ S, ∫⁻ p, (sparseProbeCell L i relativeSide).indicator weight (x p) ∂μ := by
  let f (i : Fin 3 → Fin m) (p : Ω) := (sparseProbeCell L i relativeSide).indicator weight (x p)
  have hf (i : Fin 3 → Fin m) : Measurable (f i) :=
    (hWeight.indicator (measurableSet_sparseProbeCell L i relativeSide)).comp hx
  change _ = ∑ i ∈ S, ∫⁻ p, f i p ∂μ
  rw [← lintegral_finsetSum S (fun i _ ↦ hf i)]
  exact lintegral_congr fun p ↦ indicator_sparseProbeRegion_eq_sum L hm S hSide weight (x p)

/-- At a fixed phase, the cut count is the sum of the individual probe counts. -/
theorem cutProbeCount_sparseProbeRegion_eq_sum (b : Box) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1) (X : Configuration b) :
    cutProbeCount b (sparseProbeRegion b.side S relativeSide) X =
      ∑ i ∈ S, cutProbeCount b (sparseProbeCell b.side i relativeSide) X := by
  unfold cutProbeCount cutFieldSum
  simp_rw [indicator_sparseProbeRegion_eq_sum b.side hm S hSide]
  exact Finset.sum_comm

/-- The selected probes containing at least one label at the cut. -/
def occupiedSparseProbeSites (b : Box) {m : ℕ} (S : Finset (Fin 3 → Fin m))
    (relativeSide : ℝ) (X : Configuration b) : Finset (Fin 3 → Fin m) :=
  S.filter fun i ↦ (localCellLabels (sparseProbeCell b.side i relativeSide) X).Nonempty

/-- One can choose a distinct occupied position from each occupied probe. -/
theorem exists_distinct_positions_occupiedSparseProbeSites (b : Box) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1) (X : Configuration b) :
    ∃ label : occupiedSparseProbeSites b S relativeSide X → Fin b.particles,
      (∀ i, X (label i) ∈ sparseProbeCell b.side i.val relativeSide) ∧ Injective (X ∘ label) := by
  let A := occupiedSparseProbeSites b S relativeSide X
  have hPresent (i : A) : ∃ j : Fin b.particles, X j ∈ sparseProbeCell b.side i.val relativeSide := by
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp i.property).2
    exact ⟨j, (mem_localCellLabels _ _ _).mp hj⟩
  choose label hLabel using hPresent
  exact ⟨label, hLabel, sparseProbe_positions_injective b.side hm A hSide (X ∘ label) hLabel⟩

/-- A cut-count lower bound becomes an occupied-site lower bound using the
same per-probe occupancy cap for all selected sites. -/
theorem cutProbeCount_sparseProbeRegion_le_mul_card_occupied (b : Box) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {relativeSide cap : ℝ} (hSide : relativeSide ≤ 1) (X : Configuration b)
    (hCap : ∀ i ∈ S, cutProbeCount b (sparseProbeCell b.side i relativeSide) X ≤ cap) :
    cutProbeCount b (sparseProbeRegion b.side S relativeSide) X ≤
      cap * (occupiedSparseProbeSites b S relativeSide X).card := by
  rw [cutProbeCount_sparseProbeRegion_eq_sum b hm S hSide]
  let A := occupiedSparseProbeSites b S relativeSide X
  have hSubset : A ⊆ S := Finset.filter_subset _ _
  have hZero (i : Fin 3 → Fin m) (hi : i ∈ S) (hNot : i ∉ A) :
      cutProbeCount b (sparseProbeCell b.side i relativeSide) X = 0 := by
    unfold cutProbeCount cutFieldSum
    apply Finset.sum_eq_zero
    intro j _
    apply indicator_of_notMem
    intro hx
    exact hNot (Finset.mem_filter.mpr ⟨hi, j, (mem_localCellLabels _ _ _).mpr hx⟩)
  calc
    _ = ∑ i ∈ A, cutProbeCount b (sparseProbeCell b.side i relativeSide) X :=
      (Finset.sum_subset hSubset hZero).symm
    _ ≤ ∑ _i ∈ A, cap := Finset.sum_le_sum fun _ hi ↦ hCap _ (hSubset hi)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Along a half branch, disjoint probes also add exactly in occupation time. -/
theorem branchProbeOccupation_sparseProbeRegion_eq_sum (b : Box) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1)
    (ω : ConfigurationPath b.particles b.side) (j : Fin b.particles) :
    branchProbeOccupation b (sparseProbeRegion b.side S relativeSide) ω j =
      ∑ i ∈ S, branchProbeOccupation b (sparseProbeCell b.side i relativeSide) ω j := by
  unfold branchProbeOccupation
  have hInt (i : Fin 3 → Fin m) : Integrable
      (fun s : Time ↦ (sparseProbeCell b.side i relativeSide).indicator (fun _ ↦ (1 : ℝ)) (ω s j)) volume := by
    have hMeas : Measurable (fun s : Time ↦ (sparseProbeCell b.side i relativeSide).indicator
        (fun _ ↦ (1 : ℝ)) (ω s j)) := (measurable_const.indicator
      (measurableSet_sparseProbeCell b.side i relativeSide)).comp
      ((continuous_apply j).comp ω.continuous).measurable
    refine (integrable_const (1 : ℝ)).mono' hMeas.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    by_cases hs : ω s j ∈ sparseProbeCell b.side i relativeSide <;> simp [hs]
  rw [← integral_finsetSum S (fun i _ ↦ hInt i)]
  exact integral_congr_ae (.of_forall fun s ↦
    indicator_sparseProbeRegion_eq_sum b.side hm S hSide (fun _ ↦ 1) (ω s j))

theorem canonicalLongCycleProbeCount_sparseProbeRegion_eq_sum (b : Box) (T : Temperature)
    {m : ℕ} (hm : 0 < m) (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1)
    (Q : ℕ) (p : CanonicalLoopSample b) :
    canonicalLongCycleProbeCount b T (sparseProbeRegion b.side S relativeSide) Q p =
      ∑ i ∈ S, canonicalLongCycleProbeCount b T (sparseProbeCell b.side i relativeSide) Q p := by
  unfold canonicalLongCycleProbeCount
  simp_rw [branchProbeOccupation_sparseProbeRegion_eq_sum b hm S hSide, ← Finset.sum_add_distrib,
    ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Test the unfrozen root of the true subperiod law for membership in the target probe. -/
def staticProbeRootProbeIndicator (b : Box) (root : Fin b.particles) (D : Set (Torus b.side))
    (p : SubperiodFrozenMarkSample b (Frozen root)) : ℝ≥0∞ :=
  D.indicator (fun _ ↦ 1) (p.1.2 ⟨root, by simp⟩)

theorem measurable_staticProbeRootProbeIndicator (b : Box) (root : Fin b.particles)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) : Measurable (staticProbeRootProbeIndicator b root D) :=
  (measurable_const.indicator hD).comp ((measurable_pi_apply _).comp measurable_fst.snd)

theorem staticProbeRootProbeIndicator_split (b : Box) (root : Fin b.particles) (D : Set (Torus b.side))
    (p : CanonicalSubperiodArmArray b) :
    staticProbeRootProbeIndicator b root D (splitTiltedSubperiodArms b (Frozen root) p) =
      D.indicator (fun _ ↦ 1) (p.1.1.2 root) := by
  rfl

set_option synthInstance.maxSize 512 in
/-- Sum the integrated replant gains for all physical target probes of a
fixed root. Disjointness compares their sum to a single readout of that root. -/
theorem lintegral_staticProbeSubperiodLiftedBranch_sparseRootGains_le (b : Box) (v : Interaction)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {w : Torus b.side → ℝ} (hw : Measurable w) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1)
    (old : (Fin 3 → Fin m) → SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞)
    (gain : (Fin 3 → Fin m) → SubperiodFrozenMarkExterior b (Frozen root) → ℝ≥0∞)
    (hOld : ∀ i ∈ S, Measurable (old i)) (hGain : ∀ i ∈ S, Measurable (gain i))
    (hGainTop : ∀ i ∈ S, ∀ e, gain i e ≠ ∞)
    (hCompare : ∀ i ∈ S, ∀ e, gain i e * staticProbeRootLocalMass b v l hr τ σ root w (old i) e ≤
      staticProbeRootLocalMass b v l hr τ σ root w
        (staticProbeRootProbeIndicator b root (sparseProbeCell b.side i relativeSide)) e) :
    let E := splitTiltedSubperiodArms b (Frozen root)
    let μ := staticProbeSubperiodLiftedBranch b v l hr τ σ w
    (∑ i ∈ S, ∫⁻ p, gain i (E p).1.1 * old i (E p) ∂μ) ≤
      ∫⁻ p, (sparseProbeRegion b.side S relativeSide).indicator (fun _ ↦ 1) (p.1.1.2 root) ∂μ := by
  intro E μ
  have hRoot : Measurable (fun p : CanonicalSubperiodArmArray b ↦ p.1.1.2 root) :=
    (measurable_pi_apply root).comp measurable_fst.fst.snd
  rw [lintegral_indicator_sparseProbeRegion_eq_sum b.side hm S hSide μ hRoot measurable_const]
  apply Finset.sum_le_sum
  intro i hi
  simpa only [staticProbeRootProbeIndicator_split] using
    (lintegral_staticProbeSubperiodLiftedBranch_root_compare b v hl hr τ σ root hw (hOld i hi)
      (measurable_staticProbeRootProbeIndicator b root (measurableSet_sparseProbeCell b.side i relativeSide))
      (hGain i hi) (hGainTop i hi) (hCompare i hi))

set_option synthInstance.maxSize 512 in
/-- Summing the single-root comparisons gives a lower bound on the integrated
physical cut population of the entire probe region. -/
theorem lintegral_staticProbeSubperiodLiftedBranch_sparseGains_le_cutCount (b : Box) (v : Interaction)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    {w : Torus b.side → ℝ} (hw : Measurable w) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {relativeSide : ℝ} (hSide : relativeSide ≤ 1)
    (old : (root : Fin b.particles) → (Fin 3 → Fin m) → SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞)
    (gain : (root : Fin b.particles) → (Fin 3 → Fin m) → SubperiodFrozenMarkExterior b (Frozen root) → ℝ≥0∞)
    (hOld : ∀ root i, i ∈ S → Measurable (old root i)) (hGain : ∀ root i, i ∈ S → Measurable (gain root i))
    (hGainTop : ∀ root i, i ∈ S → ∀ e, gain root i e ≠ ∞)
    (hCompare : ∀ root i, i ∈ S → ∀ e,
      gain root i e * staticProbeRootLocalMass b v l hr τ σ root w (old root i) e ≤
        staticProbeRootLocalMass b v l hr τ σ root w
          (staticProbeRootProbeIndicator b root (sparseProbeCell b.side i relativeSide)) e) :
    let E (root : Fin b.particles) := splitTiltedSubperiodArms b (Frozen root)
    let μ := staticProbeSubperiodLiftedBranch b v l hr τ σ w
    (∑ root, ∑ i ∈ S, ∫⁻ p, gain root i (E root p).1.1 * old root i (E root p) ∂μ) ≤
      ∫⁻ p, ENNReal.ofReal (cutProbeCount b (sparseProbeRegion b.side S relativeSide) p.1.1.2) ∂μ := by
  intro E μ
  let D := sparseProbeRegion b.side S relativeSide
  have hD := measurableSet_sparseProbeRegion b.side S relativeSide
  let f (root : Fin b.particles) (p : CanonicalSubperiodArmArray b) :=
    D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1.1.2 root)
  have hf (root : Fin b.particles) : Measurable (f root) :=
    (measurable_const.indicator hD).comp ((measurable_pi_apply root).comp measurable_fst.fst.snd)
  calc
    _ ≤ ∑ root, ∫⁻ p, f root p ∂μ := Finset.sum_le_sum fun root _ ↦
      lintegral_staticProbeSubperiodLiftedBranch_sparseRootGains_le b v hl hr τ σ root hw hm S hSide
        (old root) (gain root) (hOld root) (hGain root) (hGainTop root) (hCompare root)
    _ = ∫⁻ p, ∑ root, f root p ∂μ := (lintegral_finsetSum _ (fun root _ ↦ hf root)).symm
    _ = _ := by
      apply lintegral_congr
      intro p
      unfold cutProbeCount cutFieldSum
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      apply Finset.sum_congr rfl
      intro root _
      change f root p = ENNReal.ofReal (D.indicator (fun _ ↦ (1 : ℝ)) (p.1.1.2 root))
      by_cases h : p.1.1.2 root ∈ D <;> simp [f, h]

set_option synthInstance.maxSize 512 in
/-- Normalize and sum the subperiod branch lower bounds in the true tilted
law to obtain a lower bound on its physical one-body probe mass. -/
theorem lintegral_sparseProbeRegion_cutDensity_ge_subperiodBranchGains (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {m : ℕ} (S : Finset (Fin 3 → Fin m)) (relativeSide : ℝ)
    (gain : Equiv.Perm (Fin b.particles) → Equiv.Perm (Fin b.particles) → ℝ≥0∞)
    (hBranch : ∀ τ σ, gain τ σ ≤ ∫⁻ p,
      ENNReal.ofReal (cutProbeCount b (sparseProbeRegion b.side S relativeSide) p.1.1.2)
      ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w) :
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    (Z⁻¹ * c ^ 2) * (∑ τ, ∑ σ, gain τ σ) ≤
      ∫⁻ x in sparseProbeRegion b.side S relativeSide, canonicalStaticFieldCutOneBodyDensity b v T w (-1) x := by
  intro Z c
  let D := sparseProbeRegion b.side S relativeSide
  let F (X : Configuration b) := ENNReal.ofReal (cutProbeCount b D X)
  let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
  have hD : MeasurableSet D := measurableSet_sparseProbeRegion b.side S relativeSide
  have hF : Measurable F := (measurable_cutProbeCount b hD).ennreal_ofReal
  have hSym (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      F (relabelConfiguration b σ X) = F X := by
    unfold F cutProbeCount
    rw [cutFieldSum_relabel]
  have hObs := lintegral_staticProbeTiltedMark_eq_liftedBranchSum b v T hZ hl hr ht hw hwC hF hSym
  dsimp only at hObs
  change (∫⁻ p, F p.2.1.1 ∂μ) = (Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles),
    ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ p, F p.1.1.2 ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w at hObs
  let x (root : Fin b.particles) (p : CanonicalLoopSample b) := p.2.1.1 root
  have hx (root : Fin b.particles) : Measurable (x root) :=
    (measurable_pi_apply root).comp measurable_snd.fst.fst
  let f (root : Fin b.particles) (p : CanonicalLoopSample b) := D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x root p)
  have hf (root : Fin b.particles) : Measurable (f root) := (measurable_const.indicator hD).comp (hx root)
  have hPt (p : CanonicalLoopSample b) : F p.2.1.1 = ∑ root, f root p := by
    unfold F cutProbeCount cutFieldSum
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    apply Finset.sum_congr rfl
    intro root _
    by_cases h : x root p ∈ D <;> simp [f, x, x] at h ⊢ <;> simp [h]
  calc
    _ ≤ (Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles),
        ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ p, F p.1.1.2 ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦ hBranch τ σ)
    _ = ∫⁻ p, F p.2.1.1 ∂μ := hObs.symm
    _ = ∑ root, ∫⁻ p, f root p ∂μ := by
      simp_rw [hPt]
      exact lintegral_finsetSum _ (fun root _ ↦ hf root)
    _ = ∑ root, (μ.map (x root)) D := by
      apply Finset.sum_congr rfl
      intro root _
      have hFun : Measurable (D.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hD
      exact (lintegral_map hFun (hx root)).symm.trans (by rw [lintegral_indicator_const hD 1, one_mul])
    _ = _ := by
      rw [← Measure.finsetSum_apply, map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hw hwC hZ,
        withDensity_apply _ hD]

end
end BoseEinstein
