import BoseEinstein.LongProbePartitionRatioProbeField
import BoseEinstein.LongProbePartitionRatioPoisson
import BoseEinstein.LongProbePartitionRatioDilute
import BoseEinstein.CanonicalShortProbeCycleType
import BoseEinstein.FreeClosedCycleMass
import BoseEinstein.DistinctRootedCycleCoordinates

/-! The exact-length cycle count under the repulsive probe field and deletion of one cycle. -/

namespace BoseEinstein

open Classical Filter MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal NNReal Topology

noncomputable section

/-- The partition function in the field `strength * 1_D`. -/
def longProbe_fieldPartition (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (strength : ℝ) : ℝ≥0∞ :=
  longProbe_weightedPathPartition b v T fun σ ↦ longProbe_pathFieldWeight b (T.val⁻¹ / 2) strength σ D

private def fieldPermutationMass (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (strength : ℝ) (σ : Equiv.Perm (Fin b.particles)) : ℝ≥0∞ :=
  ∫⁻ p, longProbe_pathFieldWeight b (T.val⁻¹ / 2) strength σ D p
    ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ

/-- The unnormalized perturbed law of the number of cycles of length `k`,
obtained by integrating over the physical path coordinates. -/
def longProbe_fieldCycleCountMass (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (strength : ℝ) (k : ℕ) : Measure ℕ :=
  (b.particles.factorial : ℝ≥0∞)⁻¹ • ∑ σ : Equiv.Perm (Fin b.particles),
    fieldPermutationMass b v T D strength σ • Measure.dirac ((canonicalFullCycleType σ).count k)

/-- Integrating the paths first gives the same count law as pushing the
field-weighted physical loop measure forward to the count. -/
theorem map_longProbe_weightedPermutationLoopMeasure (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (strength : ℝ) (k : ℕ) :
    ((permutationLoopMeasure b v (T.val⁻¹ / 2)).withDensity
      (fun p ↦ longProbe_pathFieldWeight b (T.val⁻¹ / 2) strength p.1 D p.2)).map
        (fun p ↦ (canonicalFullCycleType p.1).count k) = longProbe_fieldCycleCountMass b v T D strength k := by
  let t := T.val⁻¹ / 2
  let C (σ : Equiv.Perm (Fin b.particles)) := (canonicalFullCycleType σ).count k
  let F (p : CanonicalLoopSample b) := longProbe_pathFieldWeight b t strength p.1 D p.2
  have hF : Measurable F := measurable_from_prod_countable_right fun σ ↦
    measurable_longProbe_pathFieldWeight b t strength σ hD
  have hc : Measurable (fun p : CanonicalLoopSample b ↦ C p.1) :=
    (Measurable.of_discrete (f := C)).comp measurable_fst
  ext s hs
  rw [Measure.map_apply hc hs, withDensity_apply _ (hc hs), ← lintegral_indicator (hc hs),
    permutationLoopMeasure, lintegral_smul_measure, lintegral_finsetSum_measure,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), ENNReal.ofReal_natCast,
    longProbe_fieldCycleCountMass, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hmark : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  let A := (fun q : CanonicalLoopSample b ↦ C q.1) ⁻¹' s
  change (∫⁻ q, A.indicator F q ∂(fixedPermutationLoopMeasure b v t σ).map (fun p ↦ (σ, p))) = _
  rw [Measure.smul_apply, smul_eq_mul, lintegral_map (hF.indicator (hc hs)) hmark, Measure.dirac_apply' _ hs]
  change (∫⁻ p : LoopPathSample b, A.indicator F (σ, p) ∂fixedPermutationLoopMeasure b v t σ) =
    fieldPermutationMass b v T D strength σ * s.indicator 1 (C σ)
  by_cases hσ : C σ ∈ s
  · have hmem (p : LoopPathSample b) : (σ, p) ∈ A := hσ
    simp only [Set.indicator_of_mem hσ, Set.indicator_of_mem (hmem _), Pi.one_apply, mul_one]
    rfl
  · have hnot (p : LoopPathSample b) : (σ, p) ∉ A := hσ
    simp only [Set.indicator_of_notMem (hnot _), Set.indicator_of_notMem hσ, lintegral_zero, mul_zero]

@[simp] theorem longProbe_fieldCycleCountMass_univ (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (strength : ℝ) (k : ℕ) :
    longProbe_fieldCycleCountMass b v T D strength k univ = longProbe_fieldPartition b v T D strength := by
  simp [longProbe_fieldCycleCountMass, longProbe_fieldPartition, longProbe_weightedPathPartition,
    fieldPermutationMass, Measure.smul_apply, Measure.finsetSum_apply]

/-- The physical law of the fixed-length cycle count in a field-weighted sector. -/
def longProbe_fieldCycleCountLaw (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (strength : ℝ) (k : ℕ) : Measure ℕ :=
  (longProbe_fieldPartition b v T D strength)⁻¹ • longProbe_fieldCycleCountMass b v T D strength k

theorem isProbabilityMeasure_longProbe_fieldCycleCountLaw (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (strength : ℝ) (k : ℕ)
    (hZ : longProbe_fieldPartition b v T D strength ≠ 0)
    (hZtop : longProbe_fieldPartition b v T D strength ≠ ∞) :
    IsProbabilityMeasure (longProbe_fieldCycleCountLaw b v T D strength k) := by
  constructor
  rw [longProbe_fieldCycleCountLaw, Measure.smul_apply, smul_eq_mul,
    longProbe_fieldCycleCountMass_univ, ENNReal.inv_mul_cancel hZ hZtop]

private theorem card_exactLengthLabels {N : ℕ} (σ : Equiv.Perm (Fin N)) (k : ℕ) :
    (Finset.univ.filter fun i ↦ rootedCycleLength σ i = k).card = k * (canonicalFullCycleType σ).count k := by
  let S := (canonicalShortCycleSets σ N).filter (fun s ↦ s.card = k)
  have hUnion : S.biUnion id = Finset.univ.filter fun i ↦ rootedCycleLength σ i = k := by
    ext i
    constructor
    · intro hi
      obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
      have he := (mem_canonicalCycleLabels.mp his).symm
      have hlabels : canonicalCycleLabels σ i = canonicalCycleLabels σ j := by
        ext x
        simp only [mem_canonicalCycleLabels]
        exact ⟨he.symm.trans, he.trans⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [rootedCycleLength_eq_card_sameCycle]
        change (canonicalCycleLabels σ i).card = k
        rw [hlabels]
        exact (Finset.mem_filter.mp hs).2⟩
    · intro hi
      refine Finset.mem_biUnion.mpr ⟨canonicalCycleLabels σ i, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rootedCycleLength_le σ i⟩, rfl⟩
      · simpa only [canonicalCycleLabels, ← rootedCycleLength_eq_card_sameCycle] using (Finset.mem_filter.mp hi).2
      · exact mem_canonicalCycleLabels.mpr Equiv.Perm.SameCycle.rfl
  have hdisjoint : (S : Set (Finset (Fin N))).PairwiseDisjoint id :=
    fun _ hs _ hu hne ↦ canonicalShortCycleSets_pairwiseDisjoint σ N
      (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hu).1 hne
  rw [← hUnion, Finset.card_biUnion hdisjoint, canonicalFullCycleType_count_eq_collection]
  change (∑ s ∈ S, s.card) = k * S.card
  calc
    _ = ∑ _s ∈ S, k := Finset.sum_congr rfl fun _ hs ↦ (Finset.mem_filter.mp hs).2
    _ = _ := by simp [Nat.mul_comm]

private theorem sum_fieldPermutationMass_exactLength_le (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) {strength : ℝ} (hstrength : 0 ≤ strength)
    (root : Fin b.particles) (n : ℕ) (hn : n + 1 ≤ b.particles) :
    (∑ σ : {σ : Equiv.Perm (Fin b.particles) // rootedCycleLength σ root = n + 1},
      fieldPermutationMass b v T D strength σ.val) ≤
      (b.particles.pred.factorial : ℝ≥0∞) *
        (longProbe_fieldPartition (b.withParticles (b.particles - (n + 1))) v T D strength *
          (ENNReal.ofReal b.volume * freeTorusHeatKernel b.side ((n + 1 : ℕ) * T.val⁻¹) 0 0)) := by
  let N := b.particles
  let k := n + 1
  let A := b.withParticles (N - k)
  let t := T.val⁻¹ / 2
  let V := ENNReal.ofReal b.volume * freeTorusHeatKernel b.side (k * T.val⁻¹) 0 0
  let G (τ : Equiv.Perm (Fin (N - k))) := fieldPermutationMass A v T D strength τ * V
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hV : freePermutationLoopMeasure (b.withParticles k) t (finRotate k) univ = V := by
    have hTime : 2 * t = T.val⁻¹ := by dsimp [t]; ring
    rw [freePermutationLoopMeasure_finRotate_univ b ht n, hTime]
  have hsum := sum_rootedCycle_at_length_le_bathFunctional root n (fieldPermutationMass b v T D strength) G (by
    intro l π
    let σ := rootedCycleCombine ⟨l.val, l.property.1, π⟩
    let τ := (rootedTailBathIndexEquiv l).symm.permCongr π
    let e := rootedTailLabelEquiv l
    have hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i)) := rootedTailLabelEquiv_bath_apply l π
    have hc : ∀ i, σ (e (.inr i)) = e (.inr (finRotate k i)) := rootedTailLabelEquiv_cycle_apply l π
    have h := longProbe_lintegral_weightedLoopDeletion_le b v ht.le e σ τ (finRotate k) hb hc
      (longProbe_pathFieldWeight b t strength σ D) (longProbe_pathFieldWeight A t strength τ D)
      (measurable_longProbe_pathFieldWeight A t strength τ hD)
      (longProbe_pathFieldWeight_le_bath b ht.le hstrength e σ τ hb D)
      (fun _ ↦ 1) measurable_const
    rw [lintegral_const, one_mul, hV] at h
    change fieldPermutationMass b v T D strength σ ≤ fieldPermutationMass A v T D strength τ * V
    unfold fieldPermutationMass
    simpa only [mul_one] using h)
  have hfac : (N - 1).descFactorial n * (N - k).factorial = N.pred.factorial := by
    rw [show N - k = N - 1 - n from by dsimp [k]; omega,
      show N.pred = N - 1 from rfl, mul_comm]
    exact Nat.factorial_mul_descFactorial (by omega)
  have hfac' : ((N - 1).descFactorial n : ℝ≥0∞) * ((N - k).factorial : ℝ≥0∞) =
      (N.pred.factorial : ℝ≥0∞) := by exact_mod_cast hfac
  have hZ : (∑ τ, fieldPermutationMass A v T D strength τ) =
      ((N - k).factorial : ℝ≥0∞) * longProbe_fieldPartition A v T D strength := by
    change _ = ((N - k).factorial : ℝ≥0∞) * (((N - k).factorial : ℝ≥0∞)⁻¹ * _)
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
    rfl
  refine hsum.trans_eq ?_
  change ((N - 1).descFactorial n : ℝ≥0∞) * (∑ τ, fieldPermutationMass A v T D strength τ * V) = _
  rw [← Finset.sum_mul, hZ]
  calc
    _ = (((N - 1).descFactorial n : ℝ≥0∞) * ((N - k).factorial : ℝ≥0∞)) *
        (longProbe_fieldPartition A v T D strength * V) := by ac_rfl
    _ = _ := by rw [hfac']

/-- The cycle coefficient in the deletion inequality is the free heat trace
at duration `k * β`, divided by the `k` possible roots. -/
def longProbe_freeCycleCoefficient (b : Box) (T : Temperature) (k : ℕ) : ℝ :=
  b.volume * (freeTorusHeatKernel b.side (k * T.val⁻¹) 0 0).toReal / k

private theorem lintegral_longProbe_fieldCycleCountMass_le (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) {strength : ℝ} (hstrength : 0 ≤ strength)
    (n : ℕ) (hn : n + 1 ≤ b.particles) :
    (∫⁻ x : ℕ, (x : ℝ≥0∞) ∂longProbe_fieldCycleCountMass b v T D strength (n + 1)) ≤
      ENNReal.ofReal (longProbe_freeCycleCoefficient b T (n + 1)) *
        longProbe_fieldPartition (b.withParticles (b.particles - (n + 1))) v T D strength := by
  let N := b.particles
  let k := n + 1
  let K := freeTorusHeatKernel b.side (k * T.val⁻¹) 0 0
  let V := ENNReal.ofReal b.volume * K
  let Z := longProbe_fieldPartition (b.withParticles (N - k)) v T D strength
  let W := fieldPermutationMass b v T D strength
  have hk : (k : ℝ≥0∞) ≠ 0 := by positivity
  have hK : K ≠ ∞ := freeTorusHeatKernel_ne_top b.side (mul_pos (by positivity) (inv_pos.mpr T.property)) 0 0
  have hcoef : ENNReal.ofReal (longProbe_freeCycleCoefficient b T k) = V * (k : ℝ≥0∞)⁻¹ := by
    unfold longProbe_freeCycleCoefficient
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul b.volume_pos.le,
      ENNReal.ofReal_toReal hK, ENNReal.ofReal_natCast, div_eq_mul_inv]
  have hfac : (N.factorial : ℝ≥0∞) = (N : ℝ≥0∞) * (N.pred.factorial : ℝ≥0∞) := by
    have hN : N.pred + 1 = N := Nat.succ_pred_eq_of_pos (by omega)
    exact_mod_cast show N.factorial = N * N.pred.factorial from hN ▸ Nat.factorial_succ N.pred
  have hsum : (∑ i : Fin N, ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ i = k}, W σ.val) =
      (k : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin N), W σ * ((canonicalFullCycleType σ).count k : ℝ≥0∞) := by
    have hf (i : Fin N) : (∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ i = k}, W σ.val) =
        ∑ σ : Equiv.Perm (Fin N), if rootedCycleLength σ i = k then W σ else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) W).symm
    simp_rw [hf]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_exactLengthLabels, Nat.cast_mul]
    ac_rfl
  have hmoment := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
    sum_fieldPermutationMass_exactLength_le b v T hD hstrength i n hn
  change _ ≤ ∑ _i : Fin N, (N.pred.factorial : ℝ≥0∞) * (Z * V) at hmoment
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmoment
  have hmoment' := mul_le_mul' (le_refl ((N.factorial : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹)) hmoment
  rw [← mul_assoc ((N : ℝ≥0∞)) _ _, ← hfac] at hmoment'
  rw [longProbe_fieldCycleCountMass, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [smul_eq_mul, lintegral_smul_measure, lintegral_dirac]
  change ((N.factorial : ℝ≥0∞)⁻¹ * ∑ σ, W σ * ((canonicalFullCycleType σ).count k : ℝ≥0∞)) ≤ _
  rw [hcoef]
  convert hmoment' using 1
  · rw [mul_assoc, ← mul_assoc ((k : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel hk (ENNReal.natCast_ne_top _), one_mul]
  · calc
      _ = ((N.factorial : ℝ≥0∞)⁻¹ * (N.factorial : ℝ≥0∞)) * (V * (k : ℝ≥0∞)⁻¹ * Z) := by
        rw [ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
      _ = _ := by ac_rfl

/-- Removing one exact-length cycle bounds the count mean by the free cycle
coefficient times the ratio of the two field-weighted partition functions. -/
theorem integral_longProbe_fieldCycleCountLaw_le (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) {strength : ℝ} (hstrength : 0 ≤ strength)
    (n : ℕ) (hn : n + 1 ≤ b.particles)
    (hZ : longProbe_fieldPartition b v T D strength ≠ 0)
    (hBath : longProbe_fieldPartition (b.withParticles (b.particles - (n + 1))) v T D strength ≠ ∞) :
    Integrable (fun x : ℕ ↦ (x : ℝ)) (longProbe_fieldCycleCountLaw b v T D strength (n + 1)) ∧
    (∫ x : ℕ, (x : ℝ) ∂longProbe_fieldCycleCountLaw b v T D strength (n + 1)) ≤
      longProbe_freeCycleCoefficient b T (n + 1) *
        ((longProbe_fieldPartition (b.withParticles (b.particles - (n + 1))) v T D strength).toReal /
          (longProbe_fieldPartition b v T D strength).toReal) := by
  let Z := longProbe_fieldPartition b v T D strength
  let Zb := longProbe_fieldPartition (b.withParticles (b.particles - (n + 1))) v T D strength
  let c := longProbe_freeCycleCoefficient b T (n + 1)
  let P := longProbe_fieldCycleCountLaw b v T D strength (n + 1)
  have hfin : Z⁻¹ * (ENNReal.ofReal c * Zb) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hZ) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBath)
  have hbound : (∫⁻ x : ℕ, (x : ℝ≥0∞) ∂P) ≤ Z⁻¹ * (ENNReal.ofReal c * Zb) := by
    change (∫⁻ x : ℕ, (x : ℝ≥0∞) ∂(Z⁻¹ • longProbe_fieldCycleCountMass b v T D strength (n + 1))) ≤ _
    rw [lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul' le_rfl (lintegral_longProbe_fieldCycleCountMass_le b v T hD hstrength n hn)
  have hnonneg : 0 ≤ᵐ[P] (fun x : ℕ ↦ (x : ℝ)) := Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
  have hint : Integrable (fun x : ℕ ↦ (x : ℝ)) P := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).2 ?_⟩
    simpa only [ENNReal.ofReal_natCast] using hbound.trans_lt hfin.lt_top
  have hreal := ENNReal.toReal_mono hfin hbound
  have hc : 0 ≤ c := div_nonneg (mul_nonneg b.volume_pos.le ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
  refine ⟨hint, ?_⟩
  have hEq : (∫⁻ x : ℕ, (x : ℝ≥0∞) ∂P) = ENNReal.ofReal (∫ x : ℕ, (x : ℝ) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    simp only [ENNReal.ofReal_natCast]
  rw [hEq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)] at hreal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc, div_eq_mul_inv,
    mul_assoc, mul_comm, mul_left_comm] using hreal

private theorem longProbe_pathFieldWeight_le_one (b : Box) {t strength : ℝ} (ht : 0 ≤ t)
    (hstrength : 0 ≤ strength) (σ : Equiv.Perm (Fin b.particles)) (D : Set (Torus b.side)) (p : LoopPathSample b) :
    longProbe_pathFieldWeight b t strength σ D p ≤ 1 := by
  rw [longProbe_pathFieldWeight, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hstrength) (shortCycleOccupationTime_nonneg b ht σ D p)))

theorem longProbe_fieldPartition_ne_top (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) {strength : ℝ} (hstrength : 0 ≤ strength) :
    longProbe_fieldPartition b v T D strength ≠ ∞ := by
  have ht : 0 < T.val⁻¹ / 2 := div_pos (inv_pos.mpr T.property) (by norm_num)
  apply ENNReal.mul_ne_top (by simp [Nat.factorial_ne_zero])
  apply ENNReal.sum_ne_top.mpr
  intro σ _
  apply ne_top_of_le_ne_top _ (lintegral_mono (longProbe_pathFieldWeight_le_one b ht.le hstrength σ D))
  rw [lintegral_const, one_mul, fixedPermutationLoopMeasure_univ b v ht σ]
  exact ENNReal.ofReal_ne_top

/-- The count marginal of the ideal massive grand-canonical law before
normalization. The parameter `mass` is the mass times inverse temperature. -/
def longProbe_idealMassiveCycleCountMass (b : Box) (T : Temperature) (mass : ℝ) (k : ℕ) : Measure ℕ :=
  Measure.sum fun j : ℕ ↦
    let B := b.withParticles j
    (ENNReal.ofReal (Real.exp (-mass * j)) * (j.factorial : ℝ≥0∞)⁻¹) •
      ∑ σ : Equiv.Perm (Fin j), freePermutationLoopMeasure B (T.val⁻¹ / 2) σ univ •
        Measure.dirac ((canonicalFullCycleType σ).count k)

/-- The ideal massive grand-canonical partition function. -/
def longProbe_idealMassivePartition (b : Box) (T : Temperature) (mass : ℝ) (k : ℕ) : ℝ≥0∞ :=
  longProbe_idealMassiveCycleCountMass b T mass k univ

/-- The ideal massive grand-canonical law of the length-`k` cycle count. -/
def longProbe_idealMassiveCycleCountLaw (b : Box) (T : Temperature) (mass : ℝ) (k : ℕ) : Measure ℕ :=
  (longProbe_idealMassivePartition b T mass k)⁻¹ • longProbe_idealMassiveCycleCountMass b T mass k

private theorem isProbabilityMeasure_longProbe_idealMassiveCycleCountLaw (b : Box) (T : Temperature)
    (mass : ℝ) (k : ℕ) (hG : longProbe_idealMassivePartition b T mass k ≠ 0)
    (hGtop : longProbe_idealMassivePartition b T mass k ≠ ∞) :
    IsProbabilityMeasure (longProbe_idealMassiveCycleCountLaw b T mass k) := by
  constructor
  rw [longProbe_idealMassiveCycleCountLaw, Measure.smul_apply, smul_eq_mul,
    ← longProbe_idealMassivePartition, ENNReal.inv_mul_cancel hG hGtop]

private theorem fieldPermutationMass_le_free (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) {strength : ℝ} (hstrength : 0 ≤ strength) (σ : Equiv.Perm (Fin b.particles)) :
    fieldPermutationMass b v T D strength σ ≤ freePermutationLoopMeasure b (T.val⁻¹ / 2) σ univ := by
  let t := T.val⁻¹ / 2
  have ht : 0 ≤ t := div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num)
  have hmono : fixedPermutationLoopMeasure b v t σ ≤ freePermutationLoopMeasure b t σ := by
    apply withDensity_mono
    filter_upwards with p
    simp only [loopSampleWeight, freeLoopSampleWeight, loopBranchWeight, freeLoopBranchWeight]
    apply mul_le_mul'
    · exact (mul_le_mul' le_rfl (interactionPathWeight_le_one b v ht _)).trans_eq (mul_one _)
    · exact (mul_le_mul' le_rfl (interactionPathWeight_le_one b v ht _)).trans_eq (mul_one _)
  exact (lintegral_mono (longProbe_pathFieldWeight_le_one b ht hstrength σ D)).trans
    (by rw [lintegral_const, one_mul]; exact hmono univ)

/-- Restricting the massive ideal law to the chosen particle number and
applying the two repulsive weights yields the physical count comparison.
The factor is the exact sector normalization, including the mass cost. -/
theorem longProbe_fieldCycleCountLaw_le_ideal (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) {strength : ℝ} (hstrength : 0 ≤ strength) (mass : ℝ) (k j : ℕ)
    (hZ : longProbe_fieldPartition (b.withParticles j) v T D strength ≠ 0)
    (hG : longProbe_idealMassivePartition b T mass k ≠ 0)
    (hGtop : longProbe_idealMassivePartition b T mass k ≠ ∞) :
    longProbe_fieldCycleCountLaw (b.withParticles j) v T D strength k ≤
      ENNReal.ofReal (Real.exp (Real.log (longProbe_idealMassivePartition b T mass k).toReal + mass * j -
        Real.log (longProbe_fieldPartition (b.withParticles j) v T D strength).toReal)) •
        longProbe_idealMassiveCycleCountLaw b T mass k := by
  let B := b.withParticles j
  let Z := longProbe_fieldPartition B v T D strength
  let G := longProbe_idealMassivePartition b T mass k
  let M := ENNReal.ofReal (Real.exp (-mass * j))
  have hZtop : Z ≠ ∞ := longProbe_fieldPartition_ne_top B v T D hstrength
  have hM : M ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hscale : M • longProbe_fieldCycleCountMass B v T D strength k ≤
      longProbe_idealMassiveCycleCountMass b T mass k := by
    refine le_trans ?_ (Measure.le_sum _ j)
    rw [longProbe_fieldCycleCountMass, smul_smul]
    change (M * (j.factorial : ℝ≥0∞)⁻¹) • _ ≤ (M * (j.factorial : ℝ≥0∞)⁻¹) • _
    apply _root_.smul_le_smul_left
    apply Finset.sum_le_sum
    intro σ _ s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (fieldPermutationMass_le_free B v T D hstrength σ) le_rfl
  have h := _root_.smul_le_smul_left (Z⁻¹ * M⁻¹) hscale
  rw [smul_smul, mul_assoc, ENNReal.inv_mul_cancel hM ENNReal.ofReal_ne_top, mul_one] at h
  have heq : ENNReal.ofReal (Real.exp (Real.log G.toReal + mass * j - Real.log Z.toReal)) = G * (Z⁻¹ * M⁻¹) := by
    rw [longProbe_sectorNormalization_eq (ENNReal.toReal_pos hG hGtop) (ENNReal.toReal_pos hZ hZtop),
      show -(mass * j) = -mass * j from (neg_mul _ _).symm,
      ENNReal.ofReal_div_of_pos (mul_pos (Real.exp_pos _) (ENNReal.toReal_pos hZ hZtop)),
      ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal hGtop, ENNReal.ofReal_toReal hZtop]
    change G / (M * Z) = _
    rw [div_eq_mul_inv, ENNReal.mul_inv (.inl hM) (.inr hZ), mul_comm M⁻¹ Z⁻¹]
  change Z⁻¹ • _ ≤ ENNReal.ofReal (Real.exp (Real.log G.toReal + mass * j - Real.log Z.toReal)) • (G⁻¹ • _)
  rw [heq, smul_smul, mul_comm G, mul_assoc, ENNReal.mul_inv_cancel hG hGtop, mul_one]
  exact h

/-- The field-weighted partition function as a real function of the particle number. -/
def longProbe_fieldSectorPartition (b : Box) (v : Interaction) (T : Temperature)
    (D : Set (Torus b.side)) (strength : ℝ) (j : ℕ) : ℝ :=
  (longProbe_fieldPartition (b.withParticles j) v T D strength).toReal

/-- The finite-volume lower partition ratio for the physical probe field.
The ideal input identifies the count marginal as Poisson. The perturbed
measure comparison and removal both use the weights on the closed paths. -/
theorem longProbe_fieldSectorPartitionRatio_ge (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) {strength : ℝ} (hstrength : 0 ≤ strength)
    (mass : ℝ) (n j : ℕ) (hj : n + 1 ≤ j)
    (hY : 0 < longProbe_fieldSectorPartition b v T D strength j)
    (hG : longProbe_idealMassivePartition b T mass (n + 1) ≠ 0)
    (hGtop : longProbe_idealMassivePartition b T mass (n + 1) ≠ ∞)
    (hc : 0 < longProbe_freeCycleCoefficient b T (n + 1))
    (hPoisson : longProbe_idealMassiveCycleCountLaw b T mass (n + 1) = poissonMeasure
      (Real.toNNReal (longProbe_freeCycleCoefficient b T (n + 1) * Real.exp (-(mass * (n + 1 : ℕ))))))
    {ε normalization : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hnorm : Real.log (longProbe_idealMassivePartition b T mass (n + 1)).toReal + mass * j -
      Real.log (longProbe_fieldSectorPartition b v T D strength j) ≤ normalization) :
    (1 - ε) * Real.exp (-(mass * (n + 1 : ℕ))) *
      (1 - Real.exp (normalization - (ε ^ 2 / 4) *
        (longProbe_freeCycleCoefficient b T (n + 1) * Real.exp (-(mass * (n + 1 : ℕ)))))) ≤
      longProbe_fieldSectorPartition b v T D strength (j - (n + 1)) /
        longProbe_fieldSectorPartition b v T D strength j := by
  let B := b.withParticles j
  let I := longProbe_idealMassiveCycleCountLaw b T mass (n + 1)
  let P := longProbe_fieldCycleCountLaw B v T D strength (n + 1)
  let c := longProbe_freeCycleCoefficient b T (n + 1)
  let cycleMass := mass * (n + 1 : ℕ)
  let X (x : ℕ) := (x : ℝ)
  have hX : Measurable X := Measurable.of_discrete
  have hZ : longProbe_fieldPartition B v T D strength ≠ 0 := (ENNReal.toReal_pos_iff.mp hY).1.ne'
  let _ : IsProbabilityMeasure I := isProbabilityMeasure_longProbe_idealMassiveCycleCountLaw b T mass (n + 1) hG hGtop
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_longProbe_fieldCycleCountLaw B v T D strength (n + 1)
    hZ (longProbe_fieldPartition_ne_top B v T D hstrength)
  have hremove := integral_longProbe_fieldCycleCountLaw_le B v T hD hstrength n hj hZ
    (longProbe_fieldPartition_ne_top (B.withParticles (j - (n + 1))) v T D hstrength)
  have hdom : P ≤ ENNReal.ofReal (Real.exp normalization) • I := by
    refine (longProbe_fieldCycleCountLaw_le_ideal b v T D hstrength mass (n + 1) j hZ hG hGtop).trans ?_
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hnorm)) le_rfl
  have hInt : Integrable (fun x ↦ Real.exp ((-(ε / 2)) * X x)) I := by
    apply (integrable_const (1 : ℝ)).mono' ((hX.const_mul _).exp.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  have hp : I.map id = poissonMeasure (Real.toNNReal (c * Real.exp (-cycleMass))) := by
    rw [Measure.map_id]
    exact hPoisson
  have hmgf := longProbe_poissonCycleCount_mgf I id Measurable.of_discrete _ hp (-(ε / 2))
  rw [Real.coe_toNNReal _ (mul_nonneg hc.le (Real.exp_nonneg _))] at hmgf
  exact longProbe_activePartitionRatio_ge_of_cycleCount I P X hX (fun x ↦ Nat.cast_nonneg x)
    hremove.1 hc hε hε₁ hdom hInt hmgf hremove.2

/-- Uniformly over the probe fields and their maximizing sectors, removal
of a fixed length preserves both the partition ratio and the relative
activity in the dilute limit. -/
theorem eventually_uniform_longProbe_fieldSectorPartitionRatio {α ι : Type*} {l : Filter α}
    (b : α → Box) (v : α → Interaction) (T : α → Temperature)
    (D : (a : α) → ι → Set (Torus (b a).side)) (strength : α → ι → ℝ)
    (j : α → ι → ℕ) (n : ℕ) (mass μ normalization : α → ℝ)
    (hvolume : Tendsto (fun a ↦ (b a).volume) l atTop)
    (hnorm : Tendsto (fun a ↦ normalization a / (b a).volume) l (𝓝 0))
    (hmass : Tendsto mass l (𝓝 0)) (hmass₀ : ∀ᶠ a in l, 0 ≤ mass a)
    (hrate : Tendsto (fun a ↦ (T a).val⁻¹ * μ a * (n + 1 : ℕ)) l (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (hmean : ∀ᶠ a in l, c * (b a).volume ≤ longProbe_freeCycleCoefficient (b a) (T a) (n + 1) *
      Real.exp (-(mass a * (n + 1 : ℕ))))
    (hideal : ∀ᶠ a in l,
      longProbe_idealMassivePartition (b a) (T a) (mass a) (n + 1) ≠ 0 ∧
      longProbe_idealMassivePartition (b a) (T a) (mass a) (n + 1) ≠ ∞ ∧
      longProbe_idealMassiveCycleCountLaw (b a) (T a) (mass a) (n + 1) = poissonMeasure
        (Real.toNNReal (longProbe_freeCycleCoefficient (b a) (T a) (n + 1) *
          Real.exp (-(mass a * (n + 1 : ℕ))))))
    (hactive : ∀ᶠ a in l, ∀ i,
      let Y := longProbe_fieldSectorPartition (b a) (v a) (T a) (D a i) (strength a i)
      MeasurableSet (D a i) ∧ 0 ≤ strength a i ∧ n + 1 ≤ j a i ∧ 0 < Y (j a i) ∧
      Real.log (longProbe_idealMassivePartition (b a) (T a) (mass a) (n + 1)).toReal + mass a * j a i -
        Real.log (Y (j a i)) ≤ normalization a ∧
      longProbeSectorActivity (T a).val⁻¹ (μ a) Y (j a i - (n + 1)) ≤
        longProbeSectorActivity (T a).val⁻¹ (μ a) Y (j a i)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ a in l, ∀ i,
      let Y := longProbe_fieldSectorPartition (b a) (v a) (T a) (D a i) (strength a i)
      |Y (j a i - (n + 1)) / Y (j a i) - 1| < δ ∧
      |longProbeSectorActivity (T a).val⁻¹ (μ a) Y (j a i - (n + 1)) /
        longProbeSectorActivity (T a).val⁻¹ (μ a) Y (j a i) - 1| < δ := by
  let Y (a : α) (i : ι) := longProbe_fieldSectorPartition (b a) (v a) (T a) (D a i) (strength a i)
  let ratio (a : α) (i : ι) := Y a i (j a i - (n + 1)) / Y a i (j a i)
  let rate (a : α) := (T a).val⁻¹ * μ a * (n + 1 : ℕ)
  let cycleMass (a : α) := mass a * (n + 1 : ℕ)
  let mean (a : α) := longProbe_freeCycleCoefficient (b a) (T a) (n + 1) * Real.exp (-cycleMass a)
  have hupp : ∀ᶠ a in l, ∀ i, ratio a i ≤ Real.exp (rate a) := by
    filter_upwards [hactive] with a ha i
    obtain ⟨_, _, hj, hY, _, hmax⟩ := ha i
    exact longProbe_activePartitionRatio_le (Y a i) hj hY hmax
  have hlow (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) : ∀ᶠ a in l, ∀ i,
      (1 - ε) * Real.exp (-cycleMass a) * (1 - Real.exp (normalization a - (ε ^ 2 / 4) * mean a)) ≤ ratio a i := by
    filter_upwards [hactive, hideal, hmean] with a ha hg hm i
    obtain ⟨hD, hs, hj, hY, hN, _⟩ := ha i
    have hcoeff := pos_of_mul_pos_left ((mul_pos hc (b a).volume_pos).trans_le hm) (Real.exp_nonneg _)
    exact longProbe_fieldSectorPartitionRatio_ge (b a) (v a) (T a) hD hs (mass a) n (j a i)
      hj hY hg.1 hg.2.1 hcoeff hg.2.2 hε.le hε₁ hN
  have hcycleMass : Tendsto cycleMass l (𝓝 0) := by
    simpa only [zero_mul] using hmass.mul_const ((n + 1 : ℕ) : ℝ)
  have hcycleMass₀ : ∀ᶠ a in l, 0 ≤ cycleMass a := hmass₀.mono fun _ ha ↦ mul_nonneg ha (Nat.cast_nonneg _)
  have hratio := eventually_uniform_longProbe_activePartitionRatio (fun a ↦ (b a).volume) mean normalization
    cycleMass rate ratio hvolume hc hmean hnorm hcycleMass hcycleMass₀ hrate hlow hupp
  intro δ hδ
  have hexp : Tendsto (fun a ↦ Real.exp (-rate a)) l (𝓝 1) := by
    change Tendsto (Real.exp ∘ fun a ↦ -rate a) l (𝓝 1)
    rw [← Real.exp_zero]
    exact Real.continuous_exp.continuousAt.tendsto.comp (by simpa only [neg_zero] using hrate.neg)
  have hsmall : ∀ᶠ a in l, 1 - δ < Real.exp (-rate a) * (1 - δ / 2) :=
    (tendsto_order.1 (by simpa only [one_mul] using hexp.mul_const (1 - δ / 2))).1 _ (by linarith)
  filter_upwards [hratio δ hδ, hratio (δ / 2) (half_pos hδ), hactive, hsmall] with a hr hr' ha hs i
  obtain ⟨_, _, hj, hY, _, hmax⟩ := ha i
  refine ⟨hr i, abs_lt.mpr ⟨?_, ?_⟩⟩
  · rw [longProbe_bathRelativeWeight_eq (Y a i) hj]
    have hl : 1 - δ / 2 ≤ ratio a i := by linarith only [(abs_lt.mp (hr' i)).1]
    have hl' := mul_le_mul_of_nonneg_left hl (Real.exp_nonneg (-rate a))
    change -δ < Real.exp (-rate a) * ratio a i - 1
    linarith only [hl', hs]
  · have hq := (div_le_one (mul_pos (Real.exp_pos _) hY)).2 hmax
    exact (sub_nonpos.mpr hq).trans_lt hδ

end
end BoseEinstein
