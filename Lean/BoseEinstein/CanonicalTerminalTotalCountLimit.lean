import BoseEinstein.CanonicalTerminalCountMean
import BoseEinstein.CanonicalDeletionTerminalCube
import BoseEinstein.HalfPeriodEndpoints
import BoseEinstein.HardSphereSpectralKernelRows
import BoseEinstein.LocalCubeMeasure
import BoseEinstein.LocalNumberTail
import BoseEinstein.LocalStateTranslationMeasure
import BoseEinstein.TerminalCoherentCount

/-!
# The canonical phase-zero terminal count as a Gibbs position observable
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

/-- The labelled positions at the phase-zero cut. -/
def canonicalPhaseZeroConfiguration (b : Box) (p : CanonicalLoopSample b) : Configuration b :=
  p.2.1.2

theorem measurable_canonicalPhaseZeroConfiguration (b : Box) :
    Measurable (canonicalPhaseZeroConfiguration b) :=
  measurable_snd.fst.snd

/-- The physical cut has precisely the normalized half-period heat diagonal law. -/
theorem map_canonicalLoopMeasure_phaseZeroConfiguration (b : Box) (v : Interaction)
    (T : Temperature) :
    (canonicalLoopMeasure b v T).map (canonicalPhaseZeroConfiguration b) =
      canonicalHalfPositionMeasure b v T := by
  rw [← map_canonicalHalfMeasure_end b v T, canonicalHalfMeasure,
    Measure.map_map (measurable_snd.comp (measurable_bridgeSampleEndpoints b))
      ((measurable_branchToBridgeSample b).comp (measurable_firstBranch b))]
  congr 1
  funext p
  simp [Function.comp_def, firstBranch, canonicalPhaseZeroConfiguration]

theorem canonicalTerminalTotalCount_eq_localNumber (b : Box) (Q : Set (Torus b.side))
    (p : CanonicalLoopSample b) :
    canonicalTerminalCount b Q (fun _ ↦ univ) p =
      (localNumber Q (canonicalPhaseZeroConfiguration b p) : ℝ) := by
  classical
  simp only [canonicalTerminalCount, preimage_univ, inter_univ, localNumber, localCellLabels]
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : canonicalPhaseZeroConfiguration b p i ∈ Q
  · simp [Set.indicator, canonicalPhaseZeroPosition, canonicalPhaseZeroConfiguration] at h ⊢
    simp [h]
  · simp [Set.indicator, canonicalPhaseZeroPosition, canonicalPhaseZeroConfiguration] at h ⊢
    simp [h]

set_option maxHeartbeats 1100000 in
private theorem heatDiagonalDensity_hardSphere_hasSum_ae (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) :
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      HasSum (fun i ↦ boltzmannWeight (hardSphereEigenenergy b a) T i *
        ‖(hardSphereEigenvector b a i).val X‖ ^ 2)
        (heatDiagonalDensity b (.hardSphere a) (T.val⁻¹ / 2) X) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hh : 0 < t / 2 := div_pos ht (by norm_num)
  let _ := countable_hardSphereEigenIndex b a
  have hCoeff (i : HardSphereEigenIndex b a) :
      ∀ᵐ X ∂(volume : Measure (Configuration b)),
        ⟪projectedHeatKernelRow b (.hardSphere a) ht X, hardSphereEigenvector b a i⟫_ℂ =
          (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ) * (hardSphereEigenvector b a i).val X := by
    let f := hardSphereEigenvector b a i
    let z : ℂ := Real.exp (-t * hardSphereEigenenergy b a i)
    have hE : labelledHeat b (.hardSphere a) t ht f.val = z • f.val :=
      killedTransition_hardSphereEigenvector b a ht i
    filter_upwards [labelledHeat_ae_inner_heatKernelRow b (.hardSphere a) ht f.val,
      Lp.coeFn_smul z f.val] with X hX hZ
    change ⟪projectedHeatKernelRow b (.hardSphere a) ht X, f⟫_ℂ = z * f.val X
    rw [projectedHeatKernelRow, (bosonicSubmodule b).inner_orthogonalProjectionOnto_eq_of_mem_right,
      ← hX, hE]
    exact hZ
  have hAdd := projectedHeatKernelRow_add_ae b (.hardSphere a) hh hh
  filter_upwards [ae_all_iff.mpr hCoeff, hAdd] with X hX hA
  obtain ⟨r, hr⟩ := exists_hardSphereL2_killedTransition b a (t / 2)
    (projectedHeatKernelRow b (.hardSphere a) hh X)
  have hTime {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (h : s = u) :
      projectedHeatKernelRow b (.hardSphere a) hs X =
        projectedHeatKernelRow b (.hardSphere a) hu X := by subst u; rfl
  have hRow : r.val = projectedHeatKernelRow b (.hardSphere a) ht X :=
    (Subtype.ext (hr.trans hA.symm)).trans (hTime _ ht (by ring))
  let B := hardSphereEigenbasis b a
  have hInner (i : HardSphereEigenIndex b a) :
      ⟪r, B i⟫_ℂ =
        (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ) * (hardSphereEigenvector b a i).val X := by
    change ⟪r.val, hardSphereEigenvector b a i⟫_ℂ = _
    rw [hRow, hX]
  have hSum := (B.hasSum_inner_mul_inner r r).mapL Complex.reCLM
  rw [heatDiagonalDensity_eq_norm_sq b (.hardSphere a) ht X]
  convert hSum using 1
  · funext i
    rw [← inner_conj_symm (B i) r, hInner]
    change _ = Complex.re (_ * conj _)
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
    congr 1
    simp only [boltzmannWeight, Nat.cast_ofNat, div_eq_mul_inv, t]
    congr 1
    ring
  · change _ = RCLike.re ⟪r, r⟫_ℂ
    rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
    change ‖(projectedHeatKernelRow b (.hardSphere a) ht X).val‖ ^ 2 = ‖r.val‖ ^ 2
    rw [hRow]
    rfl

/-- The phase-zero position law is the spatial Gibbs mixture of the actual
Dirichlet eigenstates. -/
theorem canonicalHalfPositionMeasure_hardSphere_eq_spectralSpatialMeasure (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    canonicalHalfPositionMeasure b (.hardSphere a) T =
      spectralSpatialMeasure
        (fun i ↦ boltzmannWeight (hardSphereEigenenergy b a) T i /
          interactionPartitionFunction b (.hardSphere a) T)
        (fun i ↦ (hardSphereEigenvector b a i).val) := by
  let _ := countable_hardSphereEigenIndex b a
  let Z := interactionPartitionFunction b (.hardSphere a) T
  let F (i : HardSphereEigenIndex b a) (X : Configuration b) :=
    boltzmannWeight (hardSphereEigenenergy b a) T i * ‖(hardSphereEigenvector b a i).val X‖ ^ 2
  let G (i : HardSphereEigenIndex b a) (X : Configuration b) := ENNReal.ofReal (Z⁻¹ * F i X)
  have hG (i : HardSphereEigenIndex b a) : Measurable (G i) :=
    (((Lp.stronglyMeasurable (hardSphereEigenvector b a i).val).measurable.norm.pow_const 2
      |>.const_mul _).const_mul _).ennreal_ofReal
  have hEq (i : HardSphereEigenIndex b a) (X : Configuration b) :
      ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy b a) T i / Z *
          ‖(hardSphereEigenvector b a i).val X‖ ^ 2) = G i X := by
    congr 1
    simp only [F, div_eq_mul_inv]
    ring
  unfold spectralSpatialMeasure
  change canonicalHalfPositionMeasure b (.hardSphere a) T = Measure.sum (fun i ↦
    volume.withDensity (fun X ↦ ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy b a) T i / Z *
          ‖(hardSphereEigenvector b a i).val X‖ ^ 2)))
  simp_rw [hEq]
  rw [canonicalHalfPositionMeasure, ← withDensity_tsum hG]
  apply withDensity_congr_ae
  filter_upwards [heatDiagonalDensity_hardSphere_hasSum_ae b a T] with X hX
  have h := hX.mul_left Z⁻¹
  rw [ENNReal.tsum_apply]
  change canonicalHalfPositionDensity b (.hardSphere a) T X = ∑' i, ENNReal.ofReal (Z⁻¹ * F i X)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (inv_nonneg.mpr hZ.le)
      (mul_nonneg (boltzmannWeight_pos (hardSphereEigenenergy b a) T i).le (sq_nonneg _)))
      h.summable, h.tsum_eq]
  simp only [canonicalHalfPositionDensity, ← ENNReal.ofReal_inv_of_pos hZ]
  exact (ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)).symm

/-- The integer occupation measurement in a region under the diagonal Gibbs law. -/
def canonicalTerminalNumberLaw (b : Box) (v : Interaction) (T : Temperature)
    (Q : Set (Torus b.side)) : Measure ℕ :=
  (canonicalHalfPositionMeasure b v T).map (localNumber Q)

theorem canonicalTerminalNumberLaw_eq_map (b : Box) (v : Interaction) (T : Temperature)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    canonicalTerminalNumberLaw b v T Q =
      (canonicalLoopMeasure b v T).map (localNumber Q ∘ canonicalPhaseZeroConfiguration b) := by
  rw [canonicalTerminalNumberLaw, ← map_canonicalLoopMeasure_phaseZeroConfiguration b v T,
    Measure.map_map (measurable_localNumber hQ) (measurable_canonicalPhaseZeroConfiguration b)]

theorem isProbabilityMeasure_canonicalTerminalNumberLaw (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    IsProbabilityMeasure (canonicalTerminalNumberLaw b v T Q) := by
  rw [canonicalTerminalNumberLaw_eq_map b v T hQ]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_localNumber hQ).comp (measurable_canonicalPhaseZeroConfiguration b)).aemeasurable).mpr
    (isProbabilityMeasure_canonicalLoopMeasure b v T hZ)

theorem integral_canonicalTerminalNumberLaw (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    let P := canonicalTerminalNumberLaw b v T Q
    Integrable (fun n : ℕ ↦ (n : ℝ)) P ∧
      (∫ n : ℕ, (n : ℝ) ∂P) =
        (b.particles : ℝ) / b.side.val ^ 3 * (volume : Measure (Torus b.side)).real Q := by
  intro P
  let μ := canonicalLoopMeasure b v T
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let f := localNumber Q ∘ canonicalPhaseZeroConfiguration b
  have hf : Measurable f :=
    (measurable_localNumber hQ).comp (measurable_canonicalPhaseZeroConfiguration b)
  have hMap := canonicalTerminalNumberLaw_eq_map b v T hQ
  have hCount : (fun n : ℕ ↦ (n : ℝ)) ∘ f = canonicalTerminalCount b Q (fun _ ↦ univ) := by
    funext p
    exact (canonicalTerminalTotalCount_eq_localNumber b Q p).symm
  change Integrable (fun n : ℕ ↦ (n : ℝ)) (canonicalTerminalNumberLaw b v T Q) ∧ _
  dsimp only [P]
  rw [hMap]
  have hMeas : Measurable (fun n : ℕ ↦ (n : ℝ)) := measurable_of_countable _
  refine ⟨(integrable_map_measure hMeas.aestronglyMeasurable hf.aemeasurable).mpr ?_, ?_⟩
  · rw [hCount]
    exact canonicalTerminalCount_integrable b Q hQ _ μ
  · rw [integral_map hf.aemeasurable hMeas.aestronglyMeasurable]
    change (fun p ↦ (f p : ℝ)) = _ at hCount
    rw [hCount]
    exact integral_canonicalTerminalTotalCount b v T hZ hQ

theorem integral_abs_canonicalTerminalTotalCount_eq_numberLaw (b : Box) (v : Interaction)
    (T : Temperature) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (V d : ℝ) :
    (∫ p, |canonicalTerminalCount b Q (fun _ ↦ univ) p / V - d| ∂canonicalLoopMeasure b v T) =
      ∫ n : ℕ, |(n : ℝ) / V - d| ∂canonicalTerminalNumberLaw b v T Q := by
  rw [canonicalTerminalNumberLaw_eq_map b v T hQ, integral_map
    ((measurable_localNumber hQ).comp (measurable_canonicalPhaseZeroConfiguration b)).aemeasurable
    (measurable_of_countable (fun n : ℕ ↦ |(n : ℝ) / V - d|)).aestronglyMeasurable]
  simp only [canonicalTerminalTotalCount_eq_localNumber, Function.comp_apply]

/-- Exact probabilities for the physical local number as Dirichlet Gibbs averages. -/
theorem canonicalTerminalNumberLaw_hardSphere_apply (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (j : ℕ) :
    canonicalTerminalNumberLaw b (.hardSphere a) T Q {j} =
      ENNReal.ofReal (∑' i, (boltzmannWeight (hardSphereEigenenergy b a) T i /
        interactionPartitionFunction b (.hardSphere a) T) *
          ∫ X in {X | localNumber Q X = j}, ‖(hardSphereEigenvector b a i).val X‖ ^ 2) := by
  let Z := interactionPartitionFunction b (.hardSphere a) T
  let w (i : HardSphereEigenIndex b a) := boltzmannWeight (hardSphereEigenenergy b a) T i / Z
  let ψ (i : HardSphereEigenIndex b a) := (hardSphereEigenvector b a i).val
  rw [canonicalTerminalNumberLaw, Measure.map_apply (measurable_localNumber hQ)
    (measurableSet_singleton j), canonicalHalfPositionMeasure_hardSphere_eq_spectralSpatialMeasure b a T hZ]
  apply spectralSpatialMeasure_apply w ψ (fun i ↦ div_nonneg
    (boltzmannWeight_pos (hardSphereEigenenergy b a) T i).le hZ.le) _
    (measurable_localNumber hQ (measurableSet_singleton j))
  have hNorm (i : HardSphereEigenIndex b a) : ‖ψ i‖ = 1 :=
    (orthonormal_hardSphereEigenvector b a).norm_eq_one i
  simp only [hNorm, one_pow, mul_one, w]
  exact (hardSphereBoltzmannTrace b a T).1.div_const Z

/-- With the exact first moment, only the deficit below the reference
density needs to be evaluated from the law. That deficit has finite support. -/
private theorem integral_abs_countDensity_eq_deficit_sum
    (P : Measure ℕ) [IsProbabilityMeasure P]
    (hI : Integrable (fun n : ℕ ↦ (n : ℝ)) P)
    {V d mean : ℝ} (hV : 0 < V) (hMean : (∫ n : ℕ, (n : ℝ) ∂P) = mean * V)
    {M : ℕ} (hM : d * V < M) :
    (∫ n : ℕ, |(n : ℝ) / V - d| ∂P) =
      mean - d + 2 * ∑ n ∈ Finset.range M, max (d - (n : ℝ) / V) 0 * P.real {n} := by
  let c (n : ℕ) := max (d - (n : ℝ) / V) 0
  let g (n : ℕ) := (n : ℝ) / V - d
  let f (k : ℕ) := ({k} : Set ℕ).indicator (fun _ ↦ c k)
  have hSupport (n : ℕ) (hn : n ∉ Finset.range M) : c n = 0 := by
    have hn' : (M : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_lt (fun h ↦ hn (Finset.mem_range.mpr h))
    apply max_eq_right
    rw [sub_nonpos, le_div_iff₀ hV]
    exact hM.le.trans hn'
  have hF (n : ℕ) : Integrable (f n) P :=
    (integrable_const _).indicator (measurableSet_singleton n)
  have hc : c = fun n ↦ ∑ k ∈ Finset.range M, f k n := by
    funext n
    rw [Finset.sum_eq_single n]
    · simp [f]
    · intro k _ hkn
      simp [f, Ne.symm hkn]
    · intro hn
      simp [f, hSupport n hn]
  have hIC : Integrable c P := by
    rw [hc]
    exact integrable_finsetSum _ (fun i _ ↦ hF i)
  have hGC : Integrable g P := (hI.div_const V).sub (integrable_const d)
  have hAbs (n : ℕ) : |(n : ℝ) / V - d| = g n + 2 * c n := by
    change |(n : ℝ) / V - d| = (n : ℝ) / V - d + 2 * max (d - (n : ℝ) / V) 0
    by_cases hn : (n : ℝ) / V ≤ d
    · rw [abs_of_nonpos (sub_nonpos.mpr hn), max_eq_left (sub_nonneg.mpr hn)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hn)), max_eq_right (sub_nonpos.mpr (le_of_not_ge hn))]
      ring
  simp_rw [hAbs]
  rw [integral_add hGC (hIC.const_mul 2), integral_const_mul]
  have hG : (∫ n, g n ∂P) = mean - d := by
    rw [show g = (fun n : ℕ ↦ (n : ℝ) / V - d) from rfl,
      integral_sub (hI.div_const V) (integrable_const d), integral_div, hMean,
      mul_div_cancel_right₀ _ hV.ne', integral_const, probReal_univ, one_smul]
  rw [hG, hc, integral_finsetSum _ (fun i _ ↦ hF i)]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change (∫ n, ({i} : Set ℕ).indicator (fun _ ↦ c i) n ∂P) = _
  rw [integral_indicator (measurableSet_singleton i), setIntegral_const, smul_eq_mul, mul_comm]

private theorem tendsto_integral_abs_countDensity {ι : Type*} {l : Filter ι}
    (P : ι → Measure ℕ) (P₀ : Measure ℕ) [∀ i, IsProbabilityMeasure (P i)]
    [IsProbabilityMeasure P₀] {V : ι → ℝ} {V₀ d : ℝ}
    {density : ι → ℝ} (hV : ∀ i, 0 < V i) (hV₀ : 0 < V₀)
    (hVol : Tendsto V l (𝓝 V₀)) (hDensity : Tendsto density l (𝓝 d))
    (hI : ∀ i, Integrable (fun n : ℕ ↦ (n : ℝ)) (P i))
    (hI₀ : Integrable (fun n : ℕ ↦ (n : ℝ)) P₀)
    (hMean : ∀ i, (∫ n : ℕ, (n : ℝ) ∂P i) = density i * V i)
    (hMean₀ : (∫ n : ℕ, (n : ℝ) ∂P₀) = d * V₀)
    (hLaw : ∀ n : ℕ, Tendsto (fun i ↦ (P i).real {n}) l (𝓝 (P₀.real {n}))) :
    Tendsto (fun i ↦ ∫ n : ℕ, |(n : ℝ) / V i - d| ∂P i) l
      (𝓝 (∫ n : ℕ, |(n : ℝ) / V₀ - d| ∂P₀)) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (d * V₀)
  have hCut : ∀ᶠ i in l, d * V i < M := (hVol.const_mul d).eventually_lt_const hM
  have hTerm (n : ℕ) :
      Tendsto (fun i ↦ max (d - (n : ℝ) / V i) 0 * (P i).real {n}) l
        (𝓝 (max (d - (n : ℝ) / V₀) 0 * P₀.real {n})) :=
    (((tendsto_const_nhds.sub (tendsto_const_nhds.div hVol hV₀.ne')).max
      tendsto_const_nhds).mul (hLaw n))
  have hSum := tendsto_finsetSum (Finset.range M) (fun n _ ↦ hTerm n)
  rw [integral_abs_countDensity_eq_deficit_sum P₀ hI₀ hV₀ hMean₀ hM]
  refine ((hDensity.sub tendsto_const_nhds).add (hSum.const_mul 2)).congr' ?_
  filter_upwards [hCut] with i hi
  exact (integral_abs_countDensity_eq_deficit_sum (P i) (hI i) (hV i) (hMean i) hi).symm

/-- At a fixed limiting terminal width, convergence of the physical integer
occupation probabilities transfers to the normalized (L^1) deviation.
The exact canonical mean supplies the only first-moment input for the
prelimit Gibbs laws. The mesh indices may vary arbitrarily. -/
theorem tendsto_integral_abs_canonicalTerminalTotalCount_cube
    {ι : Type*} {l : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (m n : ι → ℕ) (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (site : ∀ i, Fin 3 → Fin (m i)) (cell : ∀ i, Fin 3 → Fin (n i))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i < 1 / 2)
    {a d : ℝ} (ha : 0 < a)
    (hWidth : Tendsto (fun i ↦ torusTerminalCubeWidth (b i).side (m i) (n i) (w i)) l (𝓝 a))
    (hDensity : Tendsto (fun i ↦ ((b i).particles : ℝ) / (b i).side.val ^ 3) l (𝓝 d))
    (P₀ : Measure ℕ) [IsProbabilityMeasure P₀]
    (hI₀ : Integrable (fun k : ℕ ↦ (k : ℝ)) P₀)
    (hMean₀ : (∫ k : ℕ, (k : ℝ) ∂P₀) = d * a ^ 3)
    (hLaw : ∀ j : ℕ, Tendsto (fun i ↦
      (canonicalTerminalNumberLaw (b i) (v i) (T i)
        (torusTerminalCube (b i).side (site i) (w i) (cell i))).real {j}) l (𝓝 (P₀.real {j}))) :
    Tendsto (fun i ↦ ∫ p,
      |canonicalTerminalCount (b i) (torusTerminalCube (b i).side (site i) (w i) (cell i))
        (fun _ ↦ univ) p / torusTerminalCubeWidth (b i).side (m i) (n i) (w i) ^ 3 - d|
        ∂canonicalLoopMeasure (b i) (v i) (T i)) l
      (𝓝 (∫ k : ℕ, |(k : ℝ) / a ^ 3 - d| ∂P₀)) := by
  let Q (i : ι) := torusTerminalCube (b i).side (site i) (w i) (cell i)
  let V (i : ι) := torusTerminalCubeWidth (b i).side (m i) (n i) (w i) ^ 3
  let P (i : ι) := canonicalTerminalNumberLaw (b i) (v i) (T i) (Q i)
  have hQ (i : ι) : MeasurableSet (Q i) := measurableSet_torusTerminalCube _ _ _ _
  have hV (i : ι) : 0 < V i :=
    pow_pos (torusTerminalCubeWidth_pos (b i).side (hm i) (hn i) (hw₁ i)) _
  have hVol (i : ι) : (volume : Measure (Torus (b i).side)).real (Q i) = V i := by
    rw [measureReal_def, volume_torusTerminalCube (b i).side (hm i) (hn i) (site i) (cell i)
      (hw i) (hw₁ i).le, ENNReal.toReal_ofReal (hV i).le]
  let (i : ι) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_canonicalTerminalNumberLaw (b i) (v i) (T i) (hZ i) (hQ i)
  have h (i : ι) := integral_canonicalTerminalNumberLaw (b i) (v i) (T i) (hZ i) (hQ i)
  have hPath (i : ι) := integral_abs_canonicalTerminalTotalCount_eq_numberLaw
    (b i) (v i) (T i) (hQ i) (V i) d
  exact (tendsto_integral_abs_countDensity P P₀ hV (pow_pos ha _) (hWidth.pow 3) hDensity
    (fun i ↦ (h i).1) hI₀ (fun i ↦ (h i).2.trans (by rw [hVol i]))
    hMean₀ hLaw).congr' (Eventually.of_forall (fun i ↦ (hPath i).symm))

/-- Successive fixed-width and large-width limits for the physical count.
The fixed-width input is convergence of occupation probabilities. The
limiting laws may have a decaying intensity covariance or zero covariance. -/
theorem tendsto_canonicalTerminalTotalCount_cube_successive
    {ι σ : Type*} {l : Filter ι} {lScale : Filter σ}
    (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (m n : σ → ι → ℕ) (hm : ∀ s i, 0 < m s i) (hn : ∀ s i, 0 < n s i)
    (site : ∀ s i, Fin 3 → Fin (m s i)) (cell : ∀ s i, Fin 3 → Fin (n s i))
    (w : σ → ι → ℝ) (hw : ∀ s i, 0 ≤ w s i) (hw₁ : ∀ s i, w s i < 1 / 2)
    {a : σ → ℝ} (ha : ∀ s, 0 < a s)
    (hWidth : ∀ s, Tendsto (fun i ↦ torusTerminalCubeWidth (b i).side (m s i) (n s i) (w s i))
      l (𝓝 (a s)))
    (hLarge : Tendsto (fun s ↦ a s ^ 3) lScale atTop)
    {d C : ℝ} (hDensity : Tendsto (fun i ↦ ((b i).particles : ℝ) / (b i).side.val ^ 3) l (𝓝 d))
    (P : σ → Measure ℕ) [∀ s, IsProbabilityMeasure (P s)]
    (hI : ∀ s, Integrable (fun k : ℕ ↦ (k : ℝ)) (P s))
    (hF : ∀ s, Integrable (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1)) (P s))
    (hMean : ∀ s, (∫ k : ℕ, (k : ℝ) ∂P s) = d * a s ^ 3)
    {c : (Fin 3 → ℝ) → ℝ} (hc : Measurable c) (hC : 0 ≤ C)
    (hBound : ∀ z, ‖c z‖ ≤ C) (hDecay : Tendsto c (cocompact (Fin 3 → ℝ)) (𝓝 0))
    (hPair : ∀ s, (∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂P s) =
      (d * a s ^ 3) ^ 2 + ∫ x in localClosedCube 0 (a s), ∫ y in localClosedCube 0 (a s),
        c (x - y))
    (hLaw : ∀ s (j : ℕ), Tendsto (fun i ↦
      (canonicalTerminalNumberLaw (b i) (v i) (T i)
        (torusTerminalCube (b i).side (site s i) (w s i) (cell s i))).real {j}) l (𝓝 ((P s).real {j}))) :
    ∃ L : σ → ℝ, Tendsto L lScale (𝓝 0) ∧ ∀ s, Tendsto (fun i ↦ ∫ p,
      |canonicalTerminalCount (b i) (torusTerminalCube (b i).side (site s i) (w s i) (cell s i))
        (fun _ ↦ univ) p / torusTerminalCubeWidth (b i).side (m s i) (n s i) (w s i) ^ 3 - d|
        ∂canonicalLoopMeasure (b i) (v i) (T i)) l (𝓝 (L s)) := by
  let Q (s : σ) := localClosedCube 0 (a s)
  have hV (s : σ) : (volume : Measure (Fin 3 → ℝ)).real (Q s) = a s ^ 3 := by
    rw [measureReal_def, volume_localClosedCube 0 (ha s).le,
      ENNReal.toReal_ofReal (pow_nonneg (ha s).le _)]
  have hFinite (s : σ) : (volume : Measure (Fin 3 → ℝ)) (Q s) ≠ ∞ := by
    rw [volume_localClosedCube 0 (ha s).le]
    exact ENNReal.ofReal_ne_top
  have hVolume : Tendsto (fun i ↦ (volume : Measure (Fin 3 → ℝ)).real (Q i)) lScale atTop :=
    hLarge.congr' (Eventually.of_forall fun s ↦ (hV s).symm)
  have hLim := (tendsto_terminalCount_of_factorialMoments volume Q hFinite hVolume P
    (fun _ k ↦ (k : ℝ)) hc hC hBound hDecay hI hF
    (fun s ↦ (hMean s).trans (by rw [hV s]))
    (fun s ↦ (hPair s).trans (by rw [hV s]))).2
  simp_rw [hV] at hLim
  refine ⟨fun s ↦ ∫ k : ℕ, |(k : ℝ) / a s ^ 3 - d| ∂P s, hLim, fun s ↦ ?_⟩
  exact tendsto_integral_abs_canonicalTerminalTotalCount_cube b v T hZ
    (m s) (n s) (hm s) (hn s) (site s) (cell s) (w s) (hw s) (hw₁ s)
    (ha s) (hWidth s) hDensity (P s) (hI s) (hMean s) (hLaw s)

end
end BoseEinstein
