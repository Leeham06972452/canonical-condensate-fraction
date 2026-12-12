import BoseEinstein.CanonicalSubperiodTerminalIntensityBounds
import BoseEinstein.CanonicalTerminalGaussianCountLimit
import BoseEinstein.CanonicalTerminalOccupationRounding

/-! # Phase-zero terminal population in the cold branch -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology
open private cartesianCutVolume coherentCountWeight from BoseEinstein.CanonicalTerminalCoherentProjection
open private measurable_coherentSectorIndex from BoseEinstein.LocalEquilibriumDensityReadout

noncomputable section

/-- For equal-width terminal cubes the physical population deviation is
independent of both the mesh site and the terminal subdivision index. -/
theorem canonicalSubperiodTerminalCountDeviation_eq_of_terminalCubes
    (b : Box) (v : Interaction) (T : Temperature) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (i j : Fin 3 → Fin m) (k l : Fin 3 → Fin n) {w : ℝ} (hw : 0 ≤ w) (hwHalf : w < 1 / 2)
    (target : ℝ) :
    canonicalSubperiodTerminalCountDeviation b v T (torusTerminalCube b.side i w k) target =
      canonicalSubperiodTerminalCountDeviation b v T (torusTerminalCube b.side j w l) target := by
  let a := torusTerminalCubeWidth b.side m n w
  have hLaw (s : Fin 3 → Fin m) (t : Fin 3 → Fin n) :
      canonicalTerminalNumberLaw b v T (torusTerminalCube b.side s w t) =
        canonicalTerminalNumberLaw b v T (zeroTorusTerminalCube b.side a) := by
    obtain ⟨z, hz⟩ := torusTerminalCube_eq_image_zero b.side hm hn s t hw hwHalf
    rw [hz, canonicalTerminalNumberLaw_image_add b v T z (measurableSet_zeroTorusTerminalCube _ _)]
  have hVol (s : Fin 3 → Fin m) (t : Fin 3 → Fin n) :
      (volume : Measure (Torus b.side)).real (torusTerminalCube b.side s w t) = a ^ 3 := by
    rw [Measure.real, volume_torusTerminalCube b.side hm hn s t hw hwHalf.le,
      ENNReal.toReal_ofReal (pow_nonneg (torusTerminalCubeWidth_pos b.side hm hn hwHalf).le _)]
  simp_rw [canonicalSubperiodTerminalCountDeviation, hVol,
    integral_abs_canonicalTerminalTotalCount_eq_numberLaw b v T (measurableSet_torusTerminalCube _ _ _ _), hLaw]

/-- The cold coherent reference with a uniform phase has Poisson number
moments. Its intensity covariance vanishes even before taking large cubes. -/
theorem cartesianCoherentCountMixture_constantPhase_moments (a : ℝ) (ha : 0 ≤ a) (r : ℝ) :
    let Q := localClosedCube 0 a
    let P := cartesianCoherentCountMixture Q (condensatePhaseLaw r) (fun (z : ℂ) _ ↦ z)
    IsProbabilityMeasure P ∧
      (Integrable (fun n : ℕ ↦ (n : ℝ)) P ∧ (∫ n : ℕ, (n : ℝ) ∂P) = r ^ 2 * a ^ 3) ∧
      (Integrable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1)) P ∧
        (∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂P) = (r ^ 2 * a ^ 3) ^ 2) := by
  intro Q P
  let μ := condensatePhaseLaw r
  let ν := cartesianCutVolume Q
  let φ (z : ℂ) (_ : Fin 3 → ℝ) := z
  let Pos := coherentPositionMixture μ ν φ
  have hQ : IsCompact Q := isCompact_localClosedCube 0 a
  let : IsFiniteMeasure ν := ⟨by simpa only [ν, cartesianCutVolume, Measure.restrict_apply_univ] using hQ.measure_lt_top⟩
  have hVol : (volume : Measure (Fin 3 → ℝ)).real Q = a ^ 3 := by
    rw [measureReal_def, volume_localClosedCube 0 ha, ENNReal.toReal_ofReal (pow_nonneg ha _)]
  have hφ : Measurable (fun p : ℂ × (Fin 3 → ℝ) ↦ φ p.1 p.2) := measurable_fst
  have hφ₂ (z : ℂ) : Integrable (fun x ↦ ‖φ z x‖ ^ 2) ν := by
    exact integrable_const (‖z‖ ^ 2)
  have hNorm : ∀ᵐ z ∂μ, ‖z‖ ^ 2 = r ^ 2 := ae_norm_sq_condensatePhaseLaw r
  have hPoint (x : Fin 3 → ℝ) : Integrable (fun z ↦ ‖φ z x‖ ^ 2) μ ∧
      (∫ z, ‖φ z x‖ ^ 2 ∂μ) = r ^ 2 := by
    have hEq : (fun z ↦ ‖φ z x‖ ^ 2) =ᵐ[μ] fun _ ↦ r ^ 2 := hNorm
    exact ⟨(integrable_const _).congr hEq.symm, (integral_congr_ae hEq).trans (by simp [μ])⟩
  have hPair (x y : Fin 3 → ℝ) : Integrable (fun z ↦ ‖φ z x‖ ^ 2 * ‖φ z y‖ ^ 2) μ ∧
      (∫ z, ‖φ z x‖ ^ 2 * ‖φ z y‖ ^ 2 ∂μ) = (r ^ 2) ^ 2 + (fun _ ↦ (0 : ℝ)) (x - y) := by
    have hEq : (fun z ↦ ‖φ z x‖ ^ 2 * ‖φ z y‖ ^ 2) =ᵐ[μ] fun _ ↦ (r ^ 2) ^ 2 :=
      hNorm.mono fun z hz ↦ by simp only [φ, hz, pow_two]
    exact ⟨(integrable_const _).congr hEq.symm, (integral_congr_ae hEq).trans (by simp [μ])⟩
  have hMom := coherentPositionMixture_terminal_moments μ volume hQ.measure_lt_top.ne hφ hφ₂
    (C := 0) measurable_const (by simp) hPoint hPair
  have hMap : P = Pos.map Sigma.fst := cartesianCoherentCountMixture_eq_map_position μ hφ hφ₂
  have hTest (F : ℕ → ℝ) (hF : Integrable (fun z ↦ F z.1) Pos) :
      Integrable F P ∧ (∫ n, F n ∂P) = ∫ z, F z.1 ∂Pos := by
    rw [hMap]
    have hM := (measurable_of_countable F).aestronglyMeasurable (μ := Pos.map Sigma.fst)
    exact ⟨(integrable_map_measure hM measurable_coherentSectorIndex.aemeasurable).2 hF,
      integral_map measurable_coherentSectorIndex.aemeasurable hM⟩
  have h₁ := hTest (fun n ↦ (n : ℝ)) hMom.1.1
  have h₂ := hTest (fun n ↦ (n : ℝ) * ((n : ℝ) - 1)) hMom.2.1
  refine ⟨isProbabilityMeasure_cartesianCoherentCountMixture μ hφ hφ₂,
    ⟨h₁.1, h₁.2.trans (hMom.1.2.trans (by rw [hVol]))⟩, ⟨h₂.1, h₂.2.trans ?_⟩⟩
  simpa only [hVol, integral_zero, add_zero] using hMom.2.2

set_option maxHeartbeats 650000 in
/-- Fixed-cube convergence to the cold coherent phase law gives the actual
subperiod population estimate after terminal width rounding and then
large width. The mesh sites and subdivision indices may vary arbitrarily. -/
theorem tendsto_canonicalSubperiodTerminalCountDeviation_cold
    {ι σ : Type*} {f : Filter ι} {g : Filter σ}
    (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (T i))
    (m n : σ → ι → ℕ) (hm : ∀ s i, 0 < m s i) (hn : ∀ s i, 0 < n s i)
    (site : ∀ s i, Fin 3 → Fin (m s i)) (cell : ∀ s i, Fin 3 → Fin (n s i))
    (w : σ → ι → ℝ) (hw : ∀ s i, 0 ≤ w s i) (hwHalf : ∀ s i, w s i < 1 / 2)
    {a : σ → ℝ} (ha : ∀ s, 0 < a s) (haL : ∀ s, ∀ᶠ i in f, a s < (b i).side.val)
    (hWidth : ∀ s, Tendsto (fun i ↦ torusTerminalCubeWidth (b i).side (m s i) (n s i) (w s i)) f (𝓝 (a s)))
    (hLarge : Tendsto (fun s ↦ a s ^ 3) g atTop)
    (hDensity : Tendsto (fun i ↦ ((b i).particles : ℝ) / (b i).side.val ^ 3) f (𝓝 1))
    (hLaw : ∀ s (k : ℕ), Tendsto (fun i ↦ (canonicalTerminalNumberLaw (b i) (v i) (T i)
      (localTorusPositionLift (b i).side ⁻¹' cartesianTerminalCube (a s))).real {k}) f
      (𝓝 ((cartesianCoherentCountMixture (localHalfOpenCube 0 (a s)) (condensatePhaseLaw 1)
        (fun (z : ℂ) _ ↦ z)).real {k}))) :
    ∃ L : σ → ℝ, Tendsto L g (𝓝 0) ∧ ∀ s, Tendsto (fun i ↦
      canonicalSubperiodTerminalCountDeviation (b i) (v i) (T i)
        (torusTerminalCube (b i).side (site s i) (w s i) (cell s i)) 1) f (𝓝 (L s)) := by
  let P (s : σ) := cartesianCoherentCountMixture (localClosedCube 0 (a s))
    (condensatePhaseLaw 1) (fun (z : ℂ) _ ↦ z)
  have hMom (s : σ) := cartesianCoherentCountMixture_constantPhase_moments (a s) (ha s).le 1
  let (s : σ) : IsProbabilityMeasure (P s) := (hMom s).1
  have hLawMesh (s : σ) (k : ℕ) : Tendsto (fun i ↦ (canonicalTerminalNumberLaw (b i) (v i) (T i)
      (torusTerminalCube (b i).side (site s i) (w s i) (cell s i))).real {k}) f (𝓝 ((P s).real {k})) := by
    have hEq : cartesianCoherentCountMixture (localHalfOpenCube 0 (a s)) (condensatePhaseLaw 1)
        (fun (z : ℂ) (_ : Fin 3 → ℝ) ↦ z) = P s := by
      apply Measure.ext_of_singleton
      intro j
      simp only [P, cartesianCoherentCountMixture_apply]
      apply lintegral_congr
      intro z
      unfold coherentCountWeight
      rw [show cartesianCutVolume (localHalfOpenCube 0 (a s)) = cartesianCutVolume (localClosedCube 0 (a s)) from
        restrict_localHalfOpenCube_eq 0 (a s)]
    exact tendsto_canonicalTerminalNumberLaw_cube_of_fixed b v T hZ (m s) (n s) (hm s) (hn s) (site s)
      (cell s) (w s) (hw s) (hwHalf s) (ha s).le (haL s) (hWidth s) hDensity (P s)
      (fun j ↦ by
        have h := hLaw s j
        rw [hEq] at h
        simpa only [cartesianTerminalCube] using h) k
  obtain ⟨L, hLimit, hDev⟩ := tendsto_canonicalTerminalTotalCount_cube_successive b v T hZ m n hm hn
    site cell w hw hwHalf ha hWidth hLarge hDensity P (fun s ↦ (hMom s).2.1.1)
    (fun s ↦ (hMom s).2.2.1) (fun s ↦ by simpa only [one_pow] using (hMom s).2.1.2)
    (c := fun _ ↦ 0) (C := 0) measurable_const le_rfl (by simp) tendsto_const_nhds
    (fun s ↦ by simpa only [one_pow, integral_zero, add_zero] using (hMom s).2.2.2) hLawMesh
  refine ⟨L, hLimit, fun s ↦ (hDev s).congr' (Eventually.of_forall fun i ↦ ?_)⟩
  simp only [canonicalSubperiodTerminalCountDeviation, measureReal_def,
    volume_torusTerminalCube (b i).side (hm s i) (hn s i) (site s i) (cell s i)
    (hw s i) (hwHalf s i).le, ENNReal.toReal_ofReal
    (pow_nonneg (torusTerminalCubeWidth_pos (b i).side (hm s i) (hn s i) (hwHalf s i)).le _)]

end
end BoseEinstein
