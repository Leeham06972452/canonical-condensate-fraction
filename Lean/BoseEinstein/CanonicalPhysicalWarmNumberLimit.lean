import BoseEinstein.CanonicalPhysicalWarmLocalLimit
import BoseEinstein.CanonicalTerminalNeumannOccupationLimit
import BoseEinstein.CartesianCutExponentialBranch
import BoseEinstein.CanonicalTerminalOccupationRounding

/-! # Actual warm terminal occupation in the ordered limits -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

private theorem continuousFieldCoherentMixture_numberProjection (L : SideLength)
    (ν : Measure (ContinuousMap Position ℂ)) [IsProbabilityMeasure ν] (k : ℕ) :
    let Q := localHalfOpenCube 0 L.val
    let orbital := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    (halfOpenCoherentMixture L ν orbital (cartesianCutNumberProjection Q k)).re =
      (cartesianCoherentCountMixture Q ν localContinuousFieldCartesian).real {k} := by
  intro Q orbital
  let hMeas := measurable_localContinuousFieldCartesian
  let hInt := integrable_sq_localContinuousFieldCartesian L
  have hExpect := integrable_cartesianCoherentFock_expectation Q ν hMeas hInt
  have : IsFiniteMeasure (cartesianCutVolume Q) := ⟨by
    rw [cartesianCutVolume, Measure.restrict_apply_univ]
    exact (measure_mono (localHalfOpenCube_subset_closedCube _ _)).trans_lt
      (isCompact_localClosedCube 0 L.val).measure_lt_top⟩
  rw [halfOpenCoherentMixture_eq_spatial L hMeas hInt ν,
    cartesianCoherentCountMixture_eq_integral_projection ν hMeas hInt k hExpect]

/-- The actual terminal occupation atoms converge to the mixed-Poisson
atoms of the stationary thermal field with uniform condensate phase. -/
theorem belowCriticalWarmNumberLimit_from_physical
    {ι : Type*} {dilute : Filter ι} [NeBot dilute] (v : Interaction) (ρ : ι → ℝ)
    (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) dilute (𝓝 θ))
    (A : SideLength) (k : ℕ) :
    let βlim := (4 * Real.pi) / (idealTemperature 1 * θ)
    let hβlim : 0 < βlim := div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos (idealTemperature_pos one_pos) hθ)
    let ν := thermalCoherentAmplitudeLaw hβlim (condensatePhaseLaw (Real.sqrt (1 - θ ^ (3 / 2 : ℝ))))
    let B (p : ι × Box) := scaledBox (hρ p.1) p.2
    Tendsto (fun p ↦ (canonicalTerminalNumberLaw (B p) (v.densityDilation (hρ p.1))
      (densityDilationTemperature (hρ p.1) (T p.1)) (localTorusPositionLift (B p).side ⁻¹' cartesianTerminalCube A.val)).real {k})
      (volumeThenDilute dilute ρ)
      (𝓝 ((cartesianCoherentCountMixture (localHalfOpenCube 0 A.val) ν localContinuousFieldCartesian).real {k})) := by
  intro βlim hβlim ν B
  let Q := localHalfOpenCube 0 A.val
  let w (p : ι × Box) := v.densityDilation (hρ p.1)
  let τ (p : ι × Box) := densityDilationTemperature (hρ p.1) (T p.1)
  obtain ⟨_, basis, hState⟩ := belowCriticalWarmLocalLimit_from_physical v ρ T hρ hρ₀ hθ hθ₁ hWarm A
  let eval : LocalExpectation (CartesianCutFock Q) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (cartesianCutNumberProjection Q k)).restrictScalars ℝ)
  have hZ := eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀
  have hFit := (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).eventually_ge_atTop A.val
  have hEval := eval.continuous.continuousAt.tendsto.comp hState
  have hRead : eval (halfOpenCoherentMixture A ν (halfOpenFieldOrbital A measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian A))) =
      (cartesianCoherentCountMixture Q ν localContinuousFieldCartesian).real {k} :=
    continuousFieldCoherentMixture_numberProjection A ν k
  change Tendsto _ _ (𝓝 (eval (halfOpenCoherentMixture A ν (halfOpenFieldOrbital A
    measurable_localContinuousFieldCartesian (integrable_sq_localContinuousFieldCartesian A))))) at hEval
  rw [hRead] at hEval
  refine hEval.congr' ?_
  filter_upwards [hFit, hZ] with p hp hZp
  have hProj := canonicalCartesianCutExpectation_numberProjection (B p)
    (measurableSet_localHalfOpenCube 0 A.val) (localHalfOpenCube_subset_of_le hp)
    (fun S ↦ physicalCutNeumannBasis (B p) S 0 A.property) (basis p) (w p) (τ p) hZp k
  change eval (if h : A.val ≤ (B p).side.val then canonicalCartesianCutExpectation (B p)
    (measurableSet_localHalfOpenCube 0 A.val) (localHalfOpenCube_subset_of_le h) (basis p) (w p) (τ p) else 0) = _
  rw [dite_eq_left hp]
  exact hProj.trans (congrArg (fun M : Measure ℕ ↦ M.real {k})
    (canonicalTerminalNumberLaw_halfOpen_eq_terminalCube (B p) (w p) (τ p) A.val))

/-- Widths approaching the target in the ordered limit have the same
limiting warm occupation law at every translated terminal subcell. -/
theorem belowCriticalWarmRoundedNumberLimit_from_physical
    {ι : Type*} {dilute : Filter ι} [NeBot dilute] (v : Interaction) (ρ : ι → ℝ)
    (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) dilute (𝓝 θ))
    (A : SideLength) (k : ℕ) :
    let βlim := (4 * Real.pi) / (idealTemperature 1 * θ)
    let hβlim : 0 < βlim := div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos (idealTemperature_pos one_pos) hθ)
    let ν := thermalCoherentAmplitudeLaw hβlim (condensatePhaseLaw (Real.sqrt (1 - θ ^ (3 / 2 : ℝ))))
    let B (p : ι × Box) := scaledBox (hρ p.1) p.2
    ∀ (m n : ι × Box → ℕ) (_hm : ∀ p, 0 < m p) (_hn : ∀ p, 0 < n p)
      (site : ∀ p, Fin 3 → Fin (m p)) (cell : ∀ p, Fin 3 → Fin (n p))
      (r : ι × Box → ℝ) (_hr : ∀ p, 0 ≤ r p) (_hr₁ : ∀ p, r p < 1 / 2),
    Tendsto (fun p ↦ torusTerminalCubeWidth (B p).side (m p) (n p) (r p)) (volumeThenDilute dilute ρ) (𝓝 A.val) →
    Tendsto (fun p ↦ (canonicalTerminalNumberLaw (B p) (v.densityDilation (hρ p.1))
      (densityDilationTemperature (hρ p.1) (T p.1)) (torusTerminalCube (B p).side (site p) (r p) (cell p))).real {k})
      (volumeThenDilute dilute ρ)
      (𝓝 ((cartesianCoherentCountMixture (localHalfOpenCube 0 A.val) ν localContinuousFieldCartesian).real {k})) := by
  intro βlim hβlim ν B m n hm hn site cell r hr hr₁ hWidth
  let F := volumeThenDilute dilute ρ
  let w (p : ι × Box) := v.densityDilation (hρ p.1)
  let τ (p : ι × Box) := densityDilationTemperature (hρ p.1) (T p.1)
  let C := {p : ι × Box | 0 < interactionPartitionFunction (B p) (w p) (τ p)}
  let i : C → ι × Box := Subtype.val
  have hC : range i ∈ F := by
    rw [show range i = C from Subtype.range_coe]
    exact eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀
  have hI : Tendsto i (comap i F) F := tendsto_comap
  have hL := (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).eventually_gt_atTop A.val
  have hDensity := tendsto_scaledBox_density_volumeThenDilute dilute ρ hρ
  have hNum := belowCriticalWarmNumberLimit_from_physical v ρ T hρ hρ₀ hθ hθ₁ hWarm A
  have h := tendsto_canonicalTerminalNumberLaw_cube_of_fixed (B ∘ i) (w ∘ i) (τ ∘ i) (fun p ↦ p.property)
    (m ∘ i) (n ∘ i) (fun p ↦ hm (i p)) (fun p ↦ hn (i p)) (fun p ↦ site (i p)) (fun p ↦ cell (i p))
    (r ∘ i) (fun p ↦ hr (i p)) (fun p ↦ hr₁ (i p)) A.property.le (hI.eventually hL)
    (hWidth.comp hI) (hDensity.comp hI) (cartesianCoherentCountMixture (localHalfOpenCube 0 A.val) ν
      localContinuousFieldCartesian) (fun j ↦ (hNum j).comp hI) k
  change Tendsto _ F _
  rw [← map_comap_of_mem hC, tendsto_map'_iff]
  exact h

end
end BoseEinstein
