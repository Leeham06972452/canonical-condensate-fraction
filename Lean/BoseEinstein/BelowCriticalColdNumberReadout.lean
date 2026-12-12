import BoseEinstein.BelowCriticalColdTerminalPopulation
import BoseEinstein.CanonicalLocalEquilibriumColdLimit
import BoseEinstein.CanonicalTerminalNeumannOccupationLimit
import BoseEinstein.CartesianCutExponentialBranch

/-! # Fixed-cube occupation readout from the cold local state -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology
open private cartesianCutVolume coherentCountWeight measurable_coherentCountWeight from
  BoseEinstein.CanonicalTerminalCoherentProjection
open private constantContinuousAmplitude measurable_constantContinuousAmplitude from
  BoseEinstein.CanonicalLocalEquilibriumColdLimit

noncomputable section

/-- The number projector on the cold coherent state reads the constant
amplitude count measure, with the same physical half-open cube. -/
theorem coldCoherentMixture_numberProjection (L : SideLength) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (k : ℕ) :
    let Q := localHalfOpenCube 0 L.val
    let orbital := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    (halfOpenCoherentMixture L (coldCoherentAmplitudeLaw μ) orbital (cartesianCutNumberProjection Q k)).re =
      (cartesianCoherentCountMixture Q μ (fun (z : ℂ) _ ↦ z)).real {k} := by
  intro Q orbital
  let ν := coldCoherentAmplitudeLaw μ
  have hMeas := measurable_localContinuousFieldCartesian
  have hInt := integrable_sq_localContinuousFieldCartesian L
  have hExpect := integrable_cartesianCoherentFock_expectation Q ν hMeas hInt
  have hFinite : IsFiniteMeasure (cartesianCutVolume Q) :=
    ⟨by
      rw [cartesianCutVolume, Measure.restrict_apply_univ]
      exact (measure_mono (localHalfOpenCube_subset_closedCube _ _)).trans_lt
        (isCompact_localClosedCube 0 L.val).measure_lt_top⟩
  rw [halfOpenCoherentMixture_eq_spatial L hMeas hInt ν,
    cartesianCoherentCountMixture_eq_integral_projection ν hMeas hInt k hExpect]
  simp only [measureReal_def, cartesianCoherentCountMixture_apply]
  congr 1
  rw [show ν = Measure.map constantContinuousAmplitude μ from rfl,
    lintegral_map (measurable_coherentCountWeight hMeas k) measurable_constantContinuousAmplitude]
  rfl

/-- Norm convergence of the fixed-cube cold states on the actual box filter.
The cut state is set to zero until the fixed chart fits inside the box. -/
def BelowCriticalColdLocalLimit (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) : Prop :=
  let b (p : ℕ × Box) := scaledBox (hρ p.1) p.2
  ∀ L : SideLength,
    let Q := localHalfOpenCube 0 L.val
    ∃ (J : (p : ℕ × Box) → Finset (Fin (b p).particles) → Type)
      (B : ∀ p S, HilbertBasis (J p S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b p) S Q))),
      Tendsto (fun p ↦ if h : L.val ≤ (b p).side.val then
        canonicalCartesianCutExpectation (b p) (measurableSet_localHalfOpenCube 0 L.val)
          (localHalfOpenCube_subset_of_le h) (B p) (v.densityDilation (hρ p.1))
            (densityDilationTemperature (hρ p.1) (T p.1)) else 0) (volumeThenDilute atTop ρ)
        (𝓝 (halfOpenCoherentMixture L (coldCoherentAmplitudeLaw (condensatePhaseLaw 1))
          (halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
            (integrable_sq_localContinuousFieldCartesian L))))

/-- The cold local-state convergence implies the fixed-window count law
without reducing the ordered box filter to a diagonal sequence. -/
theorem BelowCriticalColdLocalLimit.numberLimit
    {v : Interaction} {ρ : ℕ → ℝ} {T : ℕ → Temperature} {hρ : ∀ i, 0 < ρ i}
    (h : BelowCriticalColdLocalLimit v ρ T hρ) (hρ₀ : Tendsto ρ atTop (𝓝 0)) :
    BelowCriticalColdNumberLimit v ρ T hρ := by
  intro a ha k
  let L : SideLength := ⟨a, ha⟩
  let Q := localHalfOpenCube 0 a
  let b (p : ℕ × Box) := scaledBox (hρ p.1) p.2
  let u (p : ℕ × Box) := v.densityDilation (hρ p.1)
  let τ (p : ℕ × Box) := densityDilationTemperature (hρ p.1) (T p.1)
  obtain ⟨_, B, hState⟩ := h L
  let eval : LocalExpectation (CartesianCutFock Q) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (cartesianCutNumberProjection Q k)).restrictScalars ℝ)
  have hZ := eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀
  have hFit := (tendsto_scaledBox_side_volumeThenDilute atTop ρ hρ).eventually_ge_atTop L.val
  have hEval := eval.continuous.continuousAt.tendsto.comp hState
  rw [show eval (halfOpenCoherentMixture L (coldCoherentAmplitudeLaw (condensatePhaseLaw 1))
        (halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
          (integrable_sq_localContinuousFieldCartesian L))) =
        (cartesianCoherentCountMixture Q (condensatePhaseLaw 1) (fun (z : ℂ) _ ↦ z)).real {k} from
      coldCoherentMixture_numberProjection L (condensatePhaseLaw 1) k] at hEval
  refine hEval.congr' ?_
  filter_upwards [hFit, hZ] with p hp hZp
  have hRead := canonicalCartesianCutExpectation_numberProjection (b p)
    (measurableSet_localHalfOpenCube 0 L.val) (localHalfOpenCube_subset_of_le hp)
    (fun S ↦ physicalCutNeumannBasis (b p) S 0 L.property) (B p) (u p) (τ p) hZp k
  change eval (if h : L.val ≤ (b p).side.val then canonicalCartesianCutExpectation (b p)
    (measurableSet_localHalfOpenCube 0 L.val) (localHalfOpenCube_subset_of_le h) (B p) (u p) (τ p) else 0) = _
  rw [dite_eq_left hp]
  exact hRead.trans (congrArg (fun M : Measure ℕ ↦ M.real {k})
    (canonicalTerminalNumberLaw_halfOpen_eq_terminalCube (b p) (u p) (τ p) a))

/-- The physical cold local-state limit and the path estimates together
give the dilute endpoint lower bound in the original units. -/
theorem eventually_openCycleEndpointAverage_ge_of_coldLocalLimit_and_pathBounds
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (hρ₀ : Tendsto ρ atTop (𝓝[>] 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ a : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2) (ha : 0 < a)
    (hLocal : BelowCriticalColdLocalLimit v ρ T hρ)
    (hPath : BelowCriticalColdSubperiodPathBounds v ρ T hρ base ζ a) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      ENNReal.ofReal (ρ i * (idealFraction (ρ i) (T i) - ε)) ≤ openCycleEndpointAverage b v (T i) := by
  have hρZero := hρ₀.mono_right nhdsWithin_le_nhds
  exact eventually_openCycleEndpointAverage_ge_of_coldSubperiodStatistics v ρ T hρ hρ₀ hCold
    hBase hContract hζ hζb ha (hPath.with_numberLimit hρZero (by omega) (hLocal.numberLimit hρZero))

end
end BoseEinstein
