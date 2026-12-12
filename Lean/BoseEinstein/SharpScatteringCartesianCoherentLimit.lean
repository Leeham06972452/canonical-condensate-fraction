import BoseEinstein.SharpScatteringCartesianObservable
import BoseEinstein.LocalScatteringObservableCoherent
import BoseEinstein.LocalEquilibriumOrbitalMeasurability

/-!
# The local annular observable in a coherent-state mixture
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology
open private cartesianCutVolume memLp_cartesianCoherentAmplitude from
  BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

set_option maxHeartbeats 1200000 in
/-- The expectation of the physical shell test in a coherent mixture is
obtained by monotone convergence of the bounded Cartesian number cutoffs. -/
theorem coherentCartesianShellIntegral_le_liminf_of_truncations {Ω I : Type*} [MeasurableSpace Ω]
    {filt : Filter I} [NeBot filt]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] {l : ℝ} (hl : 0 < l)
    (φ : Ω → (Fin 3 → ℝ) → ℂ) (hφ : Measurable (fun p : Ω × (Fin 3 → ℝ) ↦ φ p.1 p.2))
    (h₂ : ∀ a, Integrable (fun x ↦ ‖φ a x‖ ^ 2) (cartesianCutVolume (annularScatteringCutCube l)))
    {s : I → LocalExpectation (CartesianCutFock (annularScatteringCutCube l))}
    (hs : Tendsto s filt (𝓝 (∫ a, vectorExpectation (cartesianCoherentFockVector
      (hφ.comp measurable_prodMk_left) (h₂ a)) ∂ρ))) (G : I → ℝ≥0∞)
    (hG : ∀ N, ∀ᶠ i in filt, ENNReal.ofReal (s i (annularScatteringCartesianTruncation hl N)).re ≤ G i) :
    let μ := cartesianCutVolume (annularScatteringCutCube l)
    (∫⁻ a, ∫⁻ y in annularScatteringPartnerCube l, ENNReal.ofReal (‖φ a y‖ ^ 2) *
      ENNReal.ofReal (‖coherentShellAverage μ (annularScatteringCartesianKernel l) (φ a) y‖ ^ 2) *
      ENNReal.ofReal (Real.exp (-(∫ x in Prod.mk y ⁻¹' annularScatteringCartesianExclusion l,
        ‖φ a x‖ ^ 2 ∂μ))) ∂μ ∂ρ) ≤ liminf G filt := by
  let μ := cartesianCutVolume (annularScatteringCutCube l)
  let K := annularScatteringCartesianKernel l
  let Q := annularScatteringPartnerCube l
  let D := annularScatteringCartesianExclusion l
  let hK := measurable_annularScatteringCartesianKernel l
  let hQ : MeasurableSet Q := measurableSet_localHalfOpenCube _ _
  let hD := measurableSet_annularScatteringCartesianExclusion l
  let C := (sharpScatteringAnnulus_data hl).2.2.2.choose
  let hC := annularScatteringCartesianKernel_rowBound hl
  let A (n : ℕ) := isolatedShellSectorOperator (ι := Fin n) μ K Q D hK hQ hD C hC
  let B := annularScatteringCartesianTruncation hl
  let u (a : Ω) := cartesianCoherentFockVector (hφ.comp measurable_prodMk_left) (h₂ a)
  let w (n : ℕ) (a : Ω) := ENNReal.ofReal (⟪u a n, A n (u a n)⟫_ℂ).re
  let f (N : ℕ) (a : Ω) := ENNReal.ofReal (vectorExpectation (u a) (B N)).re
  have hI := integrable_cartesianCoherentFock_expectation (annularScatteringCutCube l) ρ hφ h₂
  have hPos (n : ℕ) (a : Ω) : 0 ≤ (⟪u a n, A n (u a n)⟫_ℂ).re := by
    dsimp only [A]
    rw [isolatedShellSectorOperator_quadratic]
    positivity
  have hCoeff (N : ℕ) (a : Ω) : f N a = ∑ n ∈ Finset.range (N + 1), w n a := by
    unfold f
    rw [vectorExpectation_apply, show B N = isolatedShellTruncation μ K Q D hK hQ hD C hC N from rfl,
      isolatedShellTruncation_quadratic, Complex.re_sum,
      ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hPos n a)]
  have hEval (N : ℕ) :
      Integrable (fun a ↦ (vectorExpectation (u a) (B N)).re) ρ ∧
      (∫ a, (vectorExpectation (u a) (B N)).re ∂ρ) = ( (∫ a, vectorExpectation (u a) ∂ρ) (B N)).re := by
    let L := Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (B N)).restrictScalars ℝ)
    exact ⟨L.integrable_comp hI, L.integral_comp_comm hI⟩
  have hMeas (N : ℕ) : AEMeasurable (f N) ρ := (hEval N).1.aemeasurable.ennreal_ofReal
  have hMono : Monotone f := by
    intro n m hnm a
    rw [hCoeff, hCoeff]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))
  have hPoint (a : Ω) :
      (∫⁻ y in Q, ENNReal.ofReal (‖φ a y‖ ^ 2) * ENNReal.ofReal (‖coherentShellAverage μ K (φ a) y‖ ^ 2) *
        ENNReal.ofReal (Real.exp (-(∫ x in Prod.mk y ⁻¹' D, ‖φ a x‖ ^ 2 ∂μ))) ∂μ) ≤ ⨆ N, f N a := by
    have hφa : Measurable (φ a) := hφ.comp measurable_prodMk_left
    have hU (n : ℕ) : u a n =ᵐ[shellConfigurationMeasure μ (Fin n)] coherentSectorAmplitude μ (φ a) n :=
      (memLp_cartesianCoherentAmplitude (hφ.comp measurable_prodMk_left) (h₂ a) n).coeFn_toLp
    rw [← coherentShellAverage_isolated_tsum μ (K := K) (D := D) hK hφa (h₂ a) hQ hD]
    simp_rw [← isolatedShellSectorOperator_coherent μ (K := K) (D := D) hK hφa (h₂ a) hQ hD hC _ _ (hU _)]
    change (∑' n, w (n + 2) a) ≤ ⨆ N, f N a
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ (le_trans ?_ (le_iSup (fun M ↦ f M a) (N + 2)))
    rw [hCoeff, Finset.sum_range_succ', Finset.sum_range_succ']
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N))).trans
      (le_self_add.trans le_self_add)
  have hMix (N : ℕ) : (∫⁻ a, f N a ∂ρ) = ENNReal.ofReal ((∫ a, vectorExpectation (u a) ∂ρ) (B N)).re := by
    rw [← (hEval N).2, ofReal_integral_eq_lintegral_ofReal (hEval N).1
      (Eventually.of_forall fun a ↦ annularScatteringCartesianTruncation_nonneg hl N (u a))]
  calc
    _ ≤ ∫⁻ a, ⨆ N, f N a ∂ρ := lintegral_mono hPoint
    _ = ⨆ N, ∫⁻ a, f N a ∂ρ := lintegral_iSup' hMeas (Eventually.of_forall fun a _ _ h ↦ hMono h a)
    _ ≤ liminf G filt := by
      simp_rw [hMix]
      exact iSup_localExpectation_le_liminf_of_truncations hs B G hG

end
end BoseEinstein
