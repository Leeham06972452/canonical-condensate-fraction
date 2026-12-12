import BoseEinstein.SparseProbeInitialBathLargeMovement

/-! Initial bath loss from local geometry and the buffered one-path law. -/

namespace BoseEinstein

open MeasureTheory Set ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private abbrev BathPath (L : SideLength) := ConfigurationPath 1 L

open private orientedFreeBathPath measurable_orientedFreeBathPath from BoseEinstein.SparseProbeBathContact

set_option maxHeartbeats 1200000 in
/-- If integrating the nearby-anchor contribution from a single free
path costs at most the two cubic covering factors, then the actual
tilted initial bath contribution vanishes with the buffer. -/
theorem exists_sparseProbe_initialBathLocalBudget_le :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (b : Box) (v : Interaction) (T : Temperature)
      (w : Torus b.side → ℝ) (q : ℝ≥0∞) (branch : Bool) (a d : Time)
      {radius : ℝ}, 0 < radius → 0 ≤ sparseProbeBathBinDuration T a d →
      sparseProbeBathBinDuration T a d ≤ 1 →
      ∀ {D : Torus b.side → ℝ≥0∞}, Measurable D →
        ∀ [SFinite ((volume : Measure (Torus b.side)).withDensity D)] (A C : ℝ≥0∞),
      sparseProbeBathIntensity b v T w q branch a d ≤ C •
        (sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) D false +
          sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) D true) →
      ∀ {F : BathPath b.side → ℝ≥0∞}, Measurable F →
        (∀ (rev : Bool) (f : HalfIncrementPath),
          (∫⁻ x : Torus b.side, D x * F (orientedFreeBathPath b.side rev (x, f))) ≤
            A * {f : HalfIncrementPath | radius < 3 * ‖f‖}.indicator
              (fun f ↦ ENNReal.ofReal ((1 + 3 * ‖f‖) ^ 6)) f) →
      (∫⁻ p, F p ∂sparseProbeBathIntensity b v T w q branch a d) ≤
        C * (A * (ENNReal.ofReal (Real.sqrt (sparseProbeBathBinDuration T a d) / radius) * K)) := by
  obtain ⟨K, hK, hTail⟩ := exists_sparseProbe_freeBathLargeMovement_weighted_le
  refine ⟨2 * K, ENNReal.mul_ne_top (by norm_num) hK, ?_⟩
  intro b v T w q branch a d radius hr hs₀ hs₁ D hD _ A C hDom F hF hFfree
  let s := sparseProbeBathBinDuration T a d
  let U (f : HalfIncrementPath) := {f : HalfIncrementPath | radius < 3 * ‖f‖}.indicator
    (fun f ↦ ENNReal.ofReal ((1 + 3 * ‖f‖) ^ 6)) f
  have hU : Measurable U := by
    unfold U
    exact (((continuous_norm.measurable.const_mul 3).const_add 1).pow_const 6).ennreal_ofReal.indicator
      (measurableSet_lt measurable_const (continuous_norm.measurable.const_mul _))
  have hBound (rev : Bool) :
      (∫⁻ p, F p ∂sparseProbeFreeBathLaw b.side s D rev) ≤ A * (ENNReal.ofReal (Real.sqrt s / radius) * K) := by
    let M := volume.withDensity D
    let P := orientedFreeBathPath b.side rev
    have hP : Measurable P := measurable_orientedFreeBathPath b.side rev
    change (∫⁻ p, F p ∂(M.prod (freeHalfIncrementLaw s)).map P) ≤ _
    rw [lintegral_map hF hP]
    change (∫⁻ p, (F ∘ P) p ∂M.prod (freeHalfIncrementLaw s)) ≤ _
    rw [lintegral_prod_symm' _ (hF.comp hP)]
    calc
      _ ≤ ∫⁻ f, A * U f ∂freeHalfIncrementLaw s := by
        apply lintegral_mono
        intro f
        let G (x : Torus b.side) := F (P (x, f))
        have hG : Measurable G := (hF.comp hP).comp (measurable_id.prodMk measurable_const)
        change (∫⁻ x, G x ∂M) ≤ _
        rw [lintegral_withDensity_eq_lintegral_mul _ hD hG]
        exact hFfree rev f
      _ ≤ _ := by
        rw [lintegral_const_mul A hU]
        exact mul_le_mul' le_rfl (hTail hs₀ hs₁ hr)
  calc
    _ ≤ ∫⁻ p, F p ∂C • (sparseProbeFreeBathLaw b.side s D false + sparseProbeFreeBathLaw b.side s D true) :=
      lintegral_mono' hDom le_rfl
    _ ≤ C * ((A * (ENNReal.ofReal (Real.sqrt s / radius) * K)) +
        (A * (ENNReal.ofReal (Real.sqrt s / radius) * K))) := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_add_measure]
      exact mul_le_mul' le_rfl (add_le_add (hBound false) (hBound true))
    _ = _ := by rw [← two_mul]; ac_rfl

end
end BoseEinstein
