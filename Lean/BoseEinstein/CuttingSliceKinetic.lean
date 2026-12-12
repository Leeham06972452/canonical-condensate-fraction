import BoseEinstein.CuttingDiscardedSlice

/-!
# Splitting the kinetic energy in a labelled branch

The two sliced kinetic energies add to the kinetic energy of the cut
wave. The measure-preserving label split assigns each derivative
direction to exactly one subsystem.
-/

namespace BoseEinstein

open MeasureTheory Filter

noncomputable section

set_option maxHeartbeats 850000 in
theorem integral_cuttingSliceKinetic_add_eq (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v) :
    (∫ Y : Configuration ⟨m, b.side⟩, ∑ p : Direction ⟨n, b.side⟩,
      ‖(cuttingRetainedSmoothTest b v e hw f (liftConfiguration ⟨m, b.side⟩ Y)).jet.2 p‖ ^ 2) +
    (∫ X : Configuration ⟨n, b.side⟩, ∑ p : Direction ⟨m, b.side⟩,
      ‖(cuttingDiscardedSmoothTest b v e hw f X).jet.2 p‖ ^ 2) =
    ∑ p : Direction b, ‖(cuttingSmoothTest b v hw f (cuttingAssignment e)).jet.2 p‖ ^ 2 := by
  let A : Box := ⟨n, b.side⟩
  let D : Box := ⟨m, b.side⟩
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration D))
  let σ : Configuration A × Configuration D ≃ᵐ Configuration b := (splitPi e.symm).symm
  let c := cuttingSmoothTest b v hw f (cuttingAssignment e)
  let P (p : Direction b) (Z : Configuration b) := ‖coordinateDerivative b c.toFun p Z‖ ^ 2
  let F (p : Direction b) := ‖c.jet.2 p‖ ^ 2
  let jL (p : Direction A) : Direction b := (e.symm (.inl p.1), p.2)
  let jR (p : Direction D) : Direction b := (e.symm (.inr p.1), p.2)
  have hσ := (measurePreserving_splitPi (volume : Measure (Torus b.side)) e.symm).symm
  have hInt (p : Direction b) : Integrable (P p ∘ σ) (μ.prod ν) :=
    (hσ.integrable_comp_emb σ.measurableEmbedding).2 ((c.partial_memLp p).integrable_norm_pow (by norm_num))
  have hEq (p : Direction b) : (∫ XY, P p (σ XY) ∂μ.prod ν) = F p := by
    exact (hσ.integral_comp' (P p)).trans (norm_toLp_complex_sq (c.partial_memLp p)).symm
  have hRet (p : Direction A) (Y : Configuration D) :
      ‖(cuttingRetainedSmoothTest b v e hw f (liftConfiguration D Y)).jet.2 p‖ ^ 2 =
      ∫ X, P (jL p) (σ (X, Y)) ∂μ := by
    rw [SmoothTest.jet, norm_toLp_complex_sq]
    apply integral_congr_ae
    exact Eventually.of_forall fun X ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (coordinateDerivative_cuttingRetainedSmoothTest b v e hw f X Y p)
  have hDisc (p : Direction D) (X : Configuration A) :
      ‖(cuttingDiscardedSmoothTest b v e hw f X).jet.2 p‖ ^ 2 =
      ∫ Y, P (jR p) (σ (X, Y)) ∂ν := by
    rw [SmoothTest.jet, norm_toLp_complex_sq]
    apply integral_congr_ae
    exact Eventually.of_forall fun Y ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (coordinateDerivative_cuttingDiscardedSmoothTest b v e hw f X Y p)
  have hL : (∫ Y : Configuration D, ∑ p : Direction A,
      ‖(cuttingRetainedSmoothTest b v e hw f (liftConfiguration D Y)).jet.2 p‖ ^ 2 ∂ν) =
      ∑ p, F (jL p) := by
    simp_rw [hRet]
    change (∫ Y, ∑ p : Direction A, ∫ X, (P (jL p) ∘ σ) (X, Y) ∂μ ∂ν) = _
    rw [integral_finsetSum _ (fun p _ ↦ (hInt (jL p)).integral_prod_right)]
    exact Finset.sum_congr rfl (fun p _ ↦ (integral_prod_symm _ (hInt (jL p))).symm.trans (hEq (jL p)))
  have hR : (∫ X : Configuration A, ∑ p : Direction D,
      ‖(cuttingDiscardedSmoothTest b v e hw f X).jet.2 p‖ ^ 2 ∂μ) =
      ∑ p, F (jR p) := by
    simp_rw [hDisc]
    change (∫ X, ∑ p : Direction D, ∫ Y, (P (jR p) ∘ σ) (X, Y) ∂ν ∂μ) = _
    rw [integral_finsetSum _ (fun p _ ↦ (hInt (jR p)).integral_prod_left)]
    exact Finset.sum_congr rfl (fun p _ ↦ (integral_prod _ (hInt (jR p))).symm.trans (hEq (jR p)))
  change (∫ Y : Configuration D, _ ∂ν) + (∫ X : Configuration A, _ ∂μ) = ∑ p, F p
  rw [hL, hR]
  change (∑ p : Fin n × Fin 3, F (e.symm (.inl p.1), p.2)) +
    (∑ p : Fin m × Fin 3, F (e.symm (.inr p.1), p.2)) = ∑ p : Fin b.particles × Fin 3, F p
  simp only [Fintype.sum_prod_type]
  rw [← Fintype.sum_sum_type (fun i : Fin n ⊕ Fin m ↦ ∑ j : Fin 3, F (e.symm i, j))]
  exact Equiv.sum_comp e.symm (fun i : Fin b.particles ↦ ∑ j : Fin 3, F (i, j))

end
end BoseEinstein
