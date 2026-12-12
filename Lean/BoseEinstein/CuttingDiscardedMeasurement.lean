import BoseEinstein.CuttingDirichletMeasurement
import BoseEinstein.CuttingDiscardedSlice
import BoseEinstein.CuttingSubspaceMeasurement

/-!
# Kinetic energy in the measured discarded output

The joint measurement uses the retained Dirichlet basis and the
discarded Fourier basis. Its mean discarded kinetic energy is the
integral of the kinetic energies in the discarded slices.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

noncomputable section

set_option maxHeartbeats 700000 in
private theorem integrable_cuttingDiscardedKinetic (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v) :
    Integrable (fun X : Configuration ⟨n, b.side⟩ ↦
      ∑ p : Direction ⟨m, b.side⟩, ‖(cuttingDiscardedSmoothTest b v e hw f X).jet.2 p‖ ^ 2) volume := by
  let A : Box := ⟨n, b.side⟩
  let D : Box := ⟨m, b.side⟩
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration D))
  let c := cuttingSmoothTest b v hw f (cuttingAssignment e)
  let σ : Configuration A × Configuration D ≃ᵐ Configuration b := (splitPi e.symm).symm
  let K (p : Direction D) (Z : Configuration b) :=
    ‖coordinateDerivative b c.toFun (e.symm (Sum.inr p.1), p.2) Z‖ ^ 2
  have hσ := (measurePreserving_splitPi (volume : Measure (Torus b.side)) e.symm).symm
  have hK (p : Direction D) : Integrable (K p ∘ σ) (μ.prod ν) :=
    (hσ.integrable_comp_emb σ.measurableEmbedding).2
      ((c.partial_memLp (e.symm (Sum.inr p.1), p.2)).integrable_norm_pow (by norm_num))
  have hInt : Integrable (fun X ↦ ∑ p : Direction D, ∫ Y, K p (σ (X, Y)) ∂ν) μ :=
    integrable_finsetSum _ (fun p _ ↦ (hK p).integral_prod_left)
  refine hInt.congr (Eventually.of_forall (fun X ↦ ?_))
  apply Finset.sum_congr rfl
  intro p _
  rw [SmoothTest.jet, norm_toLp_complex_sq]
  apply integral_congr_ae
  exact Eventually.of_forall fun Y ↦ by
    exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (coordinateDerivative_cuttingDiscardedSmoothTest b v e hw f X Y p).symm

private theorem completeSpace_cuttingDirichletWaveSpace (b : Box) (v : Interaction) (w : ℝ) :
    CompleteSpace (CuttingDirichletWaveSpace b v w) := inferInstance

set_option maxHeartbeats 900000 in
/-- The kinetic energy of the discarded subsystem from the same joint
measurement is the integral of the discarded-slice kinetic energy. -/
theorem cuttingProductCoefficient_right_kineticEnergy_hasSum (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X) :
    HasSum (fun i : CuttingDirichletIndex ⟨n, b.side⟩ v w × ModeAssignment m ↦
      occupationKineticEnergy b.side (assignmentOccupation i.2) *
        ‖cutProductCoefficient volume volume (cuttingProductWave b v e hw f)
          (cuttingDirichletBasis ⟨n, b.side⟩ v w i.1).val (configurationFourierBasis ⟨m, b.side⟩ i.2)‖ ^ 2)
      (∫ X : Configuration ⟨n, b.side⟩,
        ∑ p : Direction ⟨m, b.side⟩, ‖(cuttingDiscardedSmoothTest b v e hw f X).jet.2 p‖ ^ 2) := by
  let A : Box := ⟨n, b.side⟩
  let D : Box := ⟨m, b.side⟩
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration D))
  let F := cuttingProductWave b v e hw f
  let G : Configuration D × Configuration A → ℂ := F ∘ Prod.swap
  let W := CuttingDirichletWaveSpace A v w
  let C := cuttingDirichletBasis A v w
  let B := configurationFourierBasis D
  let E (i : ModeAssignment m) := occupationKineticEnergy b.side (assignmentOccupation i)
  have : CompleteSpace W := completeSpace_cuttingDirichletWaveSpace A v w
  have hF : Measurable F := measurable_cuttingProductWave b v e hw f
  have hG : Measurable G := hF.comp measurable_swap
  obtain ⟨M, hM⟩ := exists_bound_cuttingProductWave b v e hw f
  have hMG (a : Configuration D × Configuration A) : ‖G a‖ ≤ M := hM a.swap
  have hWave (Y : Configuration D) : ∃ z : W, z.val =ᵐ[μ] (fun X ↦ G (Y, X)) :=
    exists_cuttingProductWave_left_dirichletWave_ae b v e hw f hf Y
  have hS (X : Configuration A) : HasSum (fun i : ModeAssignment m ↦ E i *
      ‖cutSliceCoefficient ν G (B i) X‖ ^ 2) (∑ p : Direction D, ‖(cuttingDiscardedSmoothTest b v e hw f X).jet.2 p‖ ^ 2) := by
    let g := cuttingDiscardedSmoothTest b v e hw f X
    have hGrad : HasFourierGradient D g.jet := g.repr_jet_derivative
    have hCoeff (i : ModeAssignment m) : B.repr g.jet.1 i = cutSliceCoefficient ν G (B i) X := by
      rw [HilbertBasis.repr_apply_apply, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [g.memLp.coeFn_toLp] with Y hY
      change g.jet.1 Y = g.toFun Y at hY
      change ⟪B i Y, g.jet.1 Y⟫_ℂ = conj (B i Y) * F (X, Y)
      rw [hY]
      change ⟪B i Y, (cuttingDiscardedSmoothTest b v e hw f X).toFun Y⟫_ℂ =
        conj (B i Y) * cuttingProductWave b v e hw f (X, Y)
      rw [cuttingProductWave_right_slice]
      simp only [RCLike.inner_apply, mul_comm]
    simpa only [B, E, hCoeff] using hGrad.kineticEnergy_hasSum
  have hRight (i : ModeAssignment m) :
      HasSum (fun j : CuttingDirichletIndex A v w ↦ ‖cutProductCoefficient ν μ G (B i) (C j).val‖ ^ 2)
        (∫ X, ‖cutSliceCoefficient ν G (B i) X‖ ^ 2 ∂μ) :=
    cutProductCoefficient_right_hasSum_submodule ν μ hG hMG (B i) W hWave C
  have hOut := cutProductCoefficient_left_weight_hasSum_of_right_hasSum ν μ B (fun j ↦ (C j).val)
    hG hMG E (fun i ↦ occupationKineticEnergy_nonneg _ (assignmentOccupation i))
    (integrable_cuttingDiscardedKinetic b v e hw f) hS hRight
  have hSwap (i : ModeAssignment m) (j : CuttingDirichletIndex A v w) :
      cutProductCoefficient ν μ G (B i) (C j).val = cutProductCoefficient μ ν F (C j).val (B i) :=
    (cutProductCoefficient_swap μ ν hF hM (C j).val (B i)).symm
  have h := (Equiv.prodComm (CuttingDirichletIndex A v w) (ModeAssignment m)).hasSum_iff.mpr hOut
  change HasSum (fun i : CuttingDirichletIndex A v w × ModeAssignment m ↦
    E i.2 * ‖cutProductCoefficient ν μ G (B i.2) (C i.1).val‖ ^ 2) _ at h
  simpa only [hSwap] using h

end
end BoseEinstein
