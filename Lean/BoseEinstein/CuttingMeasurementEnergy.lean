import BoseEinstein.CuttingBranchPairSplit
import BoseEinstein.CuttingSliceKinetic
import BoseEinstein.CuttingDiscardedMeasurement

/-!
# Total measured energy after cutting

The discarded kinetic energy and the retained form energy are
measured in the same joint basis. Their sum is bounded by the kinetic
energy of the branch plus the intra-factor pair energy.
-/

namespace BoseEinstein

open MeasureTheory Filter

noncomputable section

set_option maxHeartbeats 900000 in
private theorem cuttingSliceEnergy_add_le (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v) :
    (∫ Y : Configuration ⟨m, b.side⟩, quadraticEnergy ⟨n, b.side⟩ v
      (cuttingRetainedSmoothTest b v e hw f (liftConfiguration ⟨m, b.side⟩ Y)).jet) +
    (∫ X : Configuration ⟨n, b.side⟩,
      ∑ p : Direction ⟨m, b.side⟩, ‖(cuttingDiscardedSmoothTest b v e hw f X).jet.2 p‖ ^ 2) ≤
    (∑ p : Direction b, ‖(cuttingSmoothTest b v hw f (cuttingAssignment e)).jet.2 p‖ ^ 2) +
      ∫ Z, cuttingBranchPairEnergy b v (cuttingAssignment e) Z *
        ‖(cuttingSmoothTest b v hw f (cuttingAssignment e)).toFun Z‖ ^ 2 := by
  let A : Box := ⟨n, b.side⟩
  let D : Box := ⟨m, b.side⟩
  let μ := (volume : Measure (Configuration A))
  let ν := (volume : Measure (Configuration D))
  let G := cuttingProductWave b v e hw f
  let g (Y : Configuration D) := cuttingRetainedSmoothTest b v e hw f (liftConfiguration D Y)
  let c := cuttingSmoothTest b v hw f (cuttingAssignment e)
  let σ : Configuration A × Configuration D ≃ᵐ Configuration b := (splitPi e.symm).symm
  let P (XY : Configuration A × Configuration D) := v.pairEnergy A XY.1 * ‖G XY‖ ^ 2
  let Q (XY : Configuration A × Configuration D) := v.pairEnergy D XY.2 * ‖G XY‖ ^ 2
  let R (Z : Configuration b) := cuttingBranchPairEnergy b v (cuttingAssignment e) Z * ‖c.toFun Z‖ ^ 2
  let KE (Y : Configuration D) := ∑ p : Direction A, ‖(g Y).jet.2 p‖ ^ 2
  obtain ⟨M, hM⟩ := exists_bound_cuttingProductWave b v e hw f
  have hG : Measurable G := measurable_cuttingProductWave b v e hw f
  have hLp : MemLp G 2 (μ.prod ν) := MemLp.of_bound hG.aestronglyMeasurable M (Eventually.of_forall hM)
  have hρ : Integrable (fun XY ↦ ‖G XY‖ ^ 2) (μ.prod ν) := hLp.integrable_norm_pow (by norm_num)
  have hI {d : Configuration A × Configuration D → ℝ} (hd : Measurable d) (hd₀ : ∀ a, 0 ≤ d a)
      {C : ℝ} (hC : ∀ a, d a ≤ C) : Integrable (fun a ↦ d a * ‖G a‖ ^ 2) (μ.prod ν) := by
    refine (hρ.const_mul C).mono' (hd.aestronglyMeasurable.mul hρ.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hd₀ a) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hC a) (sq_nonneg _)
  obtain ⟨CA, _, hCA⟩ := v.pairEnergy_bounded A
  obtain ⟨CD, _, hCD⟩ := v.pairEnergy_bounded D
  have hP : Integrable P (μ.prod ν) := hI ((v.measurable_pairEnergy A).comp measurable_fst)
    (fun a ↦ v.pairEnergy_nonneg A a.1) (fun a ↦ hCA a.1)
  have hQ : Integrable Q (μ.prod ν) := hI ((v.measurable_pairEnergy D).comp measurable_snd)
    (fun a ↦ v.pairEnergy_nonneg D a.2) (fun a ↦ hCD a.2)
  have hEq (Y : Configuration D) : quadraticEnergy A v (g Y).jet = KE Y + ∫ X, P (X, Y) ∂μ := by
    unfold quadraticEnergy
    congr 1
    apply integral_congr_ae
    filter_upwards [(g Y).memLp.coeFn_toLp] with X hX
    change (g Y).jet.1 X = (g Y).toFun X at hX
    change _ = v.pairEnergy A X * ‖cuttingProductWave b v e hw f (X, Y)‖ ^ 2
    rw [hX, cuttingProductWave_left_slice b v e hw f X Y]
  have hKI : Integrable KE ν := by
    have hE : Integrable (fun Y ↦ quadraticEnergy A v (g Y).jet) ν := integrable_cuttingRetainedEnergy b v e hw f
    refine (hE.sub hP.integral_prod_right).congr (Eventually.of_forall fun Y ↦ ?_)
    change quadraticEnergy A v (g Y).jet - (∫ X, P (X, Y) ∂μ) = KE Y
    rw [hEq, add_sub_cancel_right]
  have hBound : (∫ Y, ∫ X, P (X, Y) ∂μ ∂ν) ≤ ∫ Z, R Z := by
    have hPoint (XY : Configuration A × Configuration D) : P XY + Q XY = R (σ XY) := by
      rcases XY with ⟨X, Y⟩
      change _ = cuttingBranchPairEnergy b v (cuttingAssignment e) ((splitPi e.symm).symm (X, Y)) * ‖G (X,Y)‖ ^ 2
      rw [cuttingBranchPairEnergy_split b v e X Y, add_mul]
    calc
      _ = ∫ XY, P XY ∂μ.prod ν := (integral_prod_symm P hP).symm
      _ ≤ ∫ XY, P XY + Q XY ∂μ.prod ν := integral_mono hP (hP.add hQ)
        (fun a ↦ le_add_of_nonneg_right (mul_nonneg (v.pairEnergy_nonneg D a.2) (sq_nonneg _)))
      _ = ∫ XY, R (σ XY) ∂μ.prod ν := integral_congr_ae (Eventually.of_forall hPoint)
      _ = ∫ Z, R Z := (measurePreserving_splitPi (volume : Measure (Torus b.side)) e.symm).symm.integral_comp' R
  have hK := integral_cuttingSliceKinetic_add_eq b v e hw f
  change (∫ Y, quadraticEnergy A v (g Y).jet ∂ν) +
    (∫ X : Configuration A, ∑ p : Direction D, ‖(cuttingDiscardedSmoothTest b v e hw f X).jet.2 p‖ ^ 2 ∂μ) ≤
    (∑ p : Direction b, ‖c.jet.2 p‖ ^ 2) + ∫ Z, R Z
  simp_rw [hEq]
  rw [integral_add hKI hP.integral_prod_right]
  change (∫ Y, KE Y ∂ν) + (∫ Y, ∫ X, P (X, Y) ∂μ ∂ν) + _ ≤ _
  linarith [hBound, hK]

set_option maxHeartbeats 900000 in
/-- The measured retained energy and discarded kinetic energy have a
finite joint expectation bounded by the form energy of the cut branch
after removal of the inter-factor interactions. -/
theorem cuttingProductCoefficient_energy_hasSum_le (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X) :
    ∃ E : ℝ, HasSum (fun i : CuttingDirichletIndex ⟨n, b.side⟩ v w × ModeAssignment m ↦
      (cuttingDirichletEnergy ⟨n, b.side⟩ v w i.1 + occupationKineticEnergy b.side (assignmentOccupation i.2)) *
        ‖cutProductCoefficient volume volume (cuttingProductWave b v e hw f)
          (cuttingDirichletBasis ⟨n, b.side⟩ v w i.1).val
          (configurationFourierBasis ⟨m, b.side⟩ i.2)‖ ^ 2) E ∧
      E ≤ (∑ p : Direction b, ‖(cuttingSmoothTest b v hw f (cuttingAssignment e)).jet.2 p‖ ^ 2) +
        ∫ Z, cuttingBranchPairEnergy b v (cuttingAssignment e) Z *
          ‖(cuttingSmoothTest b v hw f (cuttingAssignment e)).toFun Z‖ ^ 2 := by
  have hL := cuttingProductCoefficient_left_dirichletEnergy_hasSum b v e hw f hf
    (configurationFourierBasis ⟨m, b.side⟩)
  have hR := cuttingProductCoefficient_right_kineticEnergy_hasSum b v e hw f hf
  exact ⟨_, by simpa only [add_mul, Pi.add_apply] using hL.add hR, cuttingSliceEnergy_add_le b v e hw f⟩

end
end BoseEinstein
