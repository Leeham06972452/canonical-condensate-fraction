import BoseEinstein.RescaledIdealHeatTrace
import BoseEinstein.IdealAnnulusPartition

/-!
# Finite-torus massive ideal-gas heat series
-/

namespace BoseEinstein

noncomputable section

/-- Time of the `n+1` particle permutation cycle at inverse temperature `β`. -/
def rescaledCycleTime (β : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) * β

/-- Positive-mass weight at a cycle time. -/
def massiveCycleWeight (β m : ℝ) (n : ℕ) : ℝ := Real.exp (-rescaledCycleTime β n * m)

/-- Expected particle density in the full massive ideal reference. -/
def massiveIdealBoxDensity (L : SideLength) (β m : ℝ) : ℝ :=
  (∑' k, boseOccupation (idealModeGap L β m k)) / L.val ^ 3

theorem rescaledCycleTime_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    0 < rescaledCycleTime β n := mul_pos (by positivity) hβ

theorem massiveCycleWeight_eq_pow (β m : ℝ) (n : ℕ) :
    massiveCycleWeight β m n = Real.exp (-(β * m)) ^ (n + 1) := by
  unfold massiveCycleWeight
  rw [← Real.exp_nat_mul]
  apply congrArg Real.exp
  simp only [rescaledCycleTime, Nat.cast_add, Nat.cast_one]
  ring

private theorem hasSum_massiveModePower (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ) (n : ℕ) :
    HasSum (fun k ↦ massiveIdealModeWeight L β m k ^ (n + 1))
      (massiveCycleWeight β m n * (rescaledHeatTraceDensity L (rescaledCycleTime β n) * L.val ^ 3)) := by
  let t := rescaledCycleTime β n
  have ht : 0 < t := rescaledCycleTime_pos hβ n
  let T : Temperature := ⟨(rescaledKineticCoefficient * t)⁻¹, inv_pos.2 (mul_pos rescaledKineticCoefficient_pos ht)⟩
  have hV : L.val ^ 3 ≠ 0 := pow_ne_zero 3 L.property.ne'
  have hTrace : rescaledHeatTraceDensity L t * L.val ^ 3 = oneParticleHeatTrace L T :=
    (congrArg (fun x : ℝ ↦ x * L.val ^ 3) (rescaledHeatTraceDensity_eq_heatTrace L ht)).trans
      (div_mul_cancel₀ _ hV)
  rw [← show t = rescaledCycleTime β n from rfl, hTrace]
  refine ((summable_oneParticleBoltzmannWeight L T).hasSum.mul_left (massiveCycleWeight β m n)).congr_fun (fun k ↦ ?_)
  rw [massiveIdealModeWeight, oneParticleBoltzmannWeight, ← Real.exp_nat_mul, massiveCycleWeight, ← Real.exp_add]
  congr 1
  dsimp only [T, t, idealModeGap, rescaledCycleTime]
  simp only [div_eq_mul_inv, inv_inv, Nat.cast_add, Nat.cast_one]
  ring

private theorem summable_massiveCycleWeight {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    Summable (massiveCycleWeight β m) := by
  let q := Real.exp (-(β * m))
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hβ hm))
  exact (((hasSum_geometric_of_lt_one hq.le hq₁).mul_left q).congr_fun
    (fun n ↦ by rw [massiveCycleWeight_eq_pow, pow_succ'])).summable

theorem summable_weighted_rescaledHeatSeries (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hw₁ : ∀ n, w n ≤ 1) :
    Summable (fun n ↦ w n * massiveCycleWeight β m n * rescaledHeatTraceDensity L (rescaledCycleTime β n)) := by
  let C := β ^ (-(3 / 2 : ℝ)) + 52 / L.val ^ 3
  refine ((summable_massiveCycleWeight hβ hm).mul_right C).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · exact mul_nonneg (mul_nonneg (hw n) (Real.exp_nonneg _))
      ((Real.rpow_nonneg (rescaledCycleTime_pos hβ n).le _).trans
        (idealHeatDensity_le_rescaledHeatTraceDensity L (rescaledCycleTime_pos hβ n)))
  · have ht := rescaledCycleTime_pos hβ n
    have hbase : β ≤ rescaledCycleTime β n := by
      simpa only [rescaledCycleTime, one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]) hβ.le
    have hA : rescaledHeatTraceDensity L (rescaledCycleTime β n) ≤ C := by
      have hTrace := rescaledHeatTraceDensity_sub_le_inv_volume L ht
      have hPow := Real.rpow_le_rpow_of_nonpos hβ hbase (by norm_num : (-(3 / 2) : ℝ) ≤ 0)
      dsimp only [C]
      linarith only [hTrace, hPow]
    have hC : 0 ≤ C := add_nonneg (Real.rpow_nonneg hβ.le _) (div_nonneg (by norm_num) (pow_nonneg L.property.le _))
    exact (mul_le_mul_of_nonneg_left hA (mul_nonneg (hw n) (Real.exp_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.exp_nonneg _) (hw₁ n)) hC)

set_option maxHeartbeats 1100000 in
private theorem massiveModeSeries_eq_weightedHeatSeries (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hw₁ : ∀ n, w n ≤ 1) :
    (∑' k, ∑' n, w n * massiveIdealModeWeight L β m k ^ (n + 1)) / L.val ^ 3 =
      ∑' n, w n * massiveCycleWeight β m n * rescaledHeatTraceDensity L (rescaledCycleTime β n) := by
  let V := L.val ^ 3
  let F (x : ℕ × Mode) := w x.1 * massiveIdealModeWeight L β m x.2 ^ (x.1 + 1)
  let G (n : ℕ) := w n * massiveCycleWeight β m n * rescaledHeatTraceDensity L (rescaledCycleTime β n)
  have hRow (n) : HasSum (fun k ↦ F (n, k)) (G n * V) := by
    convert (hasSum_massiveModePower L hβ m n).mul_left (w n) using 1
    dsimp only [G, V]
    ring
  have hG : Summable G := summable_weighted_rescaledHeatSeries L hβ hm w hw hw₁
  have hF₀ : 0 ≤ F := fun x ↦ mul_nonneg (hw x.1) (pow_nonneg (Real.exp_nonneg _) _)
  have hF : Summable F := (summable_prod_of_nonneg hF₀).2
    ⟨fun n ↦ (hRow n).summable, (hG.mul_right V).congr (fun n ↦ (hRow n).tsum_eq.symm)⟩
  have hFlip : Summable (fun x : Mode × ℕ ↦ F (x.2, x.1)) := (Equiv.prodComm Mode ℕ).summable_iff.2 hF
  have hFlipRow (k : Mode) : Summable (fun n ↦ F (n, k)) :=
    ((summable_prod_of_nonneg (fun x : Mode × ℕ ↦ mul_nonneg (hw x.2)
      (pow_nonneg (Real.exp_nonneg _) _))).1 hFlip).1 k
  have hSum := (hFlip.tsum_prod' hFlipRow).symm.trans
    (((Equiv.prodComm Mode ℕ).tsum_eq F).trans (hF.tsum_prod' (fun n ↦ (hRow n).summable)))
  change (∑' k, ∑' n, F (n, k)) / V = ∑' n, G n
  rw [hSum]
  simp only [(hRow _).tsum_eq, hG.tsum_mul_right]
  exact mul_div_cancel_right₀ _ (show V ≠ 0 from pow_ne_zero 3 L.property.ne')

/-- Heat-series expansion of the finite-box ideal logarithmic pressure. -/
theorem massiveIdealLogPartition_div_volume_eq_heatSeries (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    massiveIdealLogPartition L β m / L.val ^ 3 =
      ∑' n : ℕ, (((n : ℝ) + 1)⁻¹ * massiveCycleWeight β m n) *
        rescaledHeatTraceDensity L (rescaledCycleTime β n) := by
  have hLog (k : Mode) :
      (∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * massiveIdealModeWeight L β m k ^ (n + 1)) =
        -Real.log (1 - massiveIdealModeWeight L β m k) := by
    have hPos : 0 < idealModeGap L β m k := mul_pos hβ
      (add_pos_of_nonneg_of_pos (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)
    have hR : |massiveIdealModeWeight L β m k| < 1 := by
      rw [massiveIdealModeWeight, abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hPos)
    refine ((Real.hasSum_pow_div_log_of_abs_lt_one hR).congr_fun (fun n ↦ ?_)).tsum_eq
    simp only [div_eq_mul_inv, mul_comm]
  have h := massiveModeSeries_eq_weightedHeatSeries L hβ hm (fun n ↦ ((n : ℝ) + 1)⁻¹)
    (fun n ↦ inv_nonneg.2 (by positivity))
    (fun n ↦ inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  simp_rw [hLog] at h
  simpa only [tsum_neg, massiveIdealLogPartition] using h

/-- Heat-series expansion of the finite-box expected ideal density. -/
theorem massiveIdealBoxDensity_eq_heatSeries (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    massiveIdealBoxDensity L β m =
      ∑' n, massiveCycleWeight β m n * rescaledHeatTraceDensity L (rescaledCycleTime β n) := by
  have hMean (k : Mode) : (∑' n : ℕ, massiveIdealModeWeight L β m k ^ (n + 1)) =
      boseOccupation (idealModeGap L β m k) := by
    let a := idealModeGap L β m k
    let q := massiveIdealModeWeight L β m k
    have ha : 0 < a := mul_pos hβ
      (add_pos_of_nonneg_of_pos (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)
    have hq₀ : 0 ≤ q := Real.exp_nonneg _
    have hq₁ : q < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ha)
    have h : HasSum (fun n : ℕ ↦ q ^ (n + 1)) (q / (1 - q)) := by
      simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq₀ hq₁).mul_left q
    rw [h.tsum_eq]
    simpa only [idealGeometricSuccess, sub_sub_cancel, q, a, massiveIdealModeWeight] using
      idealGeometricSuccess_mean ha.le
  have h := massiveModeSeries_eq_weightedHeatSeries L hβ hm (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  simp_rw [one_mul, hMean] at h
  exact h

end
end BoseEinstein
