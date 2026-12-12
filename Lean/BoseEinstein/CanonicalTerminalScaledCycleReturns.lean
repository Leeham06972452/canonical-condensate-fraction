import BoseEinstein.CanonicalTerminalShortCycleMean
import BoseEinstein.DeletionTransportTerminalWinding

/-! # Fixed-length physical cycle returns in the density scale -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

theorem euclideanCycleReturnWeight_div_densityVolume {ρ : ℝ} (hρ : 0 < ρ)
    (b : Box) (T : Temperature) (n : ℕ) :
    euclideanCycleReturnWeight b T (n + 1) / (ρ * b.volume) =
      idealCycleCoefficient (scaledInverseTemperature ρ T) n := by
  rw [euclideanCycleReturnWeight_eq_scaledIdeal hρ, scaledBox_volume hρ, mul_comm b.volume ρ]
  exact mul_div_cancel_left₀ _ (mul_pos hρ b.volume_pos).ne'

/-- The torus return per unit rescaled volume lies between the Euclidean
term and its relative winding correction. -/
theorem scaledCycleReturn_bounds {ρ : ℝ} (hρ : 0 < ρ)
    (b : Box) (T : Temperature) (n : ℕ) :
    let t := ((n + 1 : ℕ) : ℝ) * T.val⁻¹
    let g := idealCycleCoefficient (scaledInverseTemperature ρ T) n
    let K := (freeTorusHeatKernel b.side t 0 0).toReal / ρ
    g ≤ K ∧ K ≤ g * (1 + deletionTerminalWindingRemainder b.side t) ^ 3 := by
  intro t g K
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) (inv_pos.mpr T.property)
  have h0 : ∀ j, ((0 : Fin 3 → ℝ) j : AddCircle b.side.val) = (0 : Torus b.side) j - (0 : Torus b.side) j := by
    intro j
    simp
  have hR : deletionArmDirectGaussian t 0 = ENNReal.ofReal (ρ * g) := by
    rw [deletionArmDirectGaussian_eq ht]
    simp only [Pi.zero_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero, neg_zero,
      zero_div, Real.exp_zero, mul_one]
    apply congrArg ENNReal.ofReal
    have h := euclideanCycleReturnWeight_div_densityVolume hρ b T n
    change euclideanCycleReturnWeight b T (n + 1) / (ρ * b.volume) = g at h
    rw [euclideanCycleReturnWeight, div_eq_iff (mul_pos hρ b.volume_pos).ne'] at h
    have hTime : (((2 * (n + 1) : ℕ) : ℝ) * (T.val⁻¹ / 2)) = t := by
      dsimp [t]
      push_cast
      ring
    rw [hTime] at h
    apply mul_left_cancel₀ b.volume_pos.ne'
    exact h.trans (by ring)
  have hg : 0 ≤ g := (idealCycleCoefficient_pos (scaledInverseTemperature_pos hρ T) _).le
  have hLo := deletionArmDirectGaussian_le_freeTorusHeatKernel_of_lift b.side t 0 0 0 h0
  have hHi := freeTorusHeatKernel_le_deletionArmDirectGaussian_mul_winding b.side ht 0 0 0 h0
    (fun _ ↦ by simpa only [Pi.zero_apply, abs_zero] using div_nonneg b.side.property.le (by norm_num))
  rw [hR] at hLo hHi
  have hW : 0 ≤ (1 + deletionTerminalWindingRemainder b.side t) ^ 3 :=
    pow_nonneg (add_nonneg zero_le_one (deletionTerminalWindingRemainder_nonneg b.side ht)) _
  refine ⟨(le_div_iff₀ hρ).mpr ?_, (div_le_iff₀ hρ).mpr ?_⟩
  · have h := ENNReal.toReal_mono (freeTorusHeatKernel_ne_top b.side ht _ _) hLo
    rw [ENNReal.toReal_ofReal (mul_nonneg hρ.le hg)] at h
    simpa only [mul_comm ρ] using h
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hHi
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hρ.le hg), ENNReal.toReal_ofReal hW] at h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h

private theorem tendsto_variableWindingFactor {ι : Type*} {f : Filter ι}
    (L : ι → SideLength) (t : ι → ℝ)
    (h : Tendsto (fun i ↦ (L i).val ^ 2 / (8 * t i)) f atTop) :
    Tendsto (fun i ↦ (1 + deletionTerminalWindingRemainder (L i) (t i)) ^ 3) f (𝓝 1) := by
  let q (i : ι) := Real.exp (-((L i).val ^ 2 / (8 * t i)))
  have hq : Tendsto q f (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  have hRatio := (hq.const_mul 2).div (tendsto_const_nhds.sub hq) (by norm_num : 1 - (0 : ℝ) ≠ 0)
  change Tendsto (fun i ↦ 2 * q i / (1 - q i)) f _ at hRatio
  have ht : Tendsto (fun i ↦ deletionTerminalWindingRemainder (L i) (t i)) f (𝓝 0) := by
    change Tendsto (fun i ↦ 2 * q i / (1 - q i)) f _
    simpa only [mul_zero, zero_div] using hRatio
  simpa only [add_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).add ht).pow 3

/-- At fixed cycle length, the rescaled physical return tends to the
ideal coefficient. The winding scale permits physical temperatures
and densities to vary jointly. -/
theorem tendsto_scaledCycleReturn {ι : Type*} {f : Filter ι}
    (b : ι → Box) (T : ι → Temperature) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    {β : ℝ} (hβ : 0 < β)
    (hTemp : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) f (𝓝 β))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) f atTop) (n : ℕ) :
    Tendsto (fun i ↦ (freeTorusHeatKernel (b i).side ((n + 1 : ℕ) * (T i).val⁻¹) 0 0).toReal / ρ i)
      f (𝓝 (idealCycleCoefficient β n)) := by
  have hIdeal : Tendsto (fun i ↦ idealCycleCoefficient (scaledInverseTemperature (ρ i) (T i)) n)
      f (𝓝 (idealCycleCoefficient β n)) := by
    unfold idealCycleCoefficient
    apply Filter.Tendsto.rpow_const (hTemp.const_mul ((n : ℝ) + 1))
    exact Or.inl (by positivity)
  let t (i : ι) := ((n + 1 : ℕ) : ℝ) * (T i).val⁻¹
  have hTime : Tendsto (fun i ↦ (b i).side.val ^ 2 / (8 * t i)) f atTop := by
    refine (hSideHeat.atTop_div_const (show 0 < 8 * ((n + 1 : ℕ) : ℝ) from by positivity)).congr ?_
    intro i
    dsimp only [t]
    field_simp [(T i).property.ne']
  have hW := tendsto_variableWindingFactor (fun i ↦ (b i).side) t hTime
  have hUpper := hIdeal.mul hW
  rw [mul_one] at hUpper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hIdeal hUpper
    (fun i ↦ (scaledCycleReturn_bounds (hρ i) (b i) (T i) n).1)
    (fun i ↦ (scaledCycleReturn_bounds (hρ i) (b i) (T i) n).2)

/-- The continuum short-cycle intensity is the limit of the truncated
ideal series at positive rescaled inverse temperature. -/
theorem tendsto_sum_idealCycleCoefficient {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun P : ℕ ↦ ∑ n ∈ Finset.range P, idealCycleCoefficient β n) atTop
      (𝓝 (zetaThreeHalves * β ^ (-(3 / 2 : ℝ)))) := by
  let c (n : ℕ) := ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  have hs : Summable c := by
    simpa only [c, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.2 (by norm_num : -(3 / 2 : ℝ) < -1))
  have h := hs.hasSum.tendsto_sum_nat.mul_const (β ^ (-(3 / 2 : ℝ)))
  refine h.congr ?_
  intro P
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun n _ ↦ (Real.mul_rpow (by positivity) hβ.le).symm)

end
end BoseEinstein
