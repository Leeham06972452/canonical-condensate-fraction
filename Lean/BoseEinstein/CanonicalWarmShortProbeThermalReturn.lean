import BoseEinstein.LongProbeShortThermalLimit

/-! A uniform upper thermal bound for the fugacity-weighted short-cycle return sum. -/

namespace BoseEinstein

open Filter
open scoped Topology
open private summable_longProbeUnitCycleWeight from BoseEinstein.LongProbeShortThermalLimit

noncomputable section

/-- The free returns in the canonical short-cycle deletion bound. -/
def canonicalWarmShortProbeReturn (b : Box) (T : Temperature) (rate : ℝ) (Q : ℕ) : ℝ :=
  ∑ j ∈ Finset.range Q, Real.exp (rate * (j + 1 : ℕ)) *
    (freeTorusHeatKernel b.side ((j + 1 : ℕ) * T.val⁻¹) 0 0).toReal

theorem canonicalWarmShortProbeReturn_eq_sum (b : Box) (T : Temperature) (rate : ℝ) (Q : ℕ) :
    canonicalWarmShortProbeReturn b T rate Q = ∑ j : Fin Q,
      Real.exp (rate * (j.val + 1 : ℕ)) *
        (freeTorusHeatKernel b.side ((j.val + 1 : ℕ) * T.val⁻¹) 0 0).toReal :=
  (Fin.sum_univ_eq_sum_range (fun j ↦ Real.exp (rate * (j + 1 : ℕ)) *
    (freeTorusHeatKernel b.side ((j + 1 : ℕ) * T.val⁻¹) 0 0).toReal) Q).symm

private theorem eventual_idealReturn_upper {ι : Type*} {f : Filter ι}
    (cutoff : ι → ℕ) (rate β : ι → ℝ) {d β₀ ε : ℝ} (hd : 0 ≤ d)
    (hβ₀ : 0 < β₀) (hε : 0 < ε) (hβ : Tendsto β f (𝓝 β₀))
    (hRate : Tendsto rate f (𝓝 0))
    (hCap : ∀ᶠ i in f, 0 ≤ rate i ∧ rate i * (cutoff i : ℝ) ≤ d) :
    ∀ᶠ i in f, (∑ k ∈ Finset.range (cutoff i),
      Real.exp (rate i * ((k : ℝ) + 1)) * idealCycleCoefficient (β i) k) <
      zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) + ε := by
  let a (i : ι) (k : ℕ) :=
    Real.exp (min d (rate i * ((k : ℝ) + 1))) * longProbeUnitCycleWeight k
  have hWeight (k : ℕ) : 0 ≤ longProbeUnitCycleWeight k := Real.rpow_nonneg (by positivity) _
  have hBound (i : ι) (k : ℕ) : ‖a i k‖ ≤ Real.exp d * longProbeUnitCycleWeight k := by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hWeight k))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (min_le_left _ _)) (hWeight k)
  have hA (k : ℕ) : Tendsto (fun i ↦ a i k) f (𝓝 (longProbeUnitCycleWeight k)) := by
    have hArg := (tendsto_const_nhds (x := d)).min (hRate.mul_const ((k : ℝ) + 1))
    rw [zero_mul, min_eq_right hd] at hArg
    have h := (Real.continuous_exp.continuousAt.tendsto.comp hArg).mul_const (longProbeUnitCycleWeight k)
    simpa only [Function.comp_apply, Real.exp_zero, one_mul] using h
  have hSum : Tendsto (fun i ↦ ∑' k, a i k) f (𝓝 zetaThreeHalves) :=
    tendsto_tsum_of_dominated_convergence
      (summable_longProbeUnitCycleWeight.mul_left (Real.exp d)) hA
      (Eventually.of_forall hBound)
  have hFull := hSum.mul (hβ.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hβ₀.ne'))
  filter_upwards [hFull.eventually_lt_const (lt_add_of_pos_right _ hε), hCap,
    (tendsto_order.1 hβ).1 0 hβ₀] with i hFulli hC hβi
  refine lt_of_le_of_lt ?_ hFulli
  have hFactor (k : ℕ) : idealCycleCoefficient (β i) k =
      longProbeUnitCycleWeight k * (β i) ^ (-(3 / 2 : ℝ)) :=
    Real.mul_rpow (by positivity) hβi.le
  simp only [hFactor, ← mul_assoc, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hβi.le _)
  apply le_trans (Finset.sum_le_sum (g := a i) ?_)
    ((Summable.of_norm_bounded
      (summable_longProbeUnitCycleWeight.mul_left (Real.exp d)) (hBound i)).sum_le_tsum
      _ (fun k _ ↦ mul_nonneg (Real.exp_nonneg _) (hWeight k)))
  intro k hk
  have hK : (k : ℝ) + 1 ≤ (cutoff i : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  have hArg := (mul_le_mul_of_nonneg_left hK hC.1).trans hC.2
  dsimp only [a]
  rw [min_eq_right hArg]

/-- The thermal error is bounded uniformly over cutoffs below the stated
maximum. The thermodynamic limit is taken separately at each dilute index. -/
theorem eventually_uniform_canonicalWarmShortProbeReturn_le
    {ι σ : Type*} {f : Filter ι} (g : ι → Filter σ)
    (B : ι → σ → Box) (T : ι → Temperature) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (cutoff : ι → ℕ) (rate : ι → ℝ) {d β₀ ε : ℝ}
    (hd : 0 ≤ d) (hβ₀ : 0 < β₀) (hε : 0 < ε)
    (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) f (𝓝 β₀))
    (hRate : Tendsto rate f (𝓝 0))
    (hCap : ∀ᶠ i in f, 0 ≤ rate i ∧ rate i * (cutoff i : ℝ) ≤ d)
    (hSide : ∀ i, Tendsto (fun b ↦ (B i b).side.val ^ 2 * (T i).val) (g i) atTop) :
    ∀ᶠ i in f, ∀ᶠ b in g i, ∀ Q ≤ cutoff i,
      canonicalWarmShortProbeReturn (B i b) (T i) (rate i) Q / ρ i ≤
        zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) + ε := by
  have hIdeal := eventual_idealReturn_upper cutoff rate
    (fun i ↦ scaledInverseTemperature (ρ i) (T i)) hd hβ₀ hε hβ hRate hCap
  filter_upwards [hIdeal] with i hi
  have hCycle (k : ℕ) := tendsto_scaledCycleReturn (B i) (fun _ ↦ T i) (fun _ ↦ ρ i)
    (fun _ ↦ hρ i) (scaledInverseTemperature_pos (hρ i) (T i)) tendsto_const_nhds (hSide i) k
  have hSum := tendsto_finsetSum (Finset.range (cutoff i)) (fun k _ ↦
    (hCycle k).const_mul (Real.exp (rate i * ((k + 1 : ℕ) : ℝ))))
  have hMax : ∀ᶠ b in g i,
      canonicalWarmShortProbeReturn (B i b) (T i) (rate i) (cutoff i) / ρ i <
        zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) + ε := by
    simp only [Nat.cast_add, Nat.cast_one] at hSum
    simpa only [canonicalWarmShortProbeReturn, Finset.sum_div, mul_div_assoc,
      Nat.cast_add, Nat.cast_one] using hSum.eventually_lt_const hi
  filter_upwards [hMax] with b hb Q hQ
  refine le_of_lt (lt_of_le_of_lt ?_ hb)
  apply div_le_div_of_nonneg_right _ (hρ i).le
  simp only [canonicalWarmShortProbeReturn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hQ)
    (fun _ _ _ ↦ mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)

end
end BoseEinstein
