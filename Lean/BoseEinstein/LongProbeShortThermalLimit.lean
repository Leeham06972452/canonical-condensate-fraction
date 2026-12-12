import BoseEinstein.CanonicalTerminalScaledCycleReturns
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! The short-cycle subtraction at a healing-scale cutoff. -/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

/-- The unit-temperature summand of the three-dimensional thermal series. -/
def longProbeUnitCycleWeight (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))

private theorem summable_longProbeUnitCycleWeight : Summable longProbeUnitCycleWeight := by
  change Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : -(3 / 2 : ℝ) < -1))

/-- A cutoff tending to infinity while `rate * cutoff` stays bounded gives
convergence of the tilted dimensionless short-cycle sum to the full series. -/
theorem tendsto_longProbe_tiltedShortCycleSeries {ι : Type*} {f : Filter ι}
    (cutoff : ι → ℕ) (rate : ι → ℝ) (hcutoff : Tendsto cutoff f atTop)
    (hrate : Tendsto rate f (𝓝 0)) {D : ℝ}
    (hBound : ∀ᶠ i in f, 0 ≤ rate i ∧ rate i * (cutoff i : ℝ) ≤ D) :
    Tendsto (fun i ↦ ∑ k ∈ Finset.range (cutoff i),
      Real.exp (rate i * ((k : ℝ) + 1)) * longProbeUnitCycleWeight k)
      f (𝓝 zetaThreeHalves) := by
  let c := longProbeUnitCycleWeight
  have hc (k : ℕ) : 0 ≤ c k := Real.rpow_nonneg (by positivity) _
  let F (i : ι) (k : ℕ) :=
    if k < cutoff i then Real.exp (rate i * ((k : ℝ) + 1)) * c k else 0
  have hF (k : ℕ) : Tendsto (fun i ↦ F i k) f (𝓝 (c k)) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp (hrate.mul_const ((k : ℝ) + 1))
    have hLim : Tendsto (fun i ↦ Real.exp (rate i * ((k : ℝ) + 1)) * c k) f (𝓝 (c k)) := by
      simpa only [Function.comp_apply, zero_mul, Real.exp_zero, one_mul] using h.mul_const (c k)
    refine hLim.congr' ?_
    filter_upwards [hcutoff.eventually (eventually_gt_atTop k)] with i hi
    exact (ite_eq_left hi).symm
  have hm : ∀ᶠ i in f, ∀ k, ‖F i k‖ ≤ Real.exp D * c k := by
    filter_upwards [hBound] with i hi k
    by_cases hk : k < cutoff i
    · dsimp only [F]
      rw [ite_eq_left hk, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hc k))]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hc k)
      have hCast : (k : ℝ) + 1 ≤ (cutoff i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      exact (mul_le_mul_of_nonneg_left hCast hi.1).trans hi.2
    · dsimp only [F]
      rw [ite_eq_right hk, norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) (hc k)
  have hT := tendsto_tsum_of_dominated_convergence
    (summable_longProbeUnitCycleWeight.mul_left (Real.exp D)) hF hm
  refine hT.congr ?_
  intro i
  rw [tsum_eq_sum (s := Finset.range (cutoff i)) (fun k hk ↦ ite_eq_right (mt Finset.mem_range.mpr hk))]
  exact Finset.sum_congr rfl (fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk))

/-- In the thermodynamic heat kernel, the tilted short-cycle sum differs
by a vanishing amount from the thermal density. The inverse temperature
may be unbounded as long as it stays bounded away from zero. -/
theorem tendsto_longProbe_shortThermalError_zero {ι : Type*} {f : Filter ι}
    (cutoff : ι → ℕ) (rate β : ι → ℝ) (hcutoff : Tendsto cutoff f atTop)
    (hrate : Tendsto rate f (𝓝 0)) {D βmin : ℝ} (hβmin : 0 < βmin)
    (hβ : ∀ᶠ i in f, βmin ≤ β i)
    (hBound : ∀ᶠ i in f, 0 ≤ rate i ∧ rate i * (cutoff i : ℝ) ≤ D) :
    Tendsto (fun i ↦ (∑ k ∈ Finset.range (cutoff i),
      Real.exp (rate i * ((k : ℝ) + 1)) * idealCycleCoefficient (β i) k) -
        zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))) f (𝓝 0) := by
  let S (i : ι) := (∑ k ∈ Finset.range (cutoff i),
    Real.exp (rate i * ((k : ℝ) + 1)) * longProbeUnitCycleWeight k) - zetaThreeHalves
  have hS : Tendsto S f (𝓝 0) := by
    simpa only [S, sub_self] using
      (tendsto_longProbe_tiltedShortCycleSeries cutoff rate hcutoff hrate hBound).sub
        (tendsto_const_nhds (x := zetaThreeHalves))
  have hT : Tendsto (fun i ↦ βmin ^ (-(3 / 2 : ℝ)) * ‖S i‖) f (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hS.norm.const_mul (βmin ^ (-(3 / 2 : ℝ)))
  have hNorm : Tendsto (fun i ↦ ‖(β i) ^ (-(3 / 2 : ℝ)) * S i‖) f (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      (Eventually.of_forall (fun _ ↦ norm_nonneg _)) ?_
    filter_upwards [hβ] with i hβi
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hβmin.le.trans hβi) _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hβmin hβi (by norm_num)) (norm_nonneg _)
  have hVal : Tendsto (fun i ↦ (β i) ^ (-(3 / 2 : ℝ)) * S i) f (𝓝 0) := by
    have hLo : Tendsto (fun i ↦ -‖(β i) ^ (-(3 / 2 : ℝ)) * S i‖) f (𝓝 0) := by
      simpa only [neg_zero] using hNorm.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hNorm ?_ ?_
    · exact Eventually.of_forall (fun i ↦ by rw [Real.norm_eq_abs]; exact neg_abs_le _)
    · exact Eventually.of_forall (fun i ↦ by rw [Real.norm_eq_abs]; exact le_abs_self _)
  refine hVal.congr' ?_
  filter_upwards [hβ] with i hi
  have hFactor (k : ℕ) : idealCycleCoefficient (β i) k = longProbeUnitCycleWeight k * (β i) ^ (-(3 / 2 : ℝ)) := by
    exact Real.mul_rpow (by positivity) (hβmin.le.trans hi)
  simp only [hFactor, ← mul_assoc, ← Finset.sum_mul, S]
  ring

/-- The many-period cutoff `2 floor(τ/(βu))` gives the thermal limit
as the ratio of a period to healing time tends to zero. -/
theorem tendsto_longProbe_shortThermalError_floor_zero {ι : Type*} {f : Filter ι}
    (u β : ι → ℝ) {τ B βmin : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B) (hβmin : 0 < βmin)
    (hβ : ∀ᶠ i in f, βmin ≤ β i) (hPos : ∀ᶠ i in f, 0 < u i * β i)
    (hRate : Tendsto (fun i ↦ u i * β i) f (𝓝 0)) :
    Tendsto (fun i ↦
      (∑ k ∈ Finset.range (2 * ⌊τ / (u i * β i)⌋₊),
        Real.exp ((B * (u i * β i)) * ((k : ℝ) + 1)) * idealCycleCoefficient (β i) k) -
        zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))) f (𝓝 0) := by
  let K (i : ι) := 2 * ⌊τ / (u i * β i)⌋₊
  have hK : Tendsto K f atTop := by
    apply tendsto_atTop.mpr
    intro n
    have hPos' : 0 < τ / ((n : ℝ) + 1) := by positivity
    filter_upwards [hRate.eventually_lt_const hPos', hPos] with i hi hpi
    have hFloor : n ≤ ⌊τ / (u i * β i)⌋₊ := by
      apply Nat.le_floor
      have h := (lt_div_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp hi
      apply (le_div_iff₀ hpi).mpr
      nlinarith only [h, hpi]
    dsimp only [K]
    omega
  have hTilt : Tendsto (fun i ↦ B * (u i * β i)) f (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul B
  refine tendsto_longProbe_shortThermalError_zero K _ β hK hTilt hβmin hβ (D := 2 * B * τ) ?_
  filter_upwards [hPos] with i hi
  refine ⟨mul_nonneg hB hi.le, ?_⟩
  have hF := (le_div_iff₀ hi).mp (Nat.floor_le (div_nonneg hτ.le hi.le))
  have hScaled := mul_le_mul_of_nonneg_left hF (show 0 ≤ 2 * B by positivity)
  dsimp only [K]
  push_cast
  nlinarith only [hScaled]

/-- The physical torus return sum approaches the thermal density when the
box limit is taken at each fixed coupling before the dilute limit. -/
theorem eventually_longProbe_shortThermalError_physical_successive
    {ι σ : Type*} {dilute : Filter ι} {box : Filter σ}
    (L : ι → σ → SideLength) (u β : ι → ℝ) {τ B βmin : ℝ}
    (hτ : 0 < τ) (hB : 0 ≤ B) (hβmin : 0 < βmin) (hβpos : ∀ i, 0 < β i)
    (hβ : ∀ᶠ i in dilute, βmin ≤ β i) (hPos : ∀ᶠ i in dilute, 0 < u i * β i)
    (hRate : Tendsto (fun i ↦ u i * β i) dilute (𝓝 0))
    (hSide : ∀ i, Tendsto (fun s ↦ (L i s).val ^ 2 * (4 * Real.pi / β i)) box atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in dilute, ∀ᶠ s in box,
      |(∑ k ∈ Finset.range (2 * ⌊τ / (u i * β i)⌋₊),
        Real.exp ((B * (u i * β i)) * ((k : ℝ) + 1)) *
          (freeTorusHeatKernel (L i s) (((k + 1 : ℕ) : ℝ) * (β i / (4 * Real.pi))) 0 0).toReal) -
        zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))| < ε := by
  have hOuter := (tendsto_longProbe_shortThermalError_floor_zero u β hτ hB hβmin hβ hPos hRate).norm
  rw [norm_zero] at hOuter
  filter_upwards [hOuter.eventually_lt_const hε] with i hi
  let t : Temperature := ⟨4 * Real.pi / β i, by positivity [hβpos i]⟩
  let b (s : σ) : Box := ⟨0, L i s⟩
  let a (k : ℕ) := Real.exp ((B * (u i * β i)) * ((k : ℝ) + 1))
  let M := 2 * ⌊τ / (u i * β i)⌋₊
  let bIdeal := zetaThreeHalves * (β i) ^ (-(3 / 2 : ℝ))
  have ht : scaledInverseTemperature 1 t = β i := by
    simp only [scaledInverseTemperature, densityLength, Real.one_rpow, one_pow, one_mul]
    change 4 * Real.pi / (4 * Real.pi / β i) = β i
    field_simp [Real.pi_ne_zero, (hβpos i).ne']
  have hInv : t.val⁻¹ = β i / (4 * Real.pi) := by
    change (4 * Real.pi / β i)⁻¹ = β i / (4 * Real.pi)
    exact inv_div _ _
  have hCycle (k : ℕ) : Tendsto (fun s ↦
      (freeTorusHeatKernel (L i s) (((k + 1 : ℕ) : ℝ) * (β i / (4 * Real.pi))) 0 0).toReal)
      box (𝓝 (idealCycleCoefficient (β i) k)) := by
    have h := tendsto_scaledCycleReturn b (fun _ ↦ t) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (hβpos i) (by simpa only [ht] using tendsto_const_nhds (x := β i)) (hSide i) k
    simpa only [b, hInv, div_one] using h
  have hSum := tendsto_finsetSum (Finset.range M) (fun k _ ↦ (hCycle k).const_mul (a k))
  have hInner := (hSum.sub (tendsto_const_nhds (x := bIdeal))).norm
  simpa only [Real.norm_eq_abs, a, M, bIdeal] using hInner.eventually_lt_const hi

end
end BoseEinstein
