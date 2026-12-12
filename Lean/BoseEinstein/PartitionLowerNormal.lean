import BoseEinstein.PartitionLowerEntropy
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The confinement bound in the normal regime

A numerical zeta bound and the ideal critical temperature bound the
thermal size of the confined cells. At low density the interaction range
also fits the packing margin, uniformly for all normal temperatures.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

theorem zetaThreeHalves_le_three : zetaThreeHalves ≤ 3 := by
  let f (x : ℝ) := x ^ (-(3 / 2 : ℝ))
  have ha : AntitoneOn f (Ici (1 : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by norm_num)
  have hint : IntegrableOn f (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have htail := AntitoneOn.tsum_comp_add_le_integral 1 (by simpa only [Nat.cast_one] using ha)
    (by simpa only [Nat.cast_one] using hint) (f := f)
    (fun x hx ↦ Real.rpow_nonneg ((by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ)).trans
      (Set.mem_Ioi.mp hx)).le _)
  have hint' : (∫ x in Ioi (1 : ℝ), f x) = 2 := by
    dsimp only [f]
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  have hs : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.2 (by norm_num : -(3 / 2 : ℝ) < -1))
  unfold zetaThreeHalves
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, Nat.cast_succ]
  have htail' : (∑' n : ℕ, (n + 1 + 1 : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 2 := by
    simpa only [Nat.cast_one, Nat.cast_add, f, hint'] using htail
  linarith

private theorem density_le_sqrt_temperature_cube {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature)
    (hT : idealTemperature ρ ≤ T.val) : ρ ≤ Real.sqrt T.val ^ 3 := by
  have hpow (a : ℝ) (ha : 0 ≤ a) : Real.sqrt a ^ 3 = a ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have hπ : 0 ≤ (4 : ℝ) * Real.pi := by positivity
  have hπ4 : (4 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  have hπ3 : (3 : ℝ) ≤ (4 * Real.pi) ^ (3 / 2 : ℝ) := by
    rw [← hpow _ hπ]
    have hp : (2 : ℝ) ≤ Real.sqrt (4 * Real.pi) := by
      have h := Real.sqrt_le_sqrt hπ4
      simpa only [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
    exact (show (3 : ℝ) ≤ (2 : ℝ)^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hp 3)
  have hId : idealTemperature ρ ^ (3 / 2 : ℝ) =
      (4 * Real.pi) ^ (3 / 2 : ℝ) * (ρ / zetaThreeHalves) := by
    rw [idealTemperature, Real.mul_rpow hπ (Real.rpow_nonneg (div_nonneg hρ.le zetaThreeHalves_pos.le) _),
      ← Real.rpow_mul (div_nonneg hρ.le zetaThreeHalves_pos.le)]
    norm_num
  calc
    ρ = zetaThreeHalves * (ρ / zetaThreeHalves) := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ ρ zetaThreeHalves_pos.ne']
    _ ≤ (4 * Real.pi) ^ (3 / 2 : ℝ) * (ρ / zetaThreeHalves) :=
      mul_le_mul_of_nonneg_right (zetaThreeHalves_le_three.trans hπ3)
        (div_nonneg hρ.le zetaThreeHalves_pos.le)
    _ = idealTemperature ρ ^ (3 / 2 : ℝ) := hId.symm
    _ ≤ T.val ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (idealTemperature_pos hρ).le hT (by norm_num)
    _ = Real.sqrt T.val ^ 3 := (hpow _ T.property.le).symm

private theorem normalTemperature_confinementWidth_margin {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature)
    (hT : idealTemperature ρ ≤ T.val) :
    54 * confinementWidth (T.val⁻¹ / 2)^3 * ρ < 1 := by
  have hm := density_le_sqrt_temperature_cube hρ T hT
  have hS := Real.sqrt_pos.mpr T.property
  have hwidth : confinementWidth (T.val⁻¹ / 2) = (Real.sqrt T.val)⁻¹ / 100 := by
    rw [confinementWidth, show 2 * (T.val⁻¹ / 2) = T.val⁻¹ by ring, Real.sqrt_inv]
  calc
    _ ≤ 54 * confinementWidth (T.val⁻¹ / 2)^3 * (Real.sqrt T.val)^3 :=
      mul_le_mul_of_nonneg_left hm (by rw [hwidth]; positivity)
    _ = 54 / 1000000 := by
      rw [hwidth]
      field_simp [hS.ne']
      ring
    _ < _ := by norm_num

/-- In all density sectors and at every normal temperature, the lower bound
is uniform once the density is sufficiently small. -/
theorem eventually_normalPhase_partitionFunction_ge_thermalVolume (v : Interaction) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, idealTemperature ρ ≤ T.val →
      ∀ᶠ b in thermodynamic ρ, ∀ j ≤ b.particles,
        (confinementLowerConstant * thermalVolume (⟨j, b.side⟩ : Box) T)^j / (j.factorial : ℝ) ≤
          interactionPartitionFunction ⟨j, b.side⟩ v T := by
  let R := confinementRange v
  have hR : 0 < R := confinementRange_pos v
  have hCR : 0 < 54 * (2*R)^3 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (inv_pos.mpr hCR)).filter_mono nhdsWithin_le_nhds] with ρ hρ hρR
  intro T hT
  let d := max (2*R) (confinementWidth (T.val⁻¹ / 2))
  have hρ0 : 0 < ρ := hρ
  have hd : confinementRange v < d := (show R < 2*R by linarith).trans_le (le_max_left _ _)
  have hd0 := hR.trans hd
  have hw : confinementWidth (T.val⁻¹ / 2) ≤ d := le_max_right _ _
  have hCRρ : 54 * (2*R)^3 * ρ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hCR).mp (by simpa only [one_div] using hρR)
  have hCdρ : 54 * d^3 * ρ < 1 := by
    rcases le_total (2*R) (confinementWidth (T.val⁻¹ / 2)) with h | h
    · dsimp only [d]
      rw [max_eq_right h]
      exact normalTemperature_confinementWidth_margin hρ0 T hT
    · dsimp only [d]
      rwa [max_eq_left h]
  have hC : 0 < 54*d^3 := by positivity
  have hD : ρ < (54*d^3)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hC).mpr (by simpa only [mul_comm ρ] using hCdρ)
  filter_upwards [tendsto_atTop.mp (tendsto_side_thermodynamic ρ) (6*d),
    (tendsto_order.mp (tendsto_density_thermodynamic ρ)).2 _ hD] with b hL hρb
  intro j hj
  let B : Box := ⟨j, b.side⟩
  have hbj : B.density ≤ b.density :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) b.volume_pos.le
  have h' : b.density * (54*d^3) < 1 := (lt_div_iff₀ hC).mp (by simpa only [one_div] using hρb)
  apply interactionPartitionFunction_ge_thermalVolume B v T hd hw hL
  exact (mul_le_mul_of_nonneg_left hbj hC.le).trans (by simpa only [mul_comm b.density] using h'.le)


private theorem density_le_three_thermal_factor {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature)
    (hT : idealTemperature ρ ≤ T.val) :
    ρ ≤ 3 * (Real.sqrt T.val / (2 * Real.sqrt Real.pi))^3 := by
  let a := (4 * Real.pi : ℝ) ^ (3 / 2 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hId : idealTemperature ρ ^ (3 / 2 : ℝ) = a * (ρ / zetaThreeHalves) := by
    rw [idealTemperature, Real.mul_rpow (by positivity)
      (Real.rpow_nonneg (div_nonneg hρ.le zetaThreeHalves_pos.le) _),
      ← Real.rpow_mul (div_nonneg hρ.le zetaThreeHalves_pos.le)]
    norm_num [a]
  have hpow (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 3 = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hC : (2 * Real.sqrt Real.pi)^3 = a := by
    change _ = (4 * Real.pi : ℝ) ^ (3 / 2 : ℝ)
    rw [← hpow _ (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hI : (idealTemperature ρ) ^ (3 / 2 : ℝ) ≤ T.val ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (idealTemperature_pos hρ).le hT (by norm_num)
  calc
    ρ = zetaThreeHalves * (idealTemperature ρ ^ (3 / 2 : ℝ) / a) := by
      rw [hId, mul_div_cancel_left₀ _ ha.ne', ← mul_div_assoc, mul_div_cancel_left₀ _ zetaThreeHalves_pos.ne']
    _ ≤ 3 * (T.val ^ (3 / 2 : ℝ) / a) :=
      mul_le_mul zetaThreeHalves_le_three (div_le_div_of_nonneg_right hI ha.le)
        (div_nonneg (Real.rpow_nonneg (idealTemperature_pos hρ).le _) ha.le) (by norm_num)
    _ = _ := by rw [div_pow, hC, hpow _ T.property.le]

private theorem thermalVolume_eq_volume_mul_temperature_factor (b : Box) (T : Temperature) :
    thermalVolume b T = b.volume * (Real.sqrt T.val / (2 * Real.sqrt Real.pi))^3 := by
  unfold thermalVolume thermalSide Box.volume
  rw [← mul_pow, mul_div_assoc]

/-- The log ratio of the half-period and full-period partition functions is
bounded by a universal constant times the particle count in the normal regime. -/
theorem eventually_normalPhase_log_partitionFunction_double_sub_le (v : Interaction) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, idealTemperature ρ ≤ T.val →
      ∀ᶠ b in thermodynamic ρ, ∀ j ≤ b.particles,
        Real.log (interactionPartitionFunction ⟨j, b.side⟩ v (doubleTemperature T)) -
          Real.log (interactionPartitionFunction ⟨j, b.side⟩ v T) ≤
            (j : ℝ) * Real.log (192 * Real.exp 1 / confinementLowerConstant) := by
  filter_upwards [self_mem_nhdsWithin, eventually_normalPhase_partitionFunction_ge_thermalVolume v] with
    ρ hρ hLower
  intro T hT
  let T' := doubleTemperature T
  let g := (Real.sqrt T'.val / (2 * Real.sqrt Real.pi))^3
  have hρ0 : 0 < ρ := hρ
  have hT' : idealTemperature ρ ≤ T'.val := hT.trans (by
    change T.val ≤ 2*T.val
    linarith [T.property])
  have hg : 0 < g := pow_pos (div_pos (Real.sqrt_pos.mpr T'.property) (by positivity)) _
  have hD : ρ < 4*g := (density_le_three_thermal_factor hρ0 T' hT').trans_lt (by linarith)
  let L := (2 * Real.sqrt Real.pi) / Real.sqrt T'.val
  have hS := Real.sqrt_pos.mpr T'.property
  filter_upwards [hLower T hT, tendsto_atTop.mp (tendsto_side_thermodynamic ρ) L,
    (tendsto_order.mp (tendsto_density_thermodynamic ρ)).2 _ hD] with b hb hL hρb
  intro j hj
  let B : Box := ⟨j, b.side⟩
  have hstep : 1 ≤ thermalSide B T' := by
    unfold thermalSide
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt Real.pi)).mpr
    rw [one_mul]
    exact (div_le_iff₀ hS).mp hL
  have hN : (j : ℝ) ≤ 4 * thermalVolume B T' := by
    have hb' := (div_le_iff₀ b.volume_pos).mp hρb.le
    rw [thermalVolume_eq_volume_mul_temperature_factor]
    change (j : ℝ) ≤ 4 * (b.volume * g)
    exact (Nat.cast_le.mpr hj).trans (hb'.trans_eq (by ring))
  exact log_partitionFunction_double_sub_le B v T hstep hN (hb j hj)
end
end BoseEinstein
