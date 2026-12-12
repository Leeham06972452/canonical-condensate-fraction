import BoseEinstein.CuttingCollarEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subextensive entropy cost of the collar

The full torus heat trace has logarithm of order log of the side. Its
product with the discarded number is subextensive at the seam loss scale.
-/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

theorem one_le_oneParticleHeatTrace (L : SideLength) (T : Temperature) :
    1 ≤ oneParticleHeatTrace L T := by
  have h := le_hasSum (summable_oneParticleBoltzmannWeight L T).hasSum
    (0 : Mode) (fun _ _ ↦ Real.exp_nonneg _)
  change oneParticleBoltzmannWeight L T 0 ≤ oneParticleHeatTrace L T at h
  simpa only [oneParticleBoltzmannWeight, momentumNorm_sq_eq_sum, Pi.zero_apply, Int.cast_zero, mul_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, neg_zero, zero_div, Real.exp_zero] using h

private def collarHeatFactor (T : Temperature) : ℝ :=
  1 + Real.sqrt T.val / (2 * Real.sqrt Real.pi)

private theorem collarHeatFactor_pos (T : Temperature) : 0 < collarHeatFactor T := by
  unfold collarHeatFactor
  positivity

private theorem log_collarHeatTrace_le (L : SideLength) (T : Temperature) (hL : 1 ≤ L.val) :
    Real.log (2 * oneParticleHeatTrace L T) ≤
      Real.log (2 * collarHeatFactor T ^ 3) + 3 * Real.log L.val := by
  let c := collarHeatFactor T
  have h : oneParticleHeatTrace L T ≤ (L.val * c) ^ 3 := (oneParticleHeatTrace_le L T).trans
    (pow_le_pow_left₀ (by positivity) (by
      unfold c collarHeatFactor
      have h' : L.val * (Real.sqrt T.val / (2 * Real.sqrt Real.pi)) =
          L.val * Real.sqrt T.val / (2 * Real.sqrt Real.pi) := mul_div_assoc .. |>.symm
      rw [mul_add, mul_one, h']
      exact add_le_add_left hL _) 3)
  have h' := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) (oneParticleHeatTrace_pos L T))
    (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  refine h'.trans_eq ?_
  rw [mul_pow, show 2 * (L.val ^ 3 * c ^ 3) = (2 * c ^ 3) * L.val ^ 3 by ring,
    Real.log_mul (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ (collarHeatFactor_pos T).ne')) (pow_ne_zero _ L.property.ne'),
    Real.log_pow, Nat.cast_ofNat]

/-- The collar entropy penalty per unit volume vanishes whenever the mean
discarded number is at most a constant times volume divided by root side. -/
theorem tendsto_cuttingCollar_entropy_penalty {α : Type*} {l : Filter α}
    (b : α → Box) (T : Temperature) (m : α → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hL : Tendsto (fun a ↦ (b a).side.val) l atTop)
    (hm : ∀ᶠ a in l, 0 ≤ m a ∧ m a ≤ A * (b a).volume / Real.sqrt (b a).side.val) :
    Tendsto (fun a ↦ (Real.log 2 + m a * Real.log (2 * oneParticleHeatTrace (b a).side T)) /
      (b a).volume) l (𝓝 0) := by
  let x (a : α) := (b a).side.val
  let c := Real.log (2 * collarHeatFactor T ^ 3)
  have hx : Tendsto x l atTop := hL
  have hV : Tendsto (fun a ↦ (b a).volume) l atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hx
  have hInvV := tendsto_inv_atTop_zero.comp hV
  have hInvSqrt : Tendsto (fun a ↦ (Real.sqrt (x a))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hx)
  have hLog : Tendsto (fun a ↦ Real.log (x a) / Real.sqrt (x a)) l (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).tendsto_div_nhds_zero.comp hx
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using h
  have hSmall : Tendsto (fun a ↦ Real.log 2 / (b a).volume +
      A * (c / Real.sqrt (x a) + 3 * (Real.log (x a) / Real.sqrt (x a)))) l (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, Pi.add_apply, Pi.mul_apply, zero_add, mul_zero] using
      ((hInvV.const_mul (Real.log 2)).add (((hInvSqrt.const_mul c).add (hLog.const_mul 3)).const_mul A))
  have h₀ (a : α) : 0 ≤ Real.log (2 * oneParticleHeatTrace (b a).side T) :=
    Real.log_nonneg (by linarith [one_le_oneParticleHeatTrace (b a).side T])
  refine squeeze_zero' (hm.mono (fun a ha ↦ div_nonneg (add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg ha.1 (h₀ a))) (b a).volume_pos.le)) ?_ hSmall
  filter_upwards [hm, (tendsto_atTop.1 hx) 1] with a ha hLa
  have hS : 0 < Real.sqrt (x a) := Real.sqrt_pos.2 (b a).side.property
  have hU := log_collarHeatTrace_le (b a).side T hLa
  have hN : m a / (b a).volume ≤ A / Real.sqrt (x a) := by
    apply (div_le_iff₀ (b a).volume_pos).2
    convert ha.2 using 1
    ring
  rw [add_div, mul_div_right_comm]
  apply add_le_add_right
  calc
    _ ≤ A / Real.sqrt (x a) * Real.log (2 * oneParticleHeatTrace (b a).side T) :=
      mul_le_mul_of_nonneg_right hN (h₀ a)
    _ ≤ A / Real.sqrt (x a) * (c + 3 * Real.log (x a)) :=
      mul_le_mul_of_nonneg_left hU (div_nonneg hA hS.le)
    _ = _ := by ring

end
end BoseEinstein
