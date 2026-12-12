import BoseEinstein.IdealAnnulusContinuum
import BoseEinstein.IdealAnnulusPartition

/-!
# The thermodynamic massive ideal pressure

The occupation reference has a Gaussian-decaying logarithmic weight at
positive mass. Its logarithmic partition function per volume converges to
the corresponding continuum pressure multiplied by the inverse temperature.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-- The contribution of one mode to the grand-canonical logarithmic
partition function. -/
def idealLogWeight (a : ℝ) : ℝ := -Real.log (1 - Real.exp (-a))

theorem idealLogWeight_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ idealLogWeight a :=
  neg_nonneg.2 <| Real.log_nonpos
    (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ha)))
    (sub_le_self _ (Real.exp_nonneg _))

private theorem idealLogWeight_le {a : ℝ} (ha : 0 < a) :
    idealLogWeight a ≤ Real.exp (-a) / (1 - Real.exp (-a)) := by
  have h := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos ha))
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 h)
  rw [Real.log_inv] at hlog
  calc
    idealLogWeight a ≤ (1 - Real.exp (-a))⁻¹ - 1 := hlog
    _ = _ := by field_simp [h.ne']; ring

/-- The continuum logarithmic pressure in the rescaled momentum variables. -/
def massiveIdealContinuumLogPressure (β m : ℝ) : ℝ :=
  (∫ x, idealLogWeight (continuumIdealGap β m x)) / (2 * Real.pi) ^ 3

private theorem continuous_idealLogWeight_continuumIdealGap {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    Continuous (fun x ↦ idealLogWeight (continuumIdealGap β m x)) := by
  have hc : Continuous (fun x ↦ 1 - Real.exp (-(continuumIdealGap β m x))) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_continuumIdealGap β m).neg)
  refine (hc.log (fun x ↦ ?_)).neg
  exact (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hβ
    (add_pos_of_nonneg_of_pos (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm))))).ne'

private theorem idealLogWeight_continuum_le_gaussian {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (x : Fin 3 → ℝ) :
    idealLogWeight (continuumIdealGap β m x) ≤
      (1 - Real.exp (-(β * m)))⁻¹ *
        Real.exp (-(β * rescaledKineticCoefficient) * momentumEuclideanNorm x ^ 2) := by
  let f := Real.exp (-(continuumIdealGap β m x))
  let g := Real.exp (-(β * m))
  have hgap : β * m ≤ continuumIdealGap β m x :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))) hβ.le
  have hg : g < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hβ hm))
  have hfg : f ≤ g := Real.exp_le_exp.2 (neg_le_neg hgap)
  have h := idealLogWeight_le ((mul_pos hβ hm).trans_le hgap)
  change idealLogWeight (continuumIdealGap β m x) ≤ f / (1 - f) at h
  have he : f = g * Real.exp (-(β * rescaledKineticCoefficient) * momentumEuclideanNorm x ^ 2) := by
    dsimp only [f, g, continuumIdealGap]
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ f / (1 - f) := h
    _ ≤ (1 - g)⁻¹ * f := by
      rw [div_eq_mul_inv, mul_comm f]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (sub_pos.2 hg) (sub_le_sub_left hfg 1)) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [he]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (Real.exp_nonneg _) hg.le) (inv_nonneg.2 (sub_nonneg.2 hg.le))

private theorem momentumEuclideanNorm_sq (x : Fin 3 → ℝ) :
    momentumEuclideanNorm x ^ 2 = ∑ j : Fin 3, x j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem momentumGridSample_sq_le {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (x : Fin 3 → ℝ) :
    momentumEuclideanNorm x ^ 2 ≤
      2 * momentumEuclideanNorm (momentumGridPoint h (momentumGridIndex h x)) ^ 2 + 6 := by
  let y := momentumGridPoint h (momentumGridIndex h x)
  have hxy : ‖y - x‖ ≤ 1 := (norm_momentumGridPoint_sub_le hh x).trans hh₁
  have hi (j : Fin 3) : x j ^ 2 ≤ 2 * y j ^ 2 + 2 := by
    have hz : |y j - x j| ≤ 1 := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (y - x) j).trans hxy
    have hsq : (y j - x j) ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hz 2
    nlinarith only [hsq, sq_nonneg (y j + (y j - x j))]
  rw [momentumEuclideanNorm_sq, momentumEuclideanNorm_sq]
  calc
    _ ≤ ∑ j : Fin 3, (2 * y j ^ 2 + 2) := Finset.sum_le_sum (fun j _ ↦ hi j)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; norm_num; rfl

/-- At every fixed positive mass and inverse temperature, the normalized
logarithmic partition function converges along the thermodynamic filter. -/
theorem tendsto_massiveIdealLogPartition_per_volume (ρ : ℝ) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    Tendsto (fun b : Box ↦ massiveIdealLogPartition b.side β m / b.volume)
      (thermodynamic ρ) (𝓝 (massiveIdealContinuumLogPressure β m)) := by
  let _ : (thermodynamic ρ).IsCountablyGenerated := by unfold thermodynamic; infer_instance
  let h (b : Box) := 2 * Real.pi / b.side.val
  let f (x : Fin 3 → ℝ) := idealLogWeight (continuumIdealGap β m x)
  let a := β * rescaledKineticCoefficient
  let C := (1 - Real.exp (-(β * m)))⁻¹
  let G (x : Fin 3 → ℝ) := (C * Real.exp (3 * a)) * Real.exp (-(a / 2) * momentumEuclideanNorm x ^ 2)
  have ha : 0 < a := mul_pos hβ rescaledKineticCoefficient_pos
  have hC : 0 ≤ C := inv_nonneg.2 (sub_nonneg.2
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ.le hm.le))))
  have hG : Integrable G volume := (integrable_momentumGaussian (half_pos ha)).const_mul _
  have hf (x : Fin 3 → ℝ) : 0 ≤ f x := idealLogWeight_nonneg
    (mul_nonneg hβ.le (add_nonneg (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm.le))
  have hh (b : Box) : 0 < h b := div_pos (mul_pos (by norm_num) Real.pi_pos) b.side.property
  have ht : Tendsto h (thermodynamic ρ) (𝓝 0) := by
    simpa only [h, div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_side_thermodynamic ρ)) :
        Tendsto (fun b : Box ↦ (2 * Real.pi) * b.side.val⁻¹) _ (𝓝 ((2 * Real.pi) * 0)))
  have hdom (b : Box) (hb : h b ≤ 1) (x : Fin 3 → ℝ) :
      f (momentumGridPoint (h b) (momentumGridIndex (h b) x)) ≤ G x := by
    let y := momentumGridPoint (h b) (momentumGridIndex (h b) x)
    have hnorm : momentumEuclideanNorm x ^ 2 ≤ 2 * momentumEuclideanNorm y ^ 2 + 6 :=
      momentumGridSample_sq_le (hh b) hb x
    have hmul := mul_le_mul_of_nonneg_left hnorm ha.le
    change f y ≤ G x
    calc
      _ ≤ C * Real.exp (-a * momentumEuclideanNorm y ^ 2) := idealLogWeight_continuum_le_gaussian hβ hm y
      _ ≤ C * Real.exp (3 * a + -(a / 2) * momentumEuclideanNorm x ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.exp_le_exp.2
        linarith only [hmul]
      _ = _ := by dsimp only [G]; rw [Real.exp_add, mul_assoc]
  have hgrid (b : Box) (k : Mode) :
      f (momentumGridPoint (h b) k) = -Real.log (1 - massiveIdealModeWeight b.side β m k) := rfl
  have hs (b : Box) : Summable (fun k ↦ f (momentumGridPoint (h b) k)) := by
    simp_rw [hgrid]
    exact (summable_massiveIdealLogPartition b.side hβ m).neg
  have hlim := (tendsto_momentumGrid_tsum_integral hh ht hf hG hdom
    (Eventually.of_forall fun _ ↦ (continuous_idealLogWeight_continuumIdealGap hβ hm).continuousAt) hs).div_const
      ((2 * Real.pi) ^ 3)
  refine hlim.congr' (Eventually.of_forall fun b ↦ ?_)
  change (h b ^ 3 * (∑' k, f (momentumGridPoint (h b) k))) / (2 * Real.pi) ^ 3 =
    massiveIdealLogPartition b.side β m / b.side.val ^ 3
  simp_rw [hgrid, tsum_neg]
  rw [← massiveIdealLogPartition]
  dsimp only [h]
  field_simp [b.side.property.ne', Real.pi_ne_zero]

end
end BoseEinstein
