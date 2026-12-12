import BoseEinstein.IdealAnnulus
import BoseEinstein.IdealAnnulusRiemann
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The thermodynamic ideal annulus mean

Lebesgue measure is taken on the three real momentum coordinates. The
density of the momentum lattice in these coordinates contributes the
factor `(2 * π)⁻³`.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

/-- The Euclidean length on momentum coordinates. -/
def momentumEuclideanNorm (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ j, x j ^ 2)

theorem momentumEuclideanNorm_eq_norm_toLp (x : Fin 3 → ℝ) :
    momentumEuclideanNorm x = ‖WithLp.toLp 2 x‖ := by
  rw [PiLp.norm_eq_of_L2]
  change Real.sqrt (∑ j, x j ^ 2) = Real.sqrt (∑ j, ‖x j‖ ^ 2)
  simp only [Real.norm_eq_abs, sq_abs]

theorem continuous_momentumEuclideanNorm : Continuous momentumEuclideanNorm := by
  unfold momentumEuclideanNorm
  fun_prop

theorem coordinate_supNorm_le_momentumEuclideanNorm (x : Fin 3 → ℝ) :
    ‖x‖ ≤ momentumEuclideanNorm x := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

/-- The continuum annulus associated to the finite-box mode set. -/
def momentumAnnulus (r R : ℝ) : Set (Fin 3 → ℝ) :=
  {x | r ≤ momentumEuclideanNorm x ∧ momentumEuclideanNorm x ≤ R}

theorem isClosed_momentumAnnulus (r R : ℝ) : IsClosed (momentumAnnulus r R) :=
  (isClosed_le continuous_const continuous_momentumEuclideanNorm).inter
    (isClosed_le continuous_momentumEuclideanNorm continuous_const)

private theorem frontier_momentumAnnulus_subset (r R : ℝ) :
    frontier (momentumAnnulus r R) ⊆ {x | momentumEuclideanNorm x = r} ∪
      {x | momentumEuclideanNorm x = R} := by
  intro x hx
  have hx' : x ∈ momentumAnnulus r R := by
    rw [frontier, (isClosed_momentumAnnulus r R).closure_eq] at hx
    exact hx.1
  by_contra h
  have hne : momentumEuclideanNorm x ≠ r ∧ momentumEuclideanNorm x ≠ R := by
    simpa only [mem_union, mem_ofPred_eq, not_or] using h
  have hstrict : r < momentumEuclideanNorm x ∧ momentumEuclideanNorm x < R :=
    ⟨hx'.1.lt_of_ne hne.1.symm, hx'.2.lt_of_ne hne.2⟩
  let A : Set (Fin 3 → ℝ) := {y | r < momentumEuclideanNorm y ∧ momentumEuclideanNorm y < R}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_momentumEuclideanNorm).inter
    (isOpen_lt continuous_momentumEuclideanNorm continuous_const)
  have hsub : A ⊆ momentumAnnulus r R := fun y hy ↦ ⟨hy.1.le, hy.2.le⟩
  exact hx.2 (mem_interior.2 ⟨A, hsub, hA, hstrict⟩)

private theorem volume_momentumEuclideanNorm_eq (s : ℝ) :
    volume {x | momentumEuclideanNorm x = s} = 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := volume
  have h := Measure.addHaar_sphere μ (0 : EuclideanSpace ℝ (Fin 3)) s
  have hpres := PiLp.volume_preserving_toLp (Fin 3)
  change μ (Metric.sphere 0 s) = 0 at h
  rw [show μ = Measure.map (WithLp.toLp 2) volume from hpres.map_eq.symm,
    Measure.map_apply hpres.measurable Metric.isClosed_sphere.measurableSet] at h
  have he : (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹' Metric.sphere 0 s =
      {x | momentumEuclideanNorm x = s} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, Metric.mem_sphere, dist_zero_right,
      momentumEuclideanNorm_eq_norm_toLp]
  rw [he] at h
  exact h

theorem volume_frontier_momentumAnnulus (r R : ℝ) :
    volume (frontier (momentumAnnulus r R)) = 0 := by
  apply measure_mono_null (frontier_momentumAnnulus_subset r R)
  apply le_antisymm _ zero_le
  exact (measure_union_le _ _).trans_eq (by rw [volume_momentumEuclideanNorm_eq,
    volume_momentumEuclideanNorm_eq, zero_add])

/-- The ideal dimensionless energy on continuum momentum coordinates. -/
def continuumIdealGap (β m : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  β * (rescaledKineticCoefficient * momentumEuclideanNorm x ^ 2 + m)

theorem continuous_continuumIdealGap (β m : ℝ) : Continuous (continuumIdealGap β m) := by
  unfold continuumIdealGap
  exact continuous_const.mul ((continuous_const.mul (continuous_momentumEuclideanNorm.pow 2)).add continuous_const)

private theorem continuumIdealGap_lower {β m r : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m)
    (hr : 0 ≤ r) {x : Fin 3 → ℝ} (hx : r ≤ momentumEuclideanNorm x) :
    β * (rescaledKineticCoefficient * r ^ 2) ≤ continuumIdealGap β m x :=
  mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hx 2) rescaledKineticCoefficient_pos.le).trans
      (le_add_of_nonneg_right hm)) hβ

/-- The continuum reference count per unit volume on the annulus. -/
def idealAnnulusDensity (β m r R : ℝ) : ℝ :=
  (∫ x in momentumAnnulus r R, boseOccupation (continuumIdealGap β m x)) /
    (2 * Real.pi) ^ 3

private theorem continuousOn_annularBoseOccupation {β m r R : ℝ}
    (hβ : 0 < β) (hm : 0 ≤ m) (hr : 0 < r) :
    ContinuousOn (fun x ↦ boseOccupation (continuumIdealGap β m x)) (momentumAnnulus r R) := by
  intro x hx
  have hp : 0 < continuumIdealGap β m x :=
    (mul_pos hβ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hr))).trans_le
      (continuumIdealGap_lower hβ.le hm hr.le hx.1)
  have hden : Real.exp (continuumIdealGap β m x) - 1 ≠ 0 :=
    (sub_pos.2 (Real.one_lt_exp_iff.2 hp)).ne'
  exact (((Real.continuous_exp.comp (continuous_continuumIdealGap β m)).sub continuous_const).continuousWithinAt).inv₀ hden

/-- The mean density of the annular ideal reference converges to the
continuum Bose integral along arbitrary thermodynamic boxes. -/
theorem tendsto_idealAnnulusMeanCount_per_volume (ρ : ℝ) {β m r R : ℝ}
    (hβ : 0 < β) (hm : 0 ≤ m) (hr : 0 < r) :
    Tendsto (fun b : Box ↦ idealAnnulusMeanCount b.side β m r R / b.volume)
      (thermodynamic ρ) (𝓝 (idealAnnulusDensity β m r R)) := by
  let _ : (thermodynamic ρ).IsCountablyGenerated := by unfold thermodynamic; infer_instance
  let h (b : Box) := 2 * Real.pi / b.side.val
  let A (b : Box) := annulusModes b.side r R
  let f := (momentumAnnulus r R).indicator (fun x ↦ boseOccupation (continuumIdealGap β m x))
  let a := β * (rescaledKineticCoefficient * r ^ 2)
  have hp : 0 < a := mul_pos hβ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hr))
  have hmin : 0 < Real.exp a - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hp)
  have hpos (b : Box) : 0 < h b := div_pos (mul_pos (by norm_num) Real.pi_pos) b.side.property
  have ht : Tendsto h (thermodynamic ρ) (𝓝 0) := by
    simpa only [h, div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_side_thermodynamic ρ)) :
        Tendsto (fun b : Box ↦ (2 * Real.pi) * b.side.val⁻¹) _ (𝓝 ((2 * Real.pi) * 0)))
  have hcont : ∀ᵐ x ∂volume, ContinuousAt f x := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_frontier_momentumAnnulus r R)] with x hx
    exact ((continuousOn_annularBoseOccupation hβ hm hr).mono interior_subset).continuousAt_indicator hx
  have hbound (x : Fin 3 → ℝ) : ‖f x‖ ≤ boseOccupation a := by
    by_cases hx : x ∈ momentumAnnulus r R
    · rw [show f x = boseOccupation (continuumIdealGap β m x) from indicator_of_mem hx _]
      have hl := continuumIdealGap_lower hβ.le hm hr.le hx.1
      have hd := sub_le_sub_right (Real.exp_le_exp.2 hl) 1
      rw [boseOccupation, Real.norm_of_nonneg (inv_nonneg.2 (hmin.le.trans hd))]
      exact inv_anti₀ hmin hd
    · rw [show f x = 0 from indicator_of_notMem hx _]
      exact norm_zero.trans_le (inv_nonneg.mpr hmin.le)
  have hsup (x : Fin 3 → ℝ) (hx : R < ‖x‖) : f x = 0 :=
    indicator_of_notMem (fun hmem ↦ hx.not_ge ((coordinate_supNorm_le_momentumEuclideanNorm x).trans hmem.2)) _
  have hmem (b : Box) (k : Mode) : momentumGridPoint (h b) k ∈ momentumAnnulus r R ↔ k ∈ A b :=
    (mem_annulusModes b.side r R k).symm
  have hout (b : Box) (k : Mode) (hk : k ∉ A b) : f (momentumGridPoint (h b) k) = 0 :=
    indicator_of_notMem (fun hx ↦ hk ((hmem b k).1 hx)) _
  have hsum (b : Box) : (∑ k ∈ A b, f (momentumGridPoint (h b) k)) =
      idealAnnulusMeanCount b.side β m r R := by
    apply Finset.sum_congr rfl
    intro k hk
    exact indicator_of_mem ((hmem b k).2 hk) _
  have hlim := (tendsto_momentumGrid_sum_integral hpos ht hbound hsup hcont A hout).div_const
    ((2 * Real.pi) ^ 3)
  rw [show (∫ x, f x) = ∫ x in momentumAnnulus r R, boseOccupation (continuumIdealGap β m x)
    from integral_indicator (isClosed_momentumAnnulus r R).measurableSet] at hlim
  refine hlim.congr' (Eventually.of_forall (fun b ↦ ?_))
  change (h b ^ 3 * ∑ k ∈ A b, f (momentumGridPoint (h b) k)) / (2 * Real.pi) ^ 3 =
    idealAnnulusMeanCount b.side β m r R / b.side.val ^ 3
  rw [hsum]
  dsimp only [h]
  field_simp [b.side.property.ne', Real.pi_ne_zero]

end
end BoseEinstein
