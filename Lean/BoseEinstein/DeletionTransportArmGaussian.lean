import BoseEinstein.SparseFieldSmoothingGaussian

/-! # Gaussian bounds at the retained arm scale -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere
open scoped ENNReal NNReal

noncomputable section

/-- The contribution of a single lifted displacement to the free
three-dimensional kernel. -/
def deletionArmDirectGaussian (t : ℝ) (z : Fin 3 → ℝ) : ℝ≥0∞ :=
  ∏ j, gaussianPDF 0 (2 * t).toNNReal (z j)

theorem deletionArmDirectGaussian_eq {t : ℝ} (ht : 0 < t) (z : Fin 3 → ℝ) :
    deletionArmDirectGaussian t z = ENNReal.ofReal
      ((Real.sqrt (4 * Real.pi * t))⁻¹ ^ 3 * Real.exp (-(∑ i, z i ^ 2) / (4 * t))) := by
  unfold deletionArmDirectGaussian
  have hCoord (j : Fin 3) : gaussianPDF 0 (2 * t).toNNReal (z j) =
      ENNReal.ofReal ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(z j) ^ 2 / (4 * t))) := by
    change ENNReal.ofReal (gaussianPDFReal 0 (2 * t).toNNReal (z j)) = _
    rw [gaussianPDFReal_eq_euclideanHeatDensity ht.le]
    rfl
  simp_rw [hCoord]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ mul_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- The free kernel dominates the contribution from any one lift. -/
theorem deletionArmDirectGaussian_le_freeTorusHeatKernel_of_lift (L : SideLength) (t : ℝ)
    (a x : Torus L) (z : Fin 3 → ℝ) (hz : ∀ j, (z j : AddCircle L.val) = x j - a j) :
    deletionArmDirectGaussian t z ≤ freeTorusHeatKernel L t a x := by
  unfold deletionArmDirectGaussian freeTorusHeatKernel
  apply Finset.prod_le_prod
  intro j _
  rw [← hz, wrappedGaussianPDF_coe]
  simpa only [Int.cast_zero, zero_mul, add_zero] using
    (ENNReal.le_tsum (f := fun n : ℤ ↦
      gaussianPDF 0 (2 * t).toNNReal (z j + (n : ℝ) * L.val)) 0)

/-- The free kernel dominates its centered lift, whose squared norm is
the square of the physical distance on the torus. -/
theorem exists_deletionArmDirectGaussian_lift_le (L : SideLength) (t : ℝ) (a x : Torus L) :
    ∃ z : Fin 3 → ℝ, (∀ j, (z j : AddCircle L.val) = x j - a j) ∧
      (∑ j, z j ^ 2) = (torusDistance L a x) ^ 2 ∧
      deletionArmDirectGaussian t z ≤ freeTorusHeatKernel L t a x := by
  let z (j : Fin 3) := ((AddCircle.equivIoc L.val (-L.val / 2)) (x j - a j)).val
  have hProj (j : Fin 3) : (z j : AddCircle L.val) = x j - a j :=
    (AddCircle.equivIoc L.val (-L.val / 2)).symm_apply_apply (x j - a j)
  have hAbs (j : Fin 3) : |z j| ≤ L.val / 2 := by
    have h := ((AddCircle.equivIoc L.val (-L.val / 2)) (x j - a j)).property
    change -L.val / 2 < z j ∧ z j ≤ -L.val / 2 + L.val at h
    exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  refine ⟨z, hProj, ?_, ?_⟩
  · rw [torusDistance, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
    apply Finset.sum_congr rfl
    intro j _
    have hNorm : ‖(z j : AddCircle L.val)‖ = |z j| :=
      (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
        (by simpa only [abs_of_pos L.property] using hAbs j)
    rw [dist_comm, dist_eq_norm, ← hProj, hNorm, sq_abs]
  · exact deletionArmDirectGaussian_le_freeTorusHeatKernel_of_lift L t a x z hProj

/-- The direct Gaussian is bounded below by a constant times the inverse
cell volume on all displacements of length at most four widths. -/
theorem deletionArmDirectGaussian_lower {t r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hLo : a * r ^ 2 ≤ t) (hHi : t ≤ b * r ^ 2)
    (z : Fin 3 → ℝ) (hz : (∑ j, z j ^ 2) ≤ (4 * r) ^ 2) :
    ENNReal.ofReal (((Real.sqrt (4 * Real.pi * b))⁻¹ ^ 3 * Real.exp (-(4 / a))) / r ^ 3) ≤
      deletionArmDirectGaussian t z := by
  have ht : 0 < t := (mul_pos ha (pow_pos hr _)).trans_le hLo
  have hE : -(4 / a) ≤ -(∑ j, z j ^ 2) / (4 * t) := by
    have hBase : a * (∑ j, z j ^ 2) ≤ 16 * t := by
      nlinarith only [mul_le_mul_of_nonneg_left hz ha.le, hLo]
    rw [← neg_div]
    exact (div_le_div_iff₀ ha (by positivity : 0 < 4 * t)).2 (by nlinarith only [hBase])
  have hRoot : Real.sqrt (4 * Real.pi * t) ≤ Real.sqrt (4 * Real.pi * b) * r := by
    rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * b)]
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_le_mul_of_nonneg_left hHi (by positivity : 0 ≤ 4 * Real.pi)]
  have hPref : ((Real.sqrt (4 * Real.pi * b))⁻¹ ^ 3) / r ^ 3 ≤
      (Real.sqrt (4 * Real.pi * t))⁻¹ ^ 3 := by
    have hInv := inv_anti₀ (Real.sqrt_pos.2 (by positivity : 0 < 4 * Real.pi * t)) hRoot
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (Real.sqrt (4 * Real.pi * b) * r)⁻¹) hInv 3
    simpa only [mul_inv_rev, mul_pow, inv_pow, div_eq_mul_inv, mul_comm] using hp
  rw [deletionArmDirectGaussian_eq ht]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (((Real.sqrt (4 * Real.pi * b))⁻¹ ^ 3) / r ^ 3) * Real.exp (-(4 / a)) := by ring
    _ ≤ _ := mul_le_mul hPref (Real.exp_le_exp.mpr hE) (Real.exp_nonneg _) (by positivity)

/-- The free torus kernel is bounded above by the inverse cell volume
when the heat time is bounded below by a constant times the squared width. -/
theorem exists_deletionArmFreeKernel_upper {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : SideLength) {r t : ℝ}, 0 < r →
      a * r ^ 2 ≤ t → t ≤ L.val ^ 2 → ∀ x y : Torus L,
        freeTorusHeatKernel L t x y ≤ ENNReal.ofReal (C / r ^ 3) := by
  obtain ⟨C, hC, hKernel⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  refine ⟨(C + 1) / (Real.sqrt a) ^ 3, by positivity, ?_⟩
  intro L r t hr hLo hHi x y
  have ht : 0 < t := (mul_pos ha (pow_pos hr _)).trans_le hLo
  have hRoot : Real.sqrt a * r ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul ha.le]
    exact Real.sqrt_le_sqrt hLo
  have hDen : (Real.sqrt a) ^ 3 * r ^ 3 ≤ (Real.sqrt t) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hRoot 3
  refine (hKernel L ht hHi x y).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ C / (Real.sqrt t) ^ 3 := mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    _ ≤ C / ((Real.sqrt a) ^ 3 * r ^ 3) :=
      div_le_div_of_nonneg_left hC (by positivity) hDen
    _ ≤ (C + 1) / ((Real.sqrt a) ^ 3 * r ^ 3) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [div_div]

/-- A uniform positive fraction of the direct Gaussian and domination by
the free torus heat kernel give the common density constants for the
retained arms. The lower estimate is required on allowed positions only. -/
theorem exists_deletionArmKernel_scale_bounds {a b η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hη : 0 < η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (L : SideLength) {r t : ℝ}, 0 < r → a * r ^ 2 ≤ t → t ≤ b * r ^ 2 → t ≤ L.val ^ 2 →
      ∀ (anchor : Torus L) (allowed : Set (Torus L)) (k : Torus L → ℝ≥0∞),
        (∀ x, k x ≤ freeTorusHeatKernel L t anchor x) →
        (∀ x ∈ allowed, torusDistance L anchor x ≤ 4 * r →
          ∃ z : Fin 3 → ℝ, (∑ j, z j ^ 2) ≤ (torusDistance L anchor x) ^ 2 ∧
            ENNReal.ofReal η * deletionArmDirectGaussian t z ≤ k x) →
        (∀ x, k x ≤ ENNReal.ofReal (C / r ^ 3)) ∧
          (∀ x ∈ allowed, torusDistance L anchor x ≤ 4 * r → ENNReal.ofReal (c / r ^ 3) ≤ k x) := by
  obtain ⟨C, hC, hUpper⟩ := exists_deletionArmFreeKernel_upper ha
  let c₀ := (Real.sqrt (4 * Real.pi * b))⁻¹ ^ 3 * Real.exp (-(4 / a))
  refine ⟨η * c₀, C, mul_pos hη (by dsimp [c₀]; positivity), hC, ?_⟩
  intro L r t hr hLo hHi hSize anchor allowed k hU hL
  refine ⟨fun x ↦ (hU x).trans (hUpper L hr hLo hSize anchor x), ?_⟩
  intro x hx hDist
  obtain ⟨z, hz, hFrac⟩ := hL x hx hDist
  have hDist₀ : 0 ≤ torusDistance L anchor x := Real.sqrt_nonneg _
  have hZ := hz.trans (pow_le_pow_left₀ hDist₀ hDist 2)
  have hDirect : ENNReal.ofReal (c₀ / r ^ 3) ≤ deletionArmDirectGaussian t z :=
    deletionArmDirectGaussian_lower hr ha hb hLo hHi z hZ
  rw [mul_div_assoc, ENNReal.ofReal_mul hη.le]
  calc
    _ ≤ ENNReal.ofReal η * deletionArmDirectGaussian t z := by gcongr
    _ ≤ _ := hFrac

end
end BoseEinstein
