import BoseEinstein.ColdCutProbeGradient

/-!
# Energy of the cold time-cut multiplier on hard-sphere eigenforms

The hard-sphere weak eigenform identity cancels the mixed derivative terms.
What remains is bounded by the squared-probe occupation in the localized
wave, with no dependence on the normalization of the initial eigenvector.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem coldCutFieldSum_mem_Icc (b : Box) {η : Torus b.side → ℝ}
    (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) (X : Configuration b) :
    cutFieldSum b (fun x ↦ η x ^ 2) X ∈ Icc (0 : ℝ) b.particles := by
  refine ⟨Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _), ?_⟩
  calc
    _ ≤ ∑ _i : Fin b.particles, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ ↦ pow_le_one₀ (hη (X i)).1 (hη (X i)).2)
    _ = _ := by simp

theorem coldCutMultiplier_memLp (b : Box) {η : Torus b.side → ℝ} (hm : Measurable η)
    {z : ℝ} (hz : 0 ≤ z) :
    MemLp (fun X ↦ (cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) X : ℂ)) ∞ volume := by
  have h := cutFieldMultiplier_memLp b (ψ := fun x ↦ -(η x ^ 2)) (hm.pow_const 2).neg
    (C := 0) (fun _ ↦ neg_nonpos.mpr (sq_nonneg _)) hz
  have heq (X : Configuration b) : cutFieldMultiplier b (fun x ↦ -η x ^ 2) z X =
      cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) X := by
    unfold cutFieldMultiplier cutFieldSum
    rw [Finset.sum_neg_distrib, mul_neg, neg_mul]
  simpa only [heq] using h

private theorem measurable_coldProbePartial {L : SideLength} {η : Torus L → ℝ}
    (hη : ContDiff ℝ smoothOrder (coldProbeLift L η)) (j : Fin 3) :
    Measurable (coldProbePartial L η j) := by
  have hC := (hη.continuous_fderiv (by simp)).clm_apply (g := fun _ ↦ Pi.single j 1) continuous_const
  apply hC.measurable.comp
  refine Measurable.of_eval fun k ↦ ?_
  exact (measurable_liftedCoordinate L).comp (measurable_pi_apply k)

private theorem measurable_coldCutPartial (b : Box) {η : Torus b.side → ℝ}
    (hm : Measurable η) (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
    (z : ℝ) (p : Direction b) : Measurable (coldCutPartial b η z p) :=
  (((hm.comp (measurable_pi_apply p.1)).const_mul (-z)).mul
    ((measurable_coldProbePartial hη p.2).comp (measurable_pi_apply p.1))).mul
      ((((measurable_cutFieldSum b (hm.pow_const 2)).const_mul (-z)).div_const 2).exp)

private theorem coldCutPartial_sq_le (b : Box) {η : Torus b.side → ℝ}
    (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K)
    {z : ℝ} (hz : 0 ≤ z) (p : Direction b) (X : Configuration b) :
    coldCutPartial b η z p X ^ 2 ≤ (z ^ 2 * K) * b.particles := by
  have hS := coldCutFieldSum_mem_Icc b hη X
  have hC₀ : 0 ≤ cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) X := (Real.exp_pos _).le
  have hC₁ : cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) X ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hS.1) (by norm_num)
  calc
    _ ≤ ∑ q, coldCutPartial b η z q X ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
    _ ≤ (z ^ 2 * K) * cutFieldSum b (fun x ↦ η x ^ 2) X *
        cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) X ^ 2 := sum_coldCutPartial_sq_le b η hK z X
    _ ≤ (z ^ 2 * K) * cutFieldSum b (fun x ↦ η x ^ 2) X :=
      mul_le_of_le_one_right (mul_nonneg (mul_nonneg (sq_nonneg _) hK₀) hS.1) (pow_le_one₀ hC₀ hC₁)
    _ ≤ _ := mul_le_mul_of_nonneg_left hS.2 (mul_nonneg (sq_nonneg _) hK₀)

theorem coldCutPartial_memLp (b : Box) {η : Torus b.side → ℝ} (hm : Measurable η)
    (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
    (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K)
    {z : ℝ} (hz : 0 ≤ z) (p : Direction b) :
    MemLp (fun X ↦ (coldCutPartial b η z p X : ℂ)) ∞ volume := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
    (measurable_coldCutPartial b hm hη z p)).aestronglyMeasurable
    (Real.sqrt ((z ^ 2 * K) * b.particles)) (Eventually.of_forall fun X ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
  rw [sq_abs]
  exact coldCutPartial_sq_le b hrange hK₀ hK hz p X

/-- The squared-probe multiplier has the cold-regime kinetic cost in the
hard-sphere canonical eigenbasis. -/
theorem quadraticEnergy_hardSphere_coldCut_le (b : Box) (a : {a : ℝ // 0 < a})
    (i : HardSphereEigenIndex b a) {η : Torus b.side → ℝ} (hm : Measurable η)
    (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
    (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) {z : ℝ} (hz : 0 ≤ z) :
    let u := hilbertJetEquiv b (hardSphereEigenform b a i).val
    let U := multiplyFormJet b (cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z))
      (coldCutMultiplier_memLp b hm hz) (coldCutPartial b η z)
      (coldCutPartial_memLp b hm hη hrange hK₀ hK hz) u
    quadraticEnergy b (.hardSphere a) U ≤ hardSphereEigenenergy b a i * ‖U.1‖ ^ 2 +
      (z ^ 2 * K) * ∫ X, cutFieldSum b (fun x ↦ η x ^ 2) X * ‖U.1 X‖ ^ 2 := by
  intro u U
  let c := cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z)
  let S := cutFieldSum b (fun x ↦ η x ^ 2)
  let d := coldCutPartial b η z
  let hc := coldCutMultiplier_memLp b hm hz
  let hd := coldCutPartial_memLp b hm hη hrange hK₀ hK hz
  have hSym (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      c (relabelConfiguration b σ X) = c X := by
    simp only [c, cutFieldMultiplier, cutFieldSum_relabel]
  rw [hardSphereEigenform_smoothCutoff_energy_eq b a i c hc d hd
    (contDiff_coldCutMultiplier b hη z) (coordinateDerivative_coldCutMultiplier b hη z) hSym]
  apply add_le_add_right
  simp_rw [norm_sq_boundedRealMultiplication_eq_integral]
  have hI (p : Direction b) : Integrable (fun X ↦ d p X ^ 2 * ‖u.1 X‖ ^ 2) :=
    integrable_weighted_norm_sq _ ((measurable_coldCutPartial b hm hη z p).pow_const 2)
      (fun _ ↦ sq_nonneg _) (coldCutPartial_sq_le b hrange hK₀ hK hz p) _
  rw [← integral_finsetSum _ (fun p _ ↦ hI p), ← integral_const_mul]
  have hR : Integrable (fun X ↦ S X * ‖U.1 X‖ ^ 2) :=
    integrable_weighted_norm_sq _ (measurable_cutFieldSum b (hm.pow_const 2))
      (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).1)
      (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).2) _
  refine integral_mono_ae (integrable_finsetSum _ (fun p _ ↦ hI p)) (hR.const_mul _) ?_
  have hUae : U.1 =ᵐ[volume] (fun X ↦ (c X : ℂ) * u.1 X) :=
    boundedRealMultiplication_ae c hc u.1
  filter_upwards [hUae] with X hX
  simp only [← Finset.sum_mul, hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ((z ^ 2 * K) * S X * c X ^ 2) * ‖u.1 X‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (sum_coldCutPartial_sq_le b η hK z X) (sq_nonneg _)
    _ = _ := by ring

end
end BoseEinstein
