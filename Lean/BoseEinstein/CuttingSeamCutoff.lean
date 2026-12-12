import BoseEinstein.CuttingCollarVolume
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth cutoff for the periodic seam

The transition vanishes in a neighborhood of the boundary, is one in
the inner cube, and has derivative bounded by an inverse collar width.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem exists_smoothTransition_deriv_bound :
    ∃ K > (0 : ℝ), ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ K := by
  have hC : Continuous (fun x ↦ |deriv Real.smoothTransition x|) :=
    continuous_abs.comp (Real.smoothTransition.contDiff.continuous_deriv (by simp : 1 ≤ smoothOrder))
  obtain ⟨y, _, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    hC.continuousOn
  let K := |deriv Real.smoothTransition y| + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hMax hx).trans (le_add_of_nonneg_right zero_le_one)
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · have hd : HasDerivAt Real.smoothTransition 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hx] with u hu
      exact Real.smoothTransition.zero_of_nonpos hu.le
    rw [hd.deriv, abs_zero]
    exact hK.le
  · have hd : HasDerivAt Real.smoothTransition 0 x := by
      refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with u hu
      exact Real.smoothTransition.one_of_one_le hu.le
    rw [hd.deriv, abs_zero]
    exact hK.le

/-- The one-dimensional factor of the interior seam cutoff. -/
def cuttingInteriorFactor (L w x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x / w - 1) * Real.smoothTransition (2 * (L - x) / w - 1)

theorem cuttingInteriorFactor_mem_Icc (L w x : ℝ) :
    cuttingInteriorFactor L w x ∈ Icc 0 1 := by
  unfold cuttingInteriorFactor
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

theorem cuttingInteriorFactor_eq_zero {L w x : ℝ} (hw : 0 < w)
    (hx : x ≤ w / 2 ∨ L - w / 2 ≤ x) : cuttingInteriorFactor L w x = 0 := by
  unfold cuttingInteriorFactor
  rcases hx with hx | hx
  · have h : 2 * x / w - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hw).mpr (by linarith))
    rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]
  · have h : 2 * (L - x) / w - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hw).mpr (by linarith))
    rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]

theorem cuttingInteriorFactor_eq_one {L w x : ℝ} (hw : 0 < w) (h₀ : w ≤ x) (h₁ : x ≤ L - w) :
    cuttingInteriorFactor L w x = 1 := by
  have hx₀ : 1 ≤ 2 * x / w - 1 := by
    apply (le_sub_iff_add_le).mpr
    apply (le_div_iff₀ hw).mpr
    linarith
  have hx₁ : 1 ≤ 2 * (L - x) / w - 1 := by
    apply (le_sub_iff_add_le).mpr
    apply (le_div_iff₀ hw).mpr
    linarith
  simp only [cuttingInteriorFactor, Real.smoothTransition.one_of_one_le hx₀,
    Real.smoothTransition.one_of_one_le hx₁, one_mul]

theorem contDiff_cuttingInteriorFactor (L w : ℝ) :
    ContDiff ℝ smoothOrder (cuttingInteriorFactor L w) := by
  unfold cuttingInteriorFactor
  apply ContDiff.mul (Real.smoothTransition.contDiff.comp _) (Real.smoothTransition.contDiff.comp _) <;> fun_prop

theorem exists_cuttingInteriorFactor_deriv_bound :
    ∃ C > (0 : ℝ), ∀ (L : ℝ) {w : ℝ}, 0 < w →
      ∀ x, |deriv (cuttingInteriorFactor L w) x| ≤ C / w := by
  obtain ⟨K, hK, hD⟩ := exists_smoothTransition_deriv_bound
  refine ⟨4 * K, by positivity, fun L w hw x ↦ ?_⟩
  let f := Real.smoothTransition
  let a (x : ℝ) := 2 * x / w - 1
  let b (x : ℝ) := 2 * (L - x) / w - 1
  have hf : Differentiable ℝ f := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  have ha : HasDerivAt a (2 / w) x := by
    simpa only [a, id_eq, mul_one] using
      (((hasDerivAt_id x).const_mul (2 : ℝ)).div_const w).sub_const 1
  have hb : HasDerivAt b (-(2 / w)) x := by
    simpa only [b, Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one, neg_div] using
      (((((hasDerivAt_const x L).sub (hasDerivAt_id x)).const_mul (2 : ℝ))).div_const w).sub_const 1
  have hA : HasDerivAt (f ∘ a) (deriv f (a x) * (2 / w)) x :=
    ((hf (a x)).hasDerivAt.comp x ha)
  have hB : HasDerivAt (f ∘ b) (deriv f (b x) * (-(2 / w))) x :=
    ((hf (b x)).hasDerivAt.comp x hb)
  have hEq : deriv (cuttingInteriorFactor L w) x =
      deriv f (a x) * (2 / w) * f (b x) + f (a x) * (deriv f (b x) * -(2 / w)) := (hA.mul hB).deriv
  have hd : 0 ≤ 2 / w := div_nonneg (by norm_num) hw.le
  have hn (y : ℝ) : 0 ≤ f y := Real.smoothTransition.nonneg y
  have hF (y : ℝ) : f y ≤ 1 := Real.smoothTransition.le_one y
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg (hn (b x)), abs_mul, abs_mul, abs_neg,
    abs_of_nonneg hd, abs_of_nonneg (hn (a x))]
  calc
    _ ≤ K * (2 / w) * 1 + 1 * (K * (2 / w)) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (hD _) hd) (hF _) (hn _)
          (mul_nonneg hK.le hd))
        (mul_le_mul (hF _) (mul_le_mul_of_nonneg_right (hD _) hd) (mul_nonneg (abs_nonneg _) hd) zero_le_one)
    _ = _ := by ring

/-- The angle used for the sine and cosine split in a three-dimensional cell. -/
def cuttingSeamAngle (L : SideLength) (w : ℝ) (X : Torus L) : ℝ :=
  (Real.pi / 2) * ∏ j : Fin 3, cuttingInteriorFactor L.val w (liftedCoordinate L (X j))

theorem continuous_cuttingSeamAngle (L : SideLength) {w : ℝ} (hw : 0 < w) :
    Continuous (cuttingSeamAngle L w) := by
  let f := cuttingInteriorFactor L.val w
  have hZ : f 0 = f L.val :=
    (cuttingInteriorFactor_eq_zero hw (Or.inl (by linarith))).trans
      (cuttingInteriorFactor_eq_zero hw (Or.inr (by linarith))).symm
  have hC : Continuous (AddCircle.liftIco L.val 0 f) :=
    AddCircle.liftIco_zero_continuous hZ (contDiff_cuttingInteriorFactor L.val w).continuous.continuousOn
  have h (j : Fin 3) : Continuous (fun X : Torus L ↦ f (liftedCoordinate L (X j))) :=
    hC.comp (continuous_apply j)
  unfold cuttingSeamAngle
  exact continuous_const.mul (continuous_finsetProd _ (fun j _ ↦ h j))

/-- The cosine output has support inside the seam collar. -/
theorem cuttingSeamAngle_cos_eq_zero_off_collar (L : SideLength) {w : ℝ} (hw : 0 < w)
    (X : Torus L) (hX : X ∉ cuttingSeamCollar L w) :
    Real.cos (cuttingSeamAngle L w X) = 0 := by
  have h (j : Fin 3) : w ≤ liftedCoordinate L (X j) ∧ liftedCoordinate L (X j) ≤ L.val - w := by
    let x := liftedCoordinate L (X j)
    have hx := liftedCoordinate_mem_Ico L (X j)
    have hProj : (x : AddCircle L.val) = X j := AddCircle.coe_equivIco
    have hNeg : ((x - L.val : ℝ) : AddCircle L.val) = X j := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, hProj, sub_zero]
    have hNorm : w < ‖X j‖ := by
      apply lt_of_not_ge
      intro hN
      apply hX
      exact mem_iUnion.mpr ⟨j, by
        change dist (X j) 0 ≤ w
        rwa [dist_zero_right]⟩
    have hA : ‖X j‖ ≤ |x| := by
      rw [← hProj, ← Real.norm_eq_abs]
      exact QuotientAddGroup.norm_mk_le_norm
    have hB : ‖X j‖ ≤ |x - L.val| := by
      rw [← hNeg, ← Real.norm_eq_abs]
      exact QuotientAddGroup.norm_mk_le_norm
    rw [abs_of_nonneg hx.1] at hA
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2.le), neg_sub] at hB
    exact ⟨(hNorm.trans_le hA).le, by linarith [hNorm.trans_le hB]⟩
  unfold cuttingSeamAngle
  rw [Finset.prod_eq_one (fun j _ ↦ cuttingInteriorFactor_eq_one hw (h j).1 (h j).2), mul_one,
    Real.cos_pi_div_two]

end
end BoseEinstein
