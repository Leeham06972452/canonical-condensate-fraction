import BoseEinstein.IdealAnnulusPeriodicCell
import BoseEinstein.CuttingSeamCutoff
import BoseEinstein.HardSphereVacancyInsertion

/-!
# Smooth one-particle vacancy cutoff

The transition is applied to the squared distance in the cube centered
on the site. Its complementary bump is compactly supported inside that
cube, so the periodic extension is smooth.
-/

namespace BoseEinstein

open Set
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private def vacancyTransitionArgument (a s : ℝ) : ℝ :=
  (s - (9 * a / 4) ^ 2) / ((3 * a) ^ 2 - (9 * a / 4) ^ 2)

private theorem vacancyTransitionDenom_pos {a : ℝ} (ha : 0 < a) :
    0 < (3 * a) ^ 2 - (9 * a / 4) ^ 2 := by
  nlinarith [sq_pos_of_pos ha]

/-- The single-coordinate wave used to cut a hole around a site.
The argument of the transition depends on the squared periodic distance. -/
def torusVacancyCutoff (L : SideLength) (a : ℝ) (z x : Torus L) : ℝ :=
  Real.smoothTransition (vacancyTransitionArgument a (torusDistance L x z ^ 2))

theorem continuous_torusVacancyCutoff (L : SideLength) (a : ℝ) (z : Torus L) :
    Continuous (torusVacancyCutoff L a z) := by
  unfold torusVacancyCutoff vacancyTransitionArgument
  have hArg : Continuous (fun x : Torus L ↦ (torusDistance L x z ^ 2 - (9 * a / 4) ^ 2) /
      ((3 * a) ^ 2 - (9 * a / 4) ^ 2)) :=
    (((continuous_torusDistance_right L z).pow 2).sub continuous_const).div_const _
  exact Real.smoothTransition.continuous.comp hArg

theorem torusVacancyCutoff_mem_Icc (L : SideLength) (a : ℝ) (z x : Torus L) :
    torusVacancyCutoff L a z x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem torusVacancyCutoff_eq_zero (L : SideLength) {a : ℝ} (ha : 0 < a) {z x : Torus L}
    (h : torusDistance L x z ≤ 9 * a / 4) : torusVacancyCutoff L a z x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)) (vacancyTransitionDenom_pos ha).le

theorem torusVacancyCutoff_eq_one (L : SideLength) {a : ℝ} (ha : 0 < a) {z x : Torus L}
    (h : 3 * a ≤ torusDistance L x z) : torusVacancyCutoff L a z x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (vacancyTransitionDenom_pos ha)).mpr
  rw [one_mul]
  exact sub_le_sub_right (pow_le_pow_left₀ (by positivity) h 2) _

private def vacancyCenter (L : SideLength) : Torus L := fun _ ↦ ((L.val / 2 : ℝ) : AddCircle L.val)

private def vacancyChartRadiusSq (L : SideLength) (X : LiftedConfiguration ⟨1, L⟩) : ℝ :=
  ∑ j : Fin 3, (X 0 j - L.val / 2) ^ 2

private theorem continuous_vacancyChartRadiusSq (L : SideLength) :
    Continuous (vacancyChartRadiusSq L) := by
  unfold vacancyChartRadiusSq
  fun_prop

private theorem vacancyChartRadiusSq_lift (L : SideLength) (X : Configuration ⟨1, L⟩) :
    vacancyChartRadiusSq L (liftConfiguration ⟨1, L⟩ X) = torusDistance L (X 0) (vacancyCenter L) ^ 2 := by
  rw [torusDistance, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro j _
  let u := liftedCoordinate L (X 0 j)
  have hu := liftedCoordinate_mem_Ico L (X 0 j)
  change 0 ≤ u ∧ u < L.val at hu
  have hproj : (u : AddCircle L.val) = X 0 j := congrFun (congrFun (project_liftConfiguration ⟨1, L⟩ X) 0) j
  have hNorm : ‖((u - L.val / 2 : ℝ) : AddCircle L.val)‖ = |u - L.val / 2| :=
    (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').2
      (by rw [abs_of_pos L.property]; exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  change (u - L.val / 2) ^ 2 = dist (X 0 j) ((L.val / 2 : ℝ) : AddCircle L.val) ^ 2
  rw [dist_eq_norm, ← hproj, ← AddCircle.coe_sub, hNorm, sq_abs]

private def vacancyComplementBump (L : SideLength) (a : ℝ) (X : LiftedConfiguration ⟨1, L⟩) : ℂ :=
  (1 - Real.smoothTransition (vacancyTransitionArgument a (vacancyChartRadiusSq L X)) : ℝ)

private theorem contDiff_vacancyComplementBump (L : SideLength) (a : ℝ) :
    ContDiff ℝ smoothOrder (vacancyComplementBump L a) := by
  have h : ContDiff ℝ smoothOrder (fun X ↦ vacancyTransitionArgument a (vacancyChartRadiusSq L X)) := by
    unfold vacancyTransitionArgument vacancyChartRadiusSq
    fun_prop
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (Real.smoothTransition.contDiff.comp h))

private theorem tsupport_vacancyComplementBump_subset (L : SideLength) {a : ℝ} (ha : 0 < a) :
    tsupport (vacancyComplementBump L a) ⊆ {X | vacancyChartRadiusSq L X ≤ (3 * a) ^ 2} := by
  refine closure_minimal ?_ (isClosed_le (continuous_vacancyChartRadiusSq L) continuous_const)
  intro X hX
  change vacancyChartRadiusSq L X ≤ (3 * a) ^ 2
  apply le_of_not_gt
  intro h
  have hs : 1 ≤ vacancyTransitionArgument a (vacancyChartRadiusSq L X) := by
    apply (le_div_iff₀ (vacancyTransitionDenom_pos ha)).mpr
    linarith
  apply hX
  simp only [vacancyComplementBump, Real.smoothTransition.one_of_one_le hs, sub_self, Complex.ofReal_zero]

private theorem vacancyChartRadiusSq_le_coordinate_dist {L : SideLength} {a : ℝ} (ha : 0 < a)
    (X : LiftedConfiguration ⟨1, L⟩) (hX : vacancyChartRadiusSq L X ≤ (3 * a) ^ 2)
    (i : Fin 1) (j : Fin 3) : |X i j - L.val / 2| ≤ 3 * a := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have h := Finset.single_le_sum (f := fun k : Fin 3 ↦ (X 0 k - L.val / 2) ^ 2)
    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  change (X 0 j - L.val / 2) ^ 2 ≤ vacancyChartRadiusSq L X at h
  have : |X 0 j - L.val / 2| ^ 2 ≤ (3 * a) ^ 2 := by rw [sq_abs]; exact h.trans hX
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this

private theorem hasCompactSupport_vacancyComplementBump (L : SideLength) {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (vacancyComplementBump L a) := by
  let K : Set (LiftedConfiguration ⟨1, L⟩) := univ.pi (fun _ ↦ univ.pi (fun _ ↦ Icc (L.val / 2 - 3 * a) (L.val / 2 + 3 * a)))
  have hK : IsCompact K := isCompact_univ_pi (fun _ ↦ isCompact_univ_pi (fun _ ↦ isCompact_Icc))
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  intro X hX
  have h := tsupport_vacancyComplementBump_subset L ha hX
  change vacancyChartRadiusSq L X ≤ (3 * a) ^ 2 at h
  simp only [K, mem_univ_pi, mem_Icc]
  intro i j
  have hn := abs_le.mp (vacancyChartRadiusSq_le_coordinate_dist ha X h i j)
  exact ⟨by linarith [hn.1], by linarith [hn.2]⟩

private theorem tsupport_vacancyComplementBump_subset_interior (L : SideLength) {a : ℝ} (ha : 0 < a)
    (hL : 6 * a < L.val) :
    tsupport (vacancyComplementBump L a) ⊆ fundamentalConfigurationInterior ⟨1, L⟩ := by
  intro X hX i j
  have h := tsupport_vacancyComplementBump_subset L ha hX
  have hn := abs_le.mp (vacancyChartRadiusSq_le_coordinate_dist ha X h i j)
  exact ⟨by linarith [hn.1], by linarith [hn.2]⟩

private theorem extend_vacancyComplementBump (L : SideLength) (a : ℝ) (X : Configuration ⟨1, L⟩) :
    extendConfigurationCellWave ⟨1, L⟩ (vacancyComplementBump L a) X =
      1 - (torusVacancyCutoff L a (vacancyCenter L) (X 0) : ℂ) := by
  unfold extendConfigurationCellWave vacancyComplementBump torusVacancyCutoff
  rw [Function.comp_apply, vacancyChartRadiusSq_lift, Complex.ofReal_sub, Complex.ofReal_one]

private theorem torusDistance_translate_vacancyCenter (L : SideLength) (z x : Torus L) :
    torusDistance L (x - z + vacancyCenter L) (vacancyCenter L) = torusDistance L x z := by
  unfold torusDistance
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change dist ((x j - z j) + vacancyCenter L j) (vacancyCenter L j) ^ 2 = dist (x j) (z j) ^ 2
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_right]

/-- The one-body vacancy cutoff is smooth in every periodic coordinate chart. -/
theorem contDiff_torusVacancyCutoff_lift (L : SideLength) {a : ℝ} (ha : 0 < a)
    (hL : 6 * a < L.val) (z : Torus L) :
    ContDiff ℝ smoothOrder (fun x : Fin 3 → ℝ ↦
      (torusVacancyCutoff L a z (fun j ↦ (x j : AddCircle L.val)) : ℂ)) := by
  let b : Box := ⟨1, L⟩
  let A (x : Fin 3 → ℝ) : LiftedConfiguration b := fun _ j ↦ x j - liftedCoordinate L (z j) + L.val / 2
  have hA : ContDiff ℝ smoothOrder A := by
    dsimp only [A]
    fun_prop
  have hF := (contDiff_extendConfigurationCellWave b (contDiff_vacancyComplementBump L a)
    (hasCompactSupport_vacancyComplementBump L ha) (tsupport_vacancyComplementBump_subset_interior L ha hL)).comp hA
  have hEq : (fun x ↦ 1 - extendConfigurationCellWave b (vacancyComplementBump L a) (projectConfiguration b (A x))) =
      fun x ↦ (torusVacancyCutoff L a z (fun j ↦ (x j : AddCircle L.val)) : ℂ) := by
    funext x
    rw [extend_vacancyComplementBump, sub_sub_cancel]
    have hproj : projectConfiguration b (A x) 0 = (fun j ↦ (x j : AddCircle L.val)) - z + vacancyCenter L := by
      funext j
      have hz : (liftedCoordinate L (z j) : AddCircle L.val) = z j := by
        simpa only [b, liftConfiguration, projectConfiguration] using
          congrFun (congrFun (project_liftConfiguration ⟨1, L⟩ (fun _ ↦ z)) 0) j
      change ((x j - liftedCoordinate L (z j) + L.val / 2 : ℝ) : AddCircle L.val) =
        (x j : AddCircle L.val) - z j + vacancyCenter L j
      rw [AddCircle.coe_add, AddCircle.coe_sub, hz]
      rfl
    rw [hproj, torusVacancyCutoff, torusDistance_translate_vacancyCenter]
    rfl
  rw [← hEq]
  exact contDiff_const.sub hF

/-- Cartesian derivative of the vacancy cutoff at a torus point. -/
def torusVacancyPartial (L : SideLength) (a : ℝ) (z : Torus L) (j : Fin 3) (x : Torus L) : ℝ :=
  -(coordinateDerivative ⟨1, L⟩ (extendConfigurationCellWave ⟨1, L⟩ (vacancyComplementBump L a))
    (0, j) (fun _ ↦ x - z + vacancyCenter L)).re

theorem measurable_torusVacancyPartial (L : SideLength) {a : ℝ} (ha : 0 < a)
    (hL : 6 * a < L.val) (z : Torus L) (j : Fin 3) :
    Measurable (torusVacancyPartial L a z j) := by
  let b : Box := ⟨1, L⟩
  let E := extendConfigurationCellWave b (vacancyComplementBump L a)
  have hE := contDiff_extendConfigurationCellWave b (contDiff_vacancyComplementBump L a)
    (hasCompactSupport_vacancyComplementBump L ha) (tsupport_vacancyComplementBump_subset_interior L ha hL)
  have hF : Continuous (fun Y : LiftedConfiguration b ↦
      fderiv ℝ (fun Z ↦ E (projectConfiguration b Z)) Y (Pi.single (0 : Fin 1) (Pi.single j 1))) :=
    (hE.continuous_fderiv (by simp)).clm_apply continuous_const
  have hX : Measurable (fun x : Torus L ↦ (fun _ : Fin 1 ↦ x - z + vacancyCenter L) : Torus L → Configuration b) :=
    measurable_pi_iff.mpr (fun _ ↦ (measurable_id.sub_const z).add_const (vacancyCenter L))
  exact (Complex.continuous_re.measurable.comp
    (hF.measurable.comp ((measurable_liftConfiguration b).comp hX))).neg

private theorem vacancyChartRadiusSq_line (L : SideLength) (X : LiftedConfiguration ⟨1, L⟩)
    (j : Fin 3) (t : ℝ) :
    vacancyChartRadiusSq L (X + t • (Pi.single (0 : Fin 1) (Pi.single j 1) : LiftedConfiguration ⟨1, L⟩)) =
      vacancyChartRadiusSq L X + 2 * (X 0 j - L.val / 2) * t + t ^ 2 := by
  unfold vacancyChartRadiusSq
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ← Finset.sum_erase_add _ (fun k ↦ (X 0 k - L.val / 2) ^ 2) (Finset.mem_univ j)]
  have hS : (∑ k ∈ Finset.univ.erase j,
      ((X + t • (Pi.single (0 : Fin 1) (Pi.single j 1) : LiftedConfiguration ⟨1, L⟩)) 0 k - L.val / 2) ^ 2) =
      ∑ k ∈ Finset.univ.erase j, (X 0 k - L.val / 2) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkj, smul_zero, add_zero]
  rw [hS]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  ring

set_option maxHeartbeats 850000 in
private theorem vacancyComplementBump_fderiv (L : SideLength) (a : ℝ)
    (Y : LiftedConfiguration ⟨1, L⟩) (j : Fin 3) :
    fderiv ℝ (vacancyComplementBump L a) Y (Pi.single (0 : Fin 1) (Pi.single j 1)) =
      (-(deriv Real.smoothTransition (vacancyTransitionArgument a (vacancyChartRadiusSq L Y)) *
        (2 * (Y 0 j - L.val / 2) / ((3 * a) ^ 2 - (9 * a / 4) ^ 2))) : ℝ) := by
  let e : LiftedConfiguration ⟨1, L⟩ := Pi.single (0 : Fin 1) (Pi.single j 1)
  let S := vacancyChartRadiusSq L Y
  let u := 2 * (Y 0 j - L.val / 2)
  let D := (3 * a) ^ 2 - (9 * a / 4) ^ 2
  let l (t : ℝ) := Y + t • e
  have hl : HasDerivAt l e (0 : ℝ) := by
    simpa only [l, one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add Y)
  have hl₀ : l 0 = Y := by simp only [l, zero_smul, add_zero]
  have hF := ((contDiff_vacancyComplementBump L a).differentiable (by simp) (l 0)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hS : HasDerivAt (fun t : ℝ ↦ S + u * t + t ^ 2) u 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul u).const_add S).add ((hasDerivAt_id' (0 : ℝ)).pow 2)
    change HasDerivAt (fun t : ℝ ↦ S + u * t + t ^ 2) _ 0 at h
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul, mul_one, add_zero] using h
  have hArg : HasDerivAt (fun t ↦ vacancyTransitionArgument a (vacancyChartRadiusSq L (l t))) (u / D) 0 := by
    have he : (fun t ↦ vacancyTransitionArgument a (vacancyChartRadiusSq L (l t))) =
        fun t ↦ (S + u * t + t ^ 2 - (9 * a / 4) ^ 2) / D := by
      funext t
      rw [show l t = Y + t • e from rfl, show e = Pi.single (0 : Fin 1) (Pi.single j 1) from rfl,
        vacancyChartRadiusSq_line]
      rfl
    rw [he]
    exact (hS.sub_const _).div_const _
  have hDiff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  have hT := (hDiff _).hasDerivAt.comp 0 hArg
  have hC := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hT
  have hR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hC
  have hu : HasDerivAt (vacancyComplementBump L a ∘ l)
      (-(deriv Real.smoothTransition (vacancyTransitionArgument a S) * (u / D)) : ℝ) 0 := by
    change HasDerivAt (vacancyComplementBump L a ∘ l) _ 0 at hR
    simpa only [zero_sub, Complex.ofRealCLM_apply, hl₀] using hR
  have h := hF.unique hu
  rwa [hl₀] at h

/-- A cutoff's derivative vanishes outside its site ball. -/
theorem torusVacancyPartial_eq_zero (L : SideLength) {a : ℝ} (ha : 0 < a)
    (hL : 6 * a < L.val) {z x : Torus L} (j : Fin 3) (hx : 3 * a < torusDistance L x z) :
    torusVacancyPartial L a z j x = 0 := by
  let b : Box := ⟨1, L⟩
  let X : Configuration b := fun _ ↦ x - z + vacancyCenter L
  let Y := liftConfiguration b X
  have hRad : vacancyChartRadiusSq L Y = torusDistance L x z ^ 2 := by
    rw [vacancyChartRadiusSq_lift]
    exact congrArg (· ^ 2) (torusDistance_translate_vacancyCenter L z x)
  have hY : Y ∉ tsupport (vacancyComplementBump L a) := by
    intro h
    have hS := tsupport_vacancyComplementBump_subset L ha h
    change vacancyChartRadiusSq L Y ≤ (3 * a) ^ 2 at hS
    rw [hRad] at hS
    exact (not_le_of_gt (pow_lt_pow_left₀ hx (by positivity) two_ne_zero)) hS
  unfold torusVacancyPartial
  rw [coordinateDerivative_extendConfigurationCellWave _ (hasCompactSupport_vacancyComplementBump L ha)
    (tsupport_vacancyComplementBump_subset_interior L ha hL), fderiv_of_notMem_tsupport ℝ hY]
  simp

set_option maxHeartbeats 850000 in
/-- The uniform one-body derivative bound is proportional to the inverse core radius. -/
theorem exists_torusVacancyPartial_le :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) {a : ℝ}, 0 < a → 6 * a < L.val →
      ∀ (z x : Torus L) (j : Fin 3), |torusVacancyPartial L a z j x| ≤ C / a := by
  obtain ⟨K, hK, hD⟩ := exists_smoothTransition_deriv_bound
  refine ⟨2 * K, by positivity, fun L a ha hL z x j ↦ ?_⟩
  by_cases hx : 3 * a < torusDistance L x z
  · rw [torusVacancyPartial_eq_zero L ha hL j hx, abs_zero]
    positivity
  let b : Box := ⟨1, L⟩
  let X : Configuration b := fun _ ↦ x - z + vacancyCenter L
  let Y := liftConfiguration b X
  have hS : vacancyChartRadiusSq L Y ≤ (3 * a) ^ 2 := by
    rw [vacancyChartRadiusSq_lift]
    change torusDistance L (x - z + vacancyCenter L) (vacancyCenter L) ^ 2 ≤ _
    rw [torusDistance_translate_vacancyCenter]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_gt hx) 2
  have hB := vacancyChartRadiusSq_le_coordinate_dist ha Y hS 0 j
  have hDen := vacancyTransitionDenom_pos ha
  unfold torusVacancyPartial
  rw [coordinateDerivative_extendConfigurationCellWave _ (hasCompactSupport_vacancyComplementBump L ha)
    (tsupport_vacancyComplementBump_subset_interior L ha hL), vacancyComplementBump_fderiv, Complex.ofReal_re,
    neg_neg, abs_mul, abs_div, abs_of_pos hDen, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  change |deriv Real.smoothTransition _| * (2 * |Y 0 j - L.val / 2| /
    ((3 * a) ^ 2 - (9 * a / 4) ^ 2)) ≤ 2 * K / a
  have hCoeff : (2 * |Y 0 j - L.val / 2| / ((3 * a) ^ 2 - (9 * a / 4) ^ 2)) ≤ 2 / a := by
    rw [div_le_div_iff₀ hDen ha]
    nlinarith [mul_le_mul_of_nonneg_right hB ha.le, sq_nonneg a]
  exact (mul_le_mul (hD _) hCoeff (by positivity) hK.le).trans_eq (by ring)

set_option maxHeartbeats 850000 in
/-- The torus partial differentiates the cutoff along its coordinate line. -/
theorem hasDerivAt_torusVacancyCutoff (L : SideLength) {a : ℝ} (ha : 0 < a)
    (hL : 6 * a < L.val) (z x : Torus L) (j : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ torusVacancyCutoff L a z
      (x + fun k ↦ (((t • (Pi.single j 1 : Fin 3 → ℝ)) k : ℝ) : AddCircle L.val)))
      (torusVacancyPartial L a z j x) 0 := by
  let b : Box := ⟨1, L⟩
  let X : Configuration b := fun _ ↦ x - z + vacancyCenter L
  let Y := liftConfiguration b X
  let e : LiftedConfiguration b := Pi.single (0 : Fin 1) (Pi.single j 1)
  let E := extendConfigurationCellWave b (vacancyComplementBump L a)
  let G (Z : LiftedConfiguration b) := E (projectConfiguration b Z)
  let A (t : ℝ) := Y + t • e
  have hG : ContDiff ℝ smoothOrder G := contDiff_extendConfigurationCellWave b (contDiff_vacancyComplementBump L a)
    (hasCompactSupport_vacancyComplementBump L ha) (tsupport_vacancyComplementBump_subset_interior L ha hL)
  have hA : HasDerivAt A e (0 : ℝ) := by
    simpa only [A, one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add Y)
  have hA₀ : A 0 = Y := by simp only [A, zero_smul, add_zero]
  have hF := (((hG.differentiable (by simp) (A 0)).hasFDerivAt).comp_hasDerivAt 0 hA)
  rw [hA₀] at hF
  have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hF
  have hB := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hRe
  have hShift (t : ℝ) : projectConfiguration b (A t) 0 =
      (x + fun k ↦ (((t • (Pi.single j 1 : Fin 3 → ℝ)) k : ℝ) : AddCircle L.val)) - z + vacancyCenter L := by
    funext k
    have hY := congrFun (congrFun (project_liftConfiguration b X) 0) k
    change (Y 0 k : AddCircle L.val) = x k - z k + vacancyCenter L k at hY
    change ((Y 0 k + (t • e) 0 k : ℝ) : AddCircle L.val) = _
    rw [AddCircle.coe_add, hY]
    simp only [e, Pi.smul_apply, Pi.single_eq_same, Pi.add_apply, Pi.sub_apply]
    abel
  have hEq : (fun t : ℝ ↦ 1 - (G (A t)).re) = fun t : ℝ ↦ torusVacancyCutoff L a z
      (x + fun k ↦ (((t • (Pi.single j 1 : Fin 3 → ℝ)) k : ℝ) : AddCircle L.val)) := by
    funext t
    dsimp only [G, E]
    rw [extend_vacancyComplementBump, Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_sub_cancel,
      hShift, torusVacancyCutoff, torusDistance_translate_vacancyCenter]
    rfl
  change HasDerivAt (fun t : ℝ ↦ 1 - (G (A t)).re) (0 - (fderiv ℝ G Y e).re) 0 at hB
  rw [hEq, zero_sub] at hB
  exact hB

end
end BoseEinstein
