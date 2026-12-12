import BoseEinstein.FreeEndpointKernel
import BoseEinstein.LongProbeBridgeKatoTorus
import BoseEinstein.SoftPathSplit
import BoseEinstein.SubperiodPinnedPathSplit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Khasminskii's estimate for sparse fields along free torus bridges

The factorial moment recursion cuts each fixed-winding bridge at the first
insertion time. The uniform Kato bound applies to every suffix, with its own
duration and unfolded displacement.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private integral_time_eq_intervalIntegral smul_integral_time_affine from BoseEinstein.SoftPathSplit
open private bridgeWeightAverage_katoTorusPathAction_le from BoseEinstein.LongProbeBridgeKatoTorus

noncomputable section

private def factorialMoment (n : ℕ) (a : ℝ) : ℝ := a ^ n / n.factorial

private theorem factorialMoment_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ factorialMoment n a := by
  unfold factorialMoment
  positivity

private theorem absolutelyContinuous_factorialMoment {A : ℝ → ℝ} {a b : ℝ}
    (hA : AbsolutelyContinuousOnInterval A a b) (n : ℕ) :
    AbsolutelyContinuousOnInterval (fun x ↦ factorialMoment n (A x)) a b := by
  have hpow (m : ℕ) : AbsolutelyContinuousOnInterval (fun x ↦ A x ^ m) a b := by
    induction m with
    | zero =>
      have h : LipschitzOnWith 0 (fun _ : ℝ ↦ (1 : ℝ)) (uIcc a b) := by
        intro x hx y hy
        simp
      simpa only [pow_zero] using h.absolutelyContinuousOnInterval
    | succ m ih => simpa only [pow_succ] using ih.fun_mul hA
  simpa only [factorialMoment, div_eq_inv_mul] using (hpow n).const_mul (n.factorial : ℝ)⁻¹

private theorem hasDerivAt_factorialMoment_succ {A : ℝ → ℝ} {x a : ℝ}
    (h : HasDerivAt A a x) (n : ℕ) :
    HasDerivAt (fun y ↦ factorialMoment (n + 1) (A y)) (a * factorialMoment n (A x)) x := by
  have hd := (h.pow (n + 1)).div_const ((n + 1).factorial : ℝ)
  have hEq : ((n + 1 : ℕ) : ℝ) * A x ^ (n + 1 - 1) * a / ((n + 1).factorial : ℝ) =
      a * factorialMoment n (A x) := by
    simp only [factorialMoment, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp [hn, show (n : ℝ) + 1 ≠ 0 by positivity]
  rw [← hEq]
  exact hd

/-- The first-insertion formula on a single path, written using normalized
suffix time. Bounded measurable time profiles are sufficient. -/
private theorem factorialMoment_time_suffix (f : Time → ℝ) (hf : Measurable f) {C t : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) :
    factorialMoment (n + 1) (t * ∫ x : Time, f x) =
      t * ∫ u : Time, f u * factorialMoment n
        (t * (1 - (u : ℝ)) * ∫ v : Time, f (suffixTime u v)) := by
  let F : ℝ → ℝ := fun x ↦ f (projIcc 0 1 zero_le_one x)
  let A : ℝ → ℝ := fun x ↦ -(∫ y in (1 : ℝ)..x, t * F y)
  have hF : Measurable F := hf.comp continuous_projIcc.measurable
  have hInt : IntervalIntegrable (fun x ↦ t * F x) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
    have hConst : IntegrableOn (fun _ : ℝ ↦ ‖t‖ * C) (Icc (0 : ℝ) 1) :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    refine Integrable.mono' hConst (hF.const_mul t).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have hA : AbsolutelyContinuousOnInterval A 0 1 :=
    (hInt.absolutelyContinuousOnInterval_intervalIntegral (c := 1) (by simp)).neg
  have hA0 : A 0 = t * ∫ x : Time, f x := by
    rw [integral_time_eq_intervalIntegral]
    dsimp only [A]
    rw [intervalIntegral.integral_symm, neg_neg, intervalIntegral.integral_const_mul]
  have hA1 : A 1 = 0 := by simp [A]
  have hSuffix (u : Time) : A (u : ℝ) = t * (1 - (u : ℝ)) * ∫ v : Time, f (suffixTime u v) := by
    have h := smul_integral_time_affine f (suffixTime u) (1 - (u : ℝ)) (u : ℝ) (fun _ ↦ rfl)
    rw [show (u : ℝ) + (1 - (u : ℝ)) = 1 by ring] at h
    dsimp only [A]
    rw [intervalIntegral.integral_symm, neg_neg, intervalIntegral.integral_const_mul, ← h, mul_assoc]
  have hFTC := (absolutelyContinuous_factorialMoment hA (n + 1)).integral_deriv_eq_sub
  have hDeriv : (∫ x in (0 : ℝ)..1, deriv (fun y ↦ factorialMoment (n + 1) (A y)) x) =
      ∫ x in (0 : ℝ)..1, -(t * (F x * factorialMoment n (A x))) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hInt.ae_hasDerivAt_integral] with x hx hmem
    have hmem' : x ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hmem
    have hDx : HasDerivAt A (-(t * F x)) x := (hx hmem' 1 (by simp)).neg
    rw [(hasDerivAt_factorialMoment_succ hDx n).deriv, neg_mul, mul_assoc]
  rw [hDeriv, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hA0, hA1,
    show factorialMoment (n + 1) 0 = 0 by simp [factorialMoment]] at hFTC
  rw [integral_time_eq_intervalIntegral (fun u ↦ f u * factorialMoment n
    (t * (1 - (u : ℝ)) * ∫ v : Time, f (suffixTime u v)))]
  have hRewrite : (∫ x in (0 : ℝ)..1, F x * factorialMoment n (A x)) =
      ∫ x in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one x) * factorialMoment n
        (t * (1 - ((projIcc 0 1 zero_le_one x : Time) : ℝ)) *
          ∫ v : Time, f (suffixTime (projIcc 0 1 zero_le_one x) v)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hx
    have h := hSuffix (projIcc 0 1 zero_le_one x)
    have hproj : ((projIcc 0 1 zero_le_one x : Time) : ℝ) = x := by
      rw [projIcc_of_mem _ hx']
    exact congrArg (fun a ↦ F x * factorialMoment n a) ((congrArg A hproj).symm.trans h)
  rw [← hRewrite]
  linarith

abbrev SparseFieldPath (L : SideLength) := ConfigurationPath 1 L

/-- The factorial moment of the nonnegative physical action on a path. -/
def sparseFieldFactorialWeight (L : SideLength) (t : ℝ) (f : Torus L → ℝ≥0∞) (n : ℕ)
    (γ : SparseFieldPath L) : ℝ≥0∞ :=
  ENNReal.ofReal (factorialMoment n (katoTorusPathAction L t f γ).toReal)

theorem measurable_sparseFieldFactorialWeight (L : SideLength) (t : ℝ) {f : Torus L → ℝ≥0∞}
    (hf : Measurable f) (n : ℕ) : Measurable (sparseFieldFactorialWeight L t f n) :=
  (((measurable_katoTorusPathAction L t hf).ennreal_toReal.pow_const n).div_const _).ennreal_ofReal

private theorem katoTorusPathAction_toReal (L : SideLength) {t : ℝ} (ht : 0 ≤ t)
    {f : Torus L → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0∞} (hB : ∀ x, f x ≤ B) (hB' : B ≠ ∞)
    (γ : SparseFieldPath L) :
    (katoTorusPathAction L t f γ).toReal = t * ∫ u : Time, (f (γ u 0)).toReal := by
  let g : Time → ℝ := fun u ↦ (f (γ u 0)).toReal
  have hg : Measurable g := (hf.comp ((continuous_apply 0).comp γ.continuous).measurable).ennreal_toReal
  have hInt : Integrable g volume := by
    refine (integrable_const B.toReal).mono' hg.aestronglyMeasurable (Eventually.of_forall (fun u ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hB' (hB _)
  have hfg (u : Time) : ENNReal.ofReal (g u) = f (γ u 0) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hB' (hB _))
  have h₀ : 0 ≤ ∫ u, g u := integral_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
  unfold katoTorusPathAction
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht, ← ENNReal.toReal_ofReal h₀,
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  simp only [hfg]

private theorem continuous_suffixTime_joint : Continuous (fun p : Time × Time ↦ suffixTime p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : Time × Time ↦ (p.1 : ℝ) + (1 - (p.1 : ℝ)) * (p.2 : ℝ))
  fun_prop

private theorem measurable_sparseFieldFactorialSuffix (L : SideLength) (t : ℝ)
    {f : Torus L → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (fun p : SparseFieldPath L × Time ↦
      f (p.1 p.2 0) * sparseFieldFactorialWeight L (t * (1 - (p.2 : ℝ))) f n (p.1.comp (suffixTime p.2))) := by
  have hF : Measurable (fun p : SparseFieldPath L × Time ↦ f (p.1 p.2 0)) :=
    hf.comp (show Continuous (fun p : SparseFieldPath L × Time ↦ p.1 p.2 0) by fun_prop).measurable
  have hS : Measurable (fun p : (SparseFieldPath L × Time) × Time ↦ f (p.1.1 (suffixTime p.1.2 p.2) 0)) := by
    have hEval : Continuous (fun p : (SparseFieldPath L × Time) × Time ↦
        p.1.1 (suffixTime p.1.2 p.2) 0) :=
      (continuous_apply _).comp (continuous_fst.fst.eval
        (continuous_suffixTime_joint.comp (continuous_fst.snd.prodMk continuous_snd)))
    exact hf.comp hEval.measurable
  have hT : Measurable (fun p : SparseFieldPath L × Time ↦ ENNReal.ofReal (t * (1 - (p.2 : ℝ)))) :=
    (show Continuous (fun p : SparseFieldPath L × Time ↦ t * (1 - (p.2 : ℝ))) by fun_prop).measurable.ennreal_ofReal
  exact hF.mul (((hT.mul hS.lintegral_prod_right').ennreal_toReal.pow_const n).div_const _).ennreal_ofReal

private theorem sparseFieldFactorialWeight_succ (L : SideLength) {t : ℝ} (ht : 0 ≤ t)
    {f : Torus L → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0∞} (hB : ∀ x, f x ≤ B) (hB' : B ≠ ∞)
    (n : ℕ) (γ : SparseFieldPath L) :
    sparseFieldFactorialWeight L t f (n + 1) γ =
      ENNReal.ofReal t * ∫⁻ u : Time, f (γ u 0) *
        sparseFieldFactorialWeight L (t * (1 - (u : ℝ))) f n (γ.comp (suffixTime u)) := by
  let g : Time → ℝ := fun u ↦ (f (γ u 0)).toReal
  let A (u : Time) := (katoTorusPathAction L (t * (1 - (u : ℝ))) f (γ.comp (suffixTime u))).toReal
  have hg : Measurable g := (hf.comp ((continuous_apply 0).comp γ.continuous).measurable).ennreal_toReal
  have hNorm (u : Time) : ‖g u‖ ≤ B.toReal := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hB' (hB _)
  have hA (u : Time) : A u = t * (1 - (u : ℝ)) * ∫ v : Time, g (suffixTime u v) :=
    katoTorusPathAction_toReal L (mul_nonneg ht (sub_nonneg.mpr u.property.2)) hf hB hB' _
  have hMeasA : Measurable A := by
    have hTime : Measurable (fun u : Time ↦ ENNReal.ofReal (t * (1 - (u : ℝ)))) := by
      exact (show Continuous (fun u : Time ↦ t * (1 - (u : ℝ))) by fun_prop).measurable.ennreal_ofReal
    have hV : Measurable (fun p : Time × Time ↦ f (γ (suffixTime p.1 p.2) 0)) :=
      hf.comp ((continuous_apply 0).comp (γ.continuous.comp continuous_suffixTime_joint)).measurable
    exact (hTime.mul hV.lintegral_prod_right').ennreal_toReal
  have hA_le (u : Time) : A u ≤ t * B.toReal := by
    rw [hA]
    have hInt := norm_integral_le_of_norm_le_const (μ := (volume : Measure Time))
      (f := fun v ↦ g (suffixTime u v)) (Eventually.of_forall (fun v ↦ hNorm _))
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hInt
    have hI : ∫ v : Time, g (suffixTime u v) ≤ B.toReal :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hInt)
    calc
      _ ≤ t * (1 - (u : ℝ)) * B.toReal :=
        mul_le_mul_of_nonneg_left hI (mul_nonneg ht (sub_nonneg.mpr u.property.2))
      _ ≤ t * B.toReal := by nlinarith [u.property.1, mul_nonneg (mul_nonneg ht u.property.1) (ENNReal.toReal_nonneg (a := B))]
  have hBound (u : Time) : ‖g u * factorialMoment n (A u)‖ ≤
      B.toReal * factorialMoment n (t * B.toReal) := by
    have hA₀ : 0 ≤ A u := ENNReal.toReal_nonneg
    have hM₀ := factorialMoment_nonneg n hA₀
    rw [norm_mul, Real.norm_of_nonneg hM₀]
    apply mul_le_mul (hNorm u) _ hM₀ ENNReal.toReal_nonneg
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hA₀ (hA_le u) n) (by positivity)
  have hInt : Integrable (fun u ↦ g u * factorialMoment n (A u)) volume := by
    refine (integrable_const (B.toReal * factorialMoment n (t * B.toReal))).mono' ?_ (Eventually.of_forall hBound)
    exact (hg.mul ((hMeasA.pow_const n).div_const _)).aestronglyMeasurable
  have hFirst := factorialMoment_time_suffix g hg hNorm n (t := t)
  simp_rw [← hA] at hFirst
  unfold sparseFieldFactorialWeight
  rw [katoTorusPathAction_toReal L ht hf hB hB', hFirst, ENNReal.ofReal_mul ht,
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun _ ↦ by
      exact mul_nonneg ENNReal.toReal_nonneg (factorialMoment_nonneg n ENNReal.toReal_nonneg)))]
  congr 1
  apply lintegral_congr
  intro u
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hB' (hB _))]

private theorem lintegral_bridge_suffix_mul_le (L : SideLength) {t : ℝ} (ht : 0 ≤ t)
    (u : Time) (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1)
    {f : Torus L → ℝ≥0∞} (hf : Measurable f) {w : SparseFieldPath L → ℝ≥0∞} (hw : Measurable w)
    (X : Configuration ⟨1, L⟩) (z : ConfigurationDisplacement ⟨1, L⟩) (C : ℝ≥0∞)
    (hC : ∀ Y d, bridgeWeightAverage ⟨1, L⟩ (t * (1 - (u : ℝ))) w Y d ≤ C) :
    let γ (β : CoordinatePaths 1) := bridgeTrajectory ⟨1, L⟩ t ((z, β), X)
    (∫⁻ β, f (γ β u 0) * w ((γ β).comp (suffixTime u)) ∂coordinateBridge 1) ≤
      (∫⁻ β, f (γ β u 0) ∂coordinateBridge 1) * C := by
  intro γ
  let b : Box := ⟨1, L⟩
  let l := t * (u : ℝ)
  let r := t * (1 - (u : ℝ))
  let ν := coordinateBridge 1
  let μ := subperiodBridgeCutLaw b t u z
  let P := subperiodBridgeSplit b t u z
  let R := subperiodAdjacentPaths b l r X z
  let J (p : SubperiodBridgeData b) := f ((R p).1 0)
  let H (p : SubperiodBridgeData b) := J p * w (R p).2.2
  have hR := measurable_subperiodAdjacentPaths b l r X z
  have hJ : Measurable J := hf.comp ((measurable_pi_apply 0).comp hR.fst)
  have hH : Measurable H := hJ.mul (hw.comp hR.snd.snd)
  have hJC : Measurable (fun p ↦ J p * C) := hJ.mul_const C
  have hP : MeasurePreserving P ν (μ.prod (ν.prod ν)) := subperiodBridgeSplit_preserving b ht u hu hu' z
  have hSplit : ∀ᵐ β ∂ν, subperiodCutPaths b u (γ β) = R (P β) := by
    filter_upwards [coordinateBridge_endpoints 1] with β hβ
    exact subperiodCutPaths_bridgeTrajectory b ht u hu hu' X z β (fun j ↦ (hβ j).2)
  calc
    _ = ∫⁻ β, H (P β) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hSplit] with β hβ
      exact congrArg (fun p : SubperiodCutPaths b ↦ f (p.1 0) * w p.2.2) hβ
    _ = ∫⁻ p, H p ∂μ.prod (ν.prod ν) := hP.lintegral_comp hH
    _ ≤ ∫⁻ p, J p * C ∂μ.prod (ν.prod ν) := by
      rw [lintegral_prod _ hH.aemeasurable, lintegral_prod _ hJC.aemeasurable]
      apply lintegral_mono
      intro d
      let w' (β : CoordinatePaths 1) := w (bridgeTrajectory b r ((z - d, β), displaceConfiguration b X d))
      have hw' : Measurable w' := hw.comp ((continuous_bridgeTrajectory b r).measurable.comp
        ((measurable_const.prodMk measurable_id).prodMk measurable_const))
      change (∫⁻ p, f (displaceConfiguration b X d 0) * (w' ∘ Prod.snd) p ∂ν.prod ν) ≤
        ∫⁻ _, f (displaceConfiguration b X d 0) * C ∂ν.prod ν
      rw [lintegral_const_mul _ (hw'.comp measurable_snd)]
      change f (displaceConfiguration b X d 0) * (∫⁻ p, w' p.2 ∂ν.prod ν) ≤ _
      rw [(measurePreserving_snd (μ := ν) (ν := ν)).lintegral_comp hw', lintegral_const, measure_univ, mul_one]
      exact mul_le_mul_of_nonneg_left (hC _ _) zero_le
    _ = ∫⁻ β, J (P β) * C ∂ν := (hP.lintegral_comp hJC).symm
    _ = _ := by
      have hγ : Measurable γ := (continuous_bridgeTrajectory b t).measurable.comp
        ((measurable_const.prodMk measurable_id).prodMk measurable_const)
      have hE : Measurable (fun β ↦ f (γ β u 0)) :=
        hf.comp ((measurable_pi_apply 0).comp ((continuous_eval_const u).measurable.comp hγ))
      rw [← lintegral_mul_const _ hE]
      apply lintegral_congr_ae
      filter_upwards [hSplit] with β hβ
      exact (congrArg (fun p : SubperiodCutPaths b ↦ f (p.1 0) * C) hβ).symm

/-- Uniform first moments on the fixed-winding bridges control every factorial
moment. The conditional suffix is the actual bridge cut at the insertion. -/
theorem bridgeWeightAverage_sparseFieldFactorialWeight_le (L : SideLength) {T : ℝ}
    {f : Torus L → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0∞} (hB : ∀ x, f x ≤ B) (hB' : B ≠ ∞)
    (C : ℝ≥0∞) (hC : ∀ t, 0 < t → t ≤ T → ∀ X z,
      bridgeWeightAverage ⟨1, L⟩ t (katoTorusPathAction L t f) X z ≤ C)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (hT : t ≤ T)
    (X : Configuration ⟨1, L⟩) (z : ConfigurationDisplacement ⟨1, L⟩) :
    bridgeWeightAverage ⟨1, L⟩ t (sparseFieldFactorialWeight L t f n) X z ≤ C ^ n := by
  induction n generalizing t X z with
  | zero => simp [bridgeWeightAverage, sparseFieldFactorialWeight, factorialMoment]
  | succ n ih =>
    let b : Box := ⟨1, L⟩
    let γ (β : CoordinatePaths 1) := bridgeTrajectory b t ((z, β), X)
    let ν := coordinateBridge 1
    let G (β : CoordinatePaths 1) (u : Time) := f (γ β u 0) *
      sparseFieldFactorialWeight L (t * (1 - (u : ℝ))) f n ((γ β).comp (suffixTime u))
    have hγ : Measurable γ := (continuous_bridgeTrajectory b t).measurable.comp
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    have hG : Measurable (fun p : CoordinatePaths 1 × Time ↦ G p.1 p.2) :=
      (measurable_sparseFieldFactorialSuffix L t hf n).comp (hγ.prodMap measurable_id)
    have hF : Measurable (fun p : CoordinatePaths 1 × Time ↦ f (γ p.1 p.2 0)) :=
      (hf.comp (show Continuous (fun p : SparseFieldPath L × Time ↦ p.1 p.2 0) by fun_prop).measurable).comp
        (hγ.prodMap measurable_id)
    have hAe : ∀ᵐ u : Time, 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
      have h₀ : ∀ᵐ u : Time, u ≠ 0 := by simp [ae_iff, measure_singleton]
      have h₁ : ∀ᵐ u : Time, u ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [h₀, h₁] with u hu hu'
      exact ⟨lt_of_le_of_ne u.property.1 (fun h ↦ hu (Subtype.ext h.symm)),
        lt_of_le_of_ne u.property.2 (fun h ↦ hu' (Subtype.ext h))⟩
    calc
      _ = ∫⁻ β, ENNReal.ofReal t * (∫⁻ u, G β u) ∂ν :=
        lintegral_congr (fun β ↦ sparseFieldFactorialWeight_succ L ht.le hf hB hB' n (γ β))
      _ = ENNReal.ofReal t * ∫⁻ u : Time, ∫⁻ β, G β u ∂ν := by
        rw [lintegral_const_mul _ hG.lintegral_prod_right', lintegral_lintegral_swap hG.aemeasurable]
      _ ≤ ENNReal.ofReal t * ∫⁻ u : Time, (∫⁻ β, f (γ β u 0) ∂ν) * C ^ n := by
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply lintegral_mono_ae
        filter_upwards [hAe] with u hu
        apply lintegral_bridge_suffix_mul_le L ht.le u hu.1 hu.2 hf
          (measurable_sparseFieldFactorialWeight L _ hf n) X z (C ^ n)
        intro Y d
        have hPos : 0 < t * (1 - (u : ℝ)) := mul_pos ht (sub_pos.mpr hu.2)
        have hLe : t * (1 - (u : ℝ)) ≤ T :=
          (mul_le_of_le_one_right ht.le (by linarith [u.property.1])).trans hT
        exact ih hPos hLe Y d
      _ = bridgeWeightAverage b t (katoTorusPathAction L t f) X z * C ^ n := by
        have hF' : Measurable (fun u : Time ↦ ∫⁻ β, f (γ β u 0) ∂ν) :=
          (hF.comp measurable_swap).lintegral_prod_right'
        rw [lintegral_mul_const _ hF', ← mul_assoc,
          ← lintegral_lintegral_swap hF.aemeasurable]
        unfold bridgeWeightAverage katoTorusPathAction
        rw [lintegral_const_mul _ hF.lintegral_prod_right']
      _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right (hC t ht hT X z) zero_le

/-- The positive exponential of the nonnegative physical action. -/
def sparseFieldExponentialWeight (L : SideLength) (t : ℝ) (f : Torus L → ℝ≥0∞)
    (γ : SparseFieldPath L) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (katoTorusPathAction L t f γ).toReal)

theorem measurable_sparseFieldExponentialWeight (L : SideLength) (t : ℝ) {f : Torus L → ℝ≥0∞}
    (hf : Measurable f) : Measurable (sparseFieldExponentialWeight L t f) :=
  (measurable_katoTorusPathAction L t hf).ennreal_toReal.exp.ennreal_ofReal

private theorem tsum_sparseFieldFactorialWeight (L : SideLength) (t : ℝ) (f : Torus L → ℝ≥0∞)
    (γ : SparseFieldPath L) :
    (∑' n : ℕ, sparseFieldFactorialWeight L t f n γ) = sparseFieldExponentialWeight L t f γ := by
  let a := (katoTorusPathAction L t f γ).toReal
  change (∑' n : ℕ, ENNReal.ofReal (a ^ n / n.factorial)) = ENNReal.ofReal (Real.exp a)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (Real.summable_pow_div_factorial a),
    Real.exp_eq_exp_ℝ]
  exact congrArg ENNReal.ofReal (NormedSpace.expSeries_div_hasSum_exp a).tsum_eq

theorem bridgeWeightAverage_sparseFieldExponentialWeight_le (L : SideLength) {T : ℝ}
    {f : Torus L → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0∞} (hB : ∀ x, f x ≤ B) (hB' : B ≠ ∞)
    (C : ℝ≥0∞) (hC : ∀ t, 0 < t → t ≤ T → ∀ X z,
      bridgeWeightAverage ⟨1, L⟩ t (katoTorusPathAction L t f) X z ≤ C)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ T)
    (X : Configuration ⟨1, L⟩) (z : ConfigurationDisplacement ⟨1, L⟩) :
    bridgeWeightAverage ⟨1, L⟩ t (sparseFieldExponentialWeight L t f) X z ≤ (1 - C)⁻¹ := by
  let b : Box := ⟨1, L⟩
  have hγ : Measurable (fun β : CoordinatePaths 1 ↦ bridgeTrajectory b t ((z, β), X)) :=
    (continuous_bridgeTrajectory b t).measurable.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  unfold bridgeWeightAverage
  simp_rw [← tsum_sparseFieldFactorialWeight L t f]
  have hW (n : ℕ) : Measurable (fun β : CoordinatePaths 1 ↦
      sparseFieldFactorialWeight L t f n (bridgeTrajectory b t ((z, β), X))) :=
    (measurable_sparseFieldFactorialWeight L t hf n).comp hγ
  rw [lintegral_tsum (fun n ↦ (hW n).aemeasurable),
    ← ENNReal.tsum_geometric]
  exact ENNReal.tsum_le_tsum (fun n ↦ bridgeWeightAverage_sparseFieldFactorialWeight_le L hf hB hB' C hC n ht hT X z)

/-- The common first-moment bound furnished by the local mass estimate. -/
def sparseFieldKatoBound (r d : ℝ) (B M : ℝ≥0∞) : ℝ≥0∞ :=
  (B + bridgeKatoGaussianConstant * M) * ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹))

/-- The physical coupling `ε / r²` cancels the quadratic scale in the Kato bound. -/
theorem ofReal_div_sq_mul_sparseFieldKatoBound {ε r d : ℝ} (hε : 0 ≤ ε) (hr : 0 < r)
    (B M : ℝ≥0∞) :
    ENNReal.ofReal (ε / r ^ 2) * sparseFieldKatoBound r d B M =
      (B + bridgeKatoGaussianConstant * M) * ENNReal.ofReal (4 * ε * (1 + (d / 2 - 1)⁻¹)) := by
  calc
    _ = (B + bridgeKatoGaussianConstant * M) *
        (ENNReal.ofReal (ε / r ^ 2) * ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹))) := by
      unfold sparseFieldKatoBound
      ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (div_nonneg hε (sq_nonneg r))]
      congr 2
      field_simp [hr.ne']

/-- For the physical positive exponential, the unnormalized bridge kernel
is bounded pointwise by the free endpoint kernel times the geometric sum. -/
theorem bridgeEndpointKernel_sparseFieldExponentialWeight_le (L : SideLength) {t r K d : ℝ}
    (ht : 0 < t) (hT : t ≤ 4 * K ^ 2) (hr : 0 < r) (hK : 0 ≤ K) (hd : 2 < d)
    {f : Torus L → ℝ≥0∞} (hf : Measurable f) (B M : ℝ≥0∞) (hB : ∀ z, f z ≤ B) (hB' : B ≠ ∞)
    (hM : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ z in cube c δ, f (katoTorusProjection L z) ≤ M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d))
    (e : LabelledEndpoints ⟨1, L⟩) :
    bridgeEndpointKernel ⟨1, L⟩ t (sparseFieldExponentialWeight L t f) e ≤
      bridgeEndpointKernel ⟨1, L⟩ t (fun _ ↦ 1) e * (1 - sparseFieldKatoBound r d B M)⁻¹ := by
  let b : Box := ⟨1, L⟩
  let C := sparseFieldKatoBound r d B M
  have hC (s : ℝ) (hs : 0 < s) (hsT : s ≤ 4 * K ^ 2) (X : Configuration b)
      (z : ConfigurationDisplacement b) : bridgeWeightAverage b s (katoTorusPathAction L s f) X z ≤ C :=
    bridgeWeightAverage_katoTorusPathAction_le L hs hsT hr hK hd hf B M hB hM X z
  change bridgeEndpointKernel b t (sparseFieldExponentialWeight L t f) e ≤
    bridgeEndpointKernel b t (fun _ ↦ 1) e * (1 - C)⁻¹
  have hFree : bridgeEndpointKernel b t (fun _ ↦ 1) e =
      ∑' n : Direction b → ℤ, displacementPDF b t (windingDisplacement b e n) := by
    simp only [bridgeEndpointKernel, bridgeWeightAverage, lintegral_const, measure_univ, mul_one]
  rw [hFree, ← ENNReal.tsum_mul_right]
  unfold bridgeEndpointKernel
  exact ENNReal.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
    (bridgeWeightAverage_sparseFieldExponentialWeight_le L hf hB hB' C hC ht hT e.1 _) zero_le)

/-- The corresponding normalized bridge expectation. The right side is
finite whenever `sparseFieldKatoBound r d B M < 1`. -/
theorem lintegral_freePinnedPathLaw_sparseFieldExponentialWeight_le (L : SideLength) {t r K d : ℝ}
    (ht : 0 < t) (hT : t ≤ 4 * K ^ 2) (hr : 0 < r) (hK : 0 ≤ K) (hd : 2 < d)
    {f : Torus L → ℝ≥0∞} (hf : Measurable f) (B M : ℝ≥0∞) (hB : ∀ z, f z ≤ B) (hB' : B ≠ ∞)
    (hM : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ z in cube c δ, f (katoTorusProjection L z) ≤ M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d))
    (e : LabelledEndpoints ⟨1, L⟩) :
    ∫⁻ γ, sparseFieldExponentialWeight L t f γ ∂freePinnedPathLaw ⟨1, L⟩ t e ≤
      (1 - sparseFieldKatoBound r d B M)⁻¹ := by
  let b : Box := ⟨1, L⟩
  let J := bridgeEndpointKernel b t (fun _ ↦ 1) e
  obtain ⟨hJ₀, hJ₁⟩ := freeEndpointKernel_pos_ne_top b ht e
  rw [lintegral_freePinnedPathLaw b t e (measurable_sparseFieldExponentialWeight L t hf), ENNReal.div_eq_inv_mul]
  change J⁻¹ * _ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (bridgeEndpointKernel_sparseFieldExponentialWeight_le L ht hT hr hK hd hf B M hB hB' hM e) zero_le).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel hJ₀.ne' hJ₁, one_mul]

/-- A signed static potential with absolute value bounded by a multiple of a
sparse field gives the corresponding Feynman–Kac kernel bound. The multiplier
may be chosen as `ENNReal.ofReal (ε / r ^ 2)`. -/
theorem bridgeEndpointKernel_sparseFieldPotential_le (L : SideLength) {t r K d : ℝ}
    (ht : 0 < t) (hT : t ≤ 4 * K ^ 2) (hr : 0 < r) (hK : 0 ≤ K) (hd : 2 < d)
    {Ψ : Torus L → ℝ≥0∞} (hΨ : Measurable Ψ) (B M : ℝ≥0∞) (hB : ∀ z, Ψ z ≤ B) (hB' : B ≠ ∞)
    (hM : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ z in cube c δ, Ψ (katoTorusProjection L z) ≤ M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d))
    (a : ℝ≥0∞) (ha : a ≠ ∞) {w : Torus L → ℝ} (hw : Measurable w)
    (hDom : ∀ z, ENNReal.ofReal |w z| ≤ a * Ψ z) (e : LabelledEndpoints ⟨1, L⟩) :
    bridgeEndpointKernel ⟨1, L⟩ t
        (fun γ ↦ ENNReal.ofReal (Real.exp (-(t * ∫ u : Time, w (γ u 0))))) e ≤
      freeTorusHeatKernel L t (e.1 0) (e.2 0) * (1 - a * sparseFieldKatoBound r d B M)⁻¹ := by
  let F : Torus L → ℝ≥0∞ := fun x ↦ a * Ψ x
  have hF : Measurable F := hΨ.const_mul a
  have hFB (x : Torus L) : F x ≤ a * B := mul_le_mul_of_nonneg_left (hB x) zero_le
  have hFB' : a * B ≠ ∞ := ENNReal.mul_ne_top ha hB'
  have hFM (c : Point) (δ : ℝ) (hrδ : r ≤ δ) (hδK : δ ≤ K) :
      ∫⁻ z in cube c δ, F (katoTorusProjection L z) ≤
        (a * M) * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d) := by
    have hProjection : Measurable (fun x ↦ Ψ (katoTorusProjection L x)) :=
      hΨ.comp (continuous_katoTorusProjection L).measurable
    calc
      _ = a * (∫⁻ z in cube c δ, Ψ (katoTorusProjection L z)) := lintegral_const_mul _ hProjection
      _ ≤ a * (M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d)) :=
        mul_le_mul_of_nonneg_left (hM c δ hrδ hδK) zero_le
      _ = _ := (mul_assoc ..).symm
  have hScale : sparseFieldKatoBound r d (a * B) (a * M) = a * sparseFieldKatoBound r d B M := by
    simp only [sparseFieldKatoBound]
    rw [show bridgeKatoGaussianConstant * (a * M) = a * (bridgeKatoGaussianConstant * M) by ac_rfl,
      ← mul_add, mul_assoc]
  have hHeat : bridgeEndpointKernel ⟨1, L⟩ t (fun _ ↦ 1) e = freeTorusHeatKernel L t (e.1 0) (e.2 0) := by
    rw [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one]
  rw [← hScale, ← hHeat]
  refine (bridgeEndpointKernel_mono_weight ⟨1, L⟩ t e ?_).trans
    (bridgeEndpointKernel_sparseFieldExponentialWeight_le L ht hT hr hK hd hF (a * B) (a * M) hFB hFB' hFM e)
  intro γ
  have hLe (x : Torus L) : |w x| ≤ (F x).toReal := by
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top hFB' (hFB x)) (hDom x)
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h
  have hEval := ((continuous_apply (0 : Fin 1)).comp γ.continuous).measurable
  have hwI : Integrable (fun u : Time ↦ w (γ u 0)) volume := by
    refine (integrable_const (a * B).toReal).mono' (hw.comp hEval).aestronglyMeasurable (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hLe _).trans (ENNReal.toReal_mono hFB' (hFB _))
  have hFI : Integrable (fun u : Time ↦ (F (γ u 0)).toReal) volume := by
    refine (integrable_const (a * B).toReal).mono' (hF.ennreal_toReal.comp hEval).aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hFB' (hFB _)
  unfold sparseFieldExponentialWeight
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [katoTorusPathAction_toReal L ht.le hF hFB hFB', ← mul_neg, ← integral_neg]
  exact mul_le_mul_of_nonneg_left (integral_mono hwI.neg hFI fun u ↦ (neg_le_abs _).trans (hLe _)) ht.le

end
end BoseEinstein
