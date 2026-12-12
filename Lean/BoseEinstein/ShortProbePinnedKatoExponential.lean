import BoseEinstein.ShortProbeExponentialTimeIntegral
import BoseEinstein.ShortProbePinnedSuffixBound
import BoseEinstein.LongProbeBridgeKatoTorus

/-! Exponential Kato bound on the physical normalized torus bridge. -/

namespace BoseEinstein

open Classical MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Real action in physical time along one singleton path. -/
def shortProbePinnedAction (L : SideLength) (t : ℝ) (f : Torus L → ℝ)
    (γ : ConfigurationPath 1 L) : ℝ := t * ∫ u : Time, f (γ u 0)

theorem measurable_shortProbePinnedAction (L : SideLength) (t : ℝ) {f : Torus L → ℝ}
    (hf : Measurable f) : Measurable (shortProbePinnedAction L t f) := by
  have h : Continuous (fun p : ConfigurationPath 1 L × Time ↦ p.1 p.2 0) := by fun_prop
  exact ((hf.comp h.measurable).stronglyMeasurable.integral_prod_right').measurable.const_mul t

private theorem integrable_shortProbePinnedTime (L : SideLength) {f : Torus L → ℝ} (hf : Measurable f)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C) (γ : ConfigurationPath 1 L) :
    Integrable (fun u : Time ↦ f (γ u 0)) volume :=
  (integrable_const C).mono' (hf.comp ((continuous_apply (0 : Fin 1)).comp γ.continuous).measurable).aestronglyMeasurable
    (.of_forall fun u ↦ by rw [Real.norm_of_nonneg (hf₀ _)]; exact hC _)

private theorem shortProbePinnedAction_le (L : SideLength) {t : ℝ} (ht : 0 ≤ t)
    {f : Torus L → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C)
    (γ : ConfigurationPath 1 L) : shortProbePinnedAction L t f γ ≤ t * C := by
  apply mul_le_mul_of_nonneg_left _ ht
  have h := integral_mono (integrable_shortProbePinnedTime L hf hf₀ hC γ) (integrable_const C)
    (fun s : Time ↦ hC (γ s 0))
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem ofReal_shortProbePinnedAction (L : SideLength) {t : ℝ} (ht : 0 ≤ t)
    {f : Torus L → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C)
    (γ : ConfigurationPath 1 L) :
    ENNReal.ofReal (shortProbePinnedAction L t f γ) = katoTorusPathAction L t (fun x ↦ ENNReal.ofReal (f x)) γ := by
  rw [shortProbePinnedAction, katoTorusPathAction, ENNReal.ofReal_mul ht,
    ofReal_integral_eq_lintegral_ofReal (integrable_shortProbePinnedTime L hf hf₀ hC γ) (.of_forall fun _ ↦ hf₀ _)]

private theorem continuous_shortProbeSuffixTime : Continuous (fun p : Time × Time ↦ suffixTime p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : Time × Time ↦ (p.1 : ℝ) + (1 - (p.1 : ℝ)) * (p.2 : ℝ))
  fun_prop

set_option maxHeartbeats 1200000 in
/-- Khasminskii's bound for the normalized physical torus bridge. The
hypothesis is only a uniform first-action bound over shorter bridges.
The future action at each phase uses the physical suffix disintegration. -/
theorem lintegral_freePinnedPathLaw_exp_of_action_bound (L : SideLength)
    {f : Torus L → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C)
    {T η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1)
    (hMean : ∀ (t : ℝ), 0 < t → t ≤ T → ∀ e : LabelledEndpoints (⟨1, L⟩ : Box),
      (∫⁻ γ, ENNReal.ofReal (shortProbePinnedAction L t f γ) ∂freePinnedPathLaw (⟨1, L⟩ : Box) t e) ≤
        ENNReal.ofReal η)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (e : LabelledEndpoints (⟨1, L⟩ : Box)) :
    (∫⁻ γ, ENNReal.ofReal (Real.exp (shortProbePinnedAction L t f γ)) ∂freePinnedPathLaw (⟨1, L⟩ : Box) t e) ≤
      ENNReal.ofReal (1 / (1 - η)) := by
  let b : Box := ⟨1, L⟩
  let X := ConfigurationPath 1 L
  let A := fun t (γ : X) ↦ shortProbePinnedAction L t f γ
  let W := fun t (γ : X) ↦ ENNReal.ofReal (Real.exp (A t γ))
  let P := fun t (e : LabelledEndpoints b) ↦ freePinnedPathLaw b t e
  let B := ⨆ a : Ioc (0 : ℝ) T, ⨆ e : LabelledEndpoints b, ∫⁻ γ, W a.val γ ∂P a.val e
  have hB (a : ℝ) (ha : 0 < a) (haT : a ≤ T) (u : LabelledEndpoints b) :
      (∫⁻ γ, W a γ ∂P a u) ≤ B := by
    exact le_iSup_of_le (⟨a, ha, haT⟩ : Ioc (0 : ℝ) T)
      (le_iSup (fun e : LabelledEndpoints b ↦ ∫⁻ γ, W a γ ∂P a e) u)
  have hC₀ : 0 ≤ C := (hf₀ 0).trans (hC 0)
  have hUpper : B ≤ ENNReal.ofReal (Real.exp (T * C)) := by
    refine iSup_le fun a ↦ iSup_le fun u ↦ ?_
    let _ : IsProbabilityMeasure (P a.val u) := isProbabilityMeasure_freePinnedPathLaw b a.property.1 u
    have hPoint (γ : X) : A a.val γ ≤ T * C :=
      (shortProbePinnedAction_le L a.property.1.le hf hf₀ hC γ).trans
        (mul_le_mul_of_nonneg_right a.property.2 hC₀)
    exact (lintegral_mono (fun γ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hPoint γ)))).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
  have hBTop : B ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUpper
  have hEach (a : ℝ) (ha : 0 < a) (haT : a ≤ T) (u : LabelledEndpoints b) :
      (∫⁻ γ, W a γ ∂P a u) ≤ 1 + B * ENNReal.ofReal η := by
    let μ := P a u
    let _ : IsProbabilityMeasure μ := isProbabilityMeasure_freePinnedPathLaw b ha u
    let K (p : X × Time) : ℝ := a * f (p.1 p.2 0) * Real.exp (A (a * (1 - (p.2 : ℝ))) (p.1.comp (suffixTime p.2)))
    let J (p : X × Time) := ENNReal.ofReal (K p)
    let w (x : Configuration b) := ENNReal.ofReal (a * f (x 0))
    have hw : Measurable w := ((hf.comp (measurable_pi_apply 0)).const_mul a).ennreal_ofReal
    have hEval : Continuous (fun p : X × Time ↦ p.1 p.2 0) := by fun_prop
    have hEvalSuffix : Continuous (fun p : (X × Time) × Time ↦ p.1.1 (suffixTime p.1.2 p.2) 0) := by
      exact (continuous_apply _).comp (continuous_fst.fst.eval
        (continuous_shortProbeSuffixTime.comp (continuous_fst.snd.prodMk continuous_snd)))
    have hTail : Measurable (fun p : X × Time ↦ A (a * (1 - (p.2 : ℝ))) (p.1.comp (suffixTime p.2))) := by
      exact ((measurable_subtype_coe.comp measurable_snd).const_sub 1 |>.const_mul a).mul
        (hf.comp hEvalSuffix.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have hK : Measurable K := ((hf.comp hEval.measurable).const_mul a).mul hTail.exp
    have hK₀ (p : X × Time) : 0 ≤ K p := mul_nonneg (mul_nonneg ha.le (hf₀ _)) (Real.exp_nonneg _)
    have hKBound (p : X × Time) : K p ≤ a * C * Real.exp (T * C) := by
      have hTime₀ : 0 ≤ a * (1 - (p.2 : ℝ)) := mul_nonneg ha.le (sub_nonneg.mpr p.2.property.2)
      have hTime : a * (1 - (p.2 : ℝ)) ≤ T := by
        calc
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left (by linarith [p.2.property.1]) ha.le
          _ ≤ _ := by simpa only [mul_one] using haT
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hC _) ha.le)
        (Real.exp_le_exp.mpr ((shortProbePinnedAction_le L hTime₀ hf hf₀ hC _).trans
          (mul_le_mul_of_nonneg_right hTime hC₀))) (Real.exp_nonneg _) (mul_nonneg ha.le hC₀)
    have hPoint (γ : X) : W a γ = 1 + ∫⁻ s : Time, J (γ, s) := by
      let F (s : Time) := a * f (γ s 0)
      have hF : Measurable F := (hf.comp ((continuous_apply (0 : Fin 1)).comp γ.continuous).measurable).const_mul a
      have hDet := exp_integral_time_sub_one_eq_integral_suffix F hF
        (fun s ↦ mul_nonneg ha.le (hf₀ _)) (fun s ↦ mul_le_mul_of_nonneg_left (hC _) ha.le)
      have hID : (fun s : Time ↦ F s * Real.exp ((1 - (s : ℝ)) * ∫ v : Time, F (suffixTime s v))) =
          fun s : Time ↦ K (γ, s) := by
        funext s
        simp only [K, A, shortProbePinnedAction, F, ContinuousMap.comp_apply, integral_const_mul]
        rw [← mul_assoc (1 - (s : ℝ)), mul_comm (1 - (s : ℝ))]
      rw [hID] at hDet
      have hInt : Integrable (fun s : Time ↦ K (γ, s)) volume :=
        (integrable_const (a * C * Real.exp (T * C))).mono'
          (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (.of_forall fun s ↦ by
            rw [Real.norm_of_nonneg (hK₀ _)]
            exact hKBound _)
      have hRe : Real.exp (A a γ) = 1 + ∫ s : Time, K (γ, s) := by
        rw [show A a γ = ∫ s : Time, F s by simp only [A, shortProbePinnedAction, F, integral_const_mul]]
        linarith
      change ENNReal.ofReal (Real.exp (A a γ)) = 1 + _
      rw [hRe, ENNReal.ofReal_add zero_le_one (integral_nonneg fun s ↦ hK₀ _), ENNReal.ofReal_one,
        ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun s ↦ hK₀ _)]
    have hJ : Measurable J := hK.ennreal_ofReal
    have hSplit : ∀ᵐ s : Time, 0 < (s : ℝ) ∧ (s : ℝ) < 1 := by
      have h₀ : ∀ᵐ s : Time, s ≠ 0 := ae_iff.mpr (by simp)
      have h₁ : ∀ᵐ s : Time, s ≠ 1 := ae_iff.mpr (by simp)
      filter_upwards [h₀, h₁] with s hs₀ hs₁
      exact ⟨lt_of_le_of_ne s.property.1 (fun h ↦ hs₀ (Subtype.ext h.symm)),
        lt_of_le_of_ne s.property.2 (fun h ↦ hs₁ (Subtype.ext h))⟩
    have hCond : ∀ᵐ s : Time,
        (∫⁻ γ, J (γ, s) ∂μ) ≤ B * ∫⁻ γ, w (γ s) ∂μ := by
      filter_upwards [hSplit] with s hs
      let l := a * (s : ℝ)
      let r := a * (1 - (s : ℝ))
      have hl : 0 < l := mul_pos ha hs.1
      have hr : 0 < r := mul_pos ha (sub_pos.mpr hs.2)
      have hrT : r ≤ T := (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (by linarith [hs.1] : 1 - (s : ℝ) ≤ 1) ha.le : r ≤ a).trans haT
      have hLR : l + r = a := by dsimp only [l, r]; ring
      have hu : subperiodCutTime l r hl hr = s := by
        apply Subtype.ext
        change l / (l + r) = (s : ℝ)
        rw [hLR]
        exact mul_div_cancel_left₀ _ ha.ne'
      have h := lintegral_freePinnedPathLaw_mul_suffix_le b hl hr u hw
        ((measurable_shortProbePinnedAction L r hf).exp.ennreal_ofReal) B (fun y ↦ hB r hr hrT (y, u.2))
      rw [hu, hLR] at h
      have hProd (γ : X) : J (γ, s) = w (γ s) * W r (γ.comp (suffixTime s)) :=
        ENNReal.ofReal_mul (mul_nonneg ha.le (hf₀ _))
      simpa only [hProd] using h
    have hMeas₂ : Measurable (fun p : X × Time ↦ w (p.1 p.2)) :=
      hw.comp (continuous_fst.eval continuous_snd).measurable
    calc
      _ = (1 : ℝ≥0∞) + ∫⁻ s : Time, ∫⁻ γ, J (γ, s) ∂μ := by
        simp_rw [hPoint, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        congr 1
        exact lintegral_lintegral_swap hJ.aemeasurable
      _ ≤ 1 + ∫⁻ s : Time, B * ∫⁻ γ, w (γ s) ∂μ := add_le_add le_rfl (lintegral_mono_ae hCond)
      _ = 1 + B * (∫⁻ γ, (∫⁻ s : Time, w (γ s)) ∂μ) := by
        have hMw : Measurable (fun s : Time ↦ ∫⁻ γ, w (γ s) ∂μ) := hMeas₂.lintegral_prod_left'
        rw [lintegral_const_mul _ hMw, ← lintegral_lintegral_swap hMeas₂.aemeasurable]
      _ ≤ _ := by
        refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
        have hEq (γ : X) : (∫⁻ s : Time, w (γ s)) = ENNReal.ofReal (A a γ) := by
          rw [ofReal_shortProbePinnedAction L ha.le hf hf₀ hC]
          simp only [w, ENNReal.ofReal_mul ha.le, katoTorusPathAction]
          exact lintegral_const_mul _ (hf.ennreal_ofReal.comp ((continuous_apply _).comp γ.continuous).measurable)
        simpa only [hEq] using hMean a ha haT u
  have hIneq : B ≤ 1 + B * ENNReal.ofReal η := iSup_le fun a ↦ iSup_le fun u ↦ hEach a a.property.1 a.property.2 u
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hBTop ENNReal.ofReal_ne_top⟩) hIneq
  rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top hBTop ENNReal.ofReal_ne_top),
    ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη₀] at hReal
  exact (hB t ht htT e).trans ((ENNReal.le_ofReal_iff_toReal_le hBTop (by positivity : 0 ≤ 1 / (1 - η))).mpr
    ((le_div_iff₀ (sub_pos.mpr hη)).mpr (by linarith)))

end
end BoseEinstein
