import BoseEinstein.ExchangeFillingNativeRoutingCounts

/-! Rotation kinetic cost as an actual observable of the pre-rotation wave. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

open private lintegral_exchangeFillingOneLabel_split measurable_exchangeFillingUpdatePoint
  from BoseEinstein.ExchangeFillingNativeOneLabelIntegral
open private measurable_exchangeFillingNativeRoutingValue from BoseEinstein.ExchangeFillingNativeRoutingWave

variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "InputPoint" => Torus L ⊕ Torus M
local notation "OutputPoint" => ExchangeFillingChartPoint L M M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))

/-- The angular kinetic weight on either original torus, supported on
the common chart. -/
def exchangeFillingInputAngularWeight (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (j : Fin 3) :
    InputPoint → ℝ≥0∞ :=
  Sum.elim ((localExchangeCell L o H).indicator (fun x ↦
    ENNReal.ofReal (fderiv ℝ φ (localExchangeLift L o x) (Pi.single j 1) ^ 2)))
    ((localExchangeCell M p H).indicator (fun y ↦
    ENNReal.ofReal (fderiv ℝ φ (localExchangeLift M p y) (Pi.single j 1) ^ 2)))

private theorem measurable_exchangeFillingInputAngularWeight (H : ℝ) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (j : Fin 3) : Measurable (exchangeFillingInputAngularWeight o p H φ j) := by
  have h : Measurable (fun z ↦ fderiv ℝ φ z (Pi.single j 1)) :=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  refine Measurable.sumElim ?_ ?_
  · exact (ENNReal.measurable_ofReal.comp
      ((h.comp (measurePreserving_localExchangeLift L o).measurable).pow_const 2)).indicator
      (measurableSet_localExchangeCell L o H)
  · exact (ENNReal.measurable_ofReal.comp
      ((h.comp (measurePreserving_localExchangeLift M p).measurable).pow_const 2)).indicator
      (measurableSet_localExchangeCell M p H)

set_option maxHeartbeats 1000000 in
/-- Integrating the actual angular density in a fixed spectator fiber
gives the living position observable on the corresponding output slot. -/
theorem lintegral_exchangeFillingNativeAngularDensity_eq_living
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (a : ι) (j : Fin 3) (V : (ι → OutputPoint) → ℂ) (hV : Measurable V)
    (x : ι → OutputPoint) :
    (∫⁻ z, exchangeFillingNativeAngularDensity o p φ a j V x z
      ∂((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 H))) =
      ∫⁻ t, ENNReal.ofReal (‖V (Function.update x a t)‖ ^ 2) *
        (if exchangeFillingReadRoute t then 0 else
          exchangeFillingInputAngularWeight o p H φ j (exchangeFillingForgetRoute t)) ∂pointVolume := by
  let W t := if exchangeFillingReadRoute t then 0 else
    exchangeFillingInputAngularWeight o p H φ j (exchangeFillingForgetRoute t)
  let R (t : OutputPoint) := ENNReal.ofReal (‖V (Function.update x a t)‖ ^ 2) * W t
  have hRead : Measurable (exchangeFillingReadRoute : OutputPoint → Bool) :=
    measurable_exchangeFillingReadRoute
  have hW : Measurable W := Measurable.ite (hRead (measurableSet_singleton true))
    measurable_const ((measurable_exchangeFillingInputAngularWeight o p H hφ j).comp
      measurable_exchangeFillingForgetRoute)
  have hUpd : Measurable (fun t : OutputPoint ↦ Function.update x a t) :=
    (measurable_exchangeFillingUpdatePoint a).comp (measurable_const.prodMk measurable_id)
  have hR : Measurable R := (ENNReal.measurable_ofReal.comp ((hV.comp hUpd).norm.pow_const 2)).mul hW
  have hExteriorL : (∫⁻ t, R (Sum.inl (Sum.inl t)) ∂(volume.restrict (localExchangeCell L o H)ᶜ)) = 0 := by
    rw [← lintegral_zero (μ := (volume : Measure (Torus L)).restrict (localExchangeCell L o H)ᶜ)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_localExchangeCell L o H).compl] with t ht
    change t ∉ localExchangeCell L o H at ht
    simp [R, W, exchangeFillingReadRoute, exchangeFillingForgetRoute, exchangeFillingInputAngularWeight, ht]
  have hExteriorM : (∫⁻ t, R (Sum.inl (Sum.inr t)) ∂(volume.restrict (localExchangeCell M p H)ᶜ)) = 0 := by
    rw [← lintegral_zero (μ := (volume : Measure (Torus M)).restrict (localExchangeCell M p H)ᶜ)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_localExchangeCell M p H).compl] with t ht
    change t ∉ localExchangeCell M p H at ht
    simp [R, W, exchangeFillingReadRoute, exchangeFillingForgetRoute, exchangeFillingInputAngularWeight, ht]
  have hDisc : (∫⁻ t, R (Sum.inr t) ∂volume) = 0 := by
    simp [R, W, exchangeFillingReadRoute]
  change _ = ∫⁻ t, R t ∂pointVolume
  rw [lintegral_exchangeFillingOneLabel_split o p hL hM R hR, hExteriorL, hExteriorM, hDisc, zero_add, add_zero, add_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_localHalfOpenCube (0 : Fin 3 → ℝ) H)] with z hz
  have hLocL : localExchangeProject L o z ∈ localExchangeCell L o H := by
    change localExchangeLift L o (localExchangeProject L o z) ∈ localHalfOpenCube 0 H
    rwa [localExchangeLift_project L o z (localExchange_cube_subset hL hz)]
  have hLocM : localExchangeProject M p z ∈ localExchangeCell M p H := by
    change localExchangeLift M p (localExchangeProject M p z) ∈ localHalfOpenCube 0 H
    rwa [localExchangeLift_project M p z (localExchange_cube_subset hM hz)]
  simp only [exchangeFillingNativeAngularDensity, R, W, exchangeFillingReadRoute,
    exchangeFillingForgetRoute, exchangeFillingInputAngularWeight, Sum.elim_inl, Sum.elim_inr, id_eq,
    Bool.false_eq_true, ite_false, indicator_of_mem hLocL, indicator_of_mem hLocM,
    localExchangeLift_project L o z (localExchange_cube_subset hL hz),
    localExchangeLift_project M p z (localExchange_cube_subset hM hz),
    exchangeFillingOneLabelProjected, exchangeFillingChartProject]
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), mul_add]
  ac_rfl

set_option maxHeartbeats 1250000 in
/-- The exact Stage B angular cost of the routed wave equals the
weighted input observable with its true cosine survival factor. -/
theorem lintegral_exchangeFillingNativeAngularDensity_eq_input
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {m : ℕ} (a : Fin (m + 1)) (j : Fin 3)
    (θ : Fin (m + 1) → (Fin (m + 1) → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U) :
    let μin := Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume L M
    let μ' := Measure.pi fun _ : Fin m ↦ pointVolume
    let V := exchangeFillingNativeRoutingValue θ U
    (∫⁻ y, ∫⁻ z, exchangeFillingNativeAngularDensity o p φ a j V (a.insertNth (.inr 0) y) z
        ∂((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 H)) ∂μ') =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * exchangeFillingInputAngularWeight o p H φ j (x a) *
        ENNReal.ofReal (Real.cos (θ a x) ^ 2) ∂μin := by
  let μ := Measure.pi fun _ : Fin (m + 1) ↦ pointVolume
  let μ' := Measure.pi fun _ : Fin m ↦ pointVolume
  let V := exchangeFillingNativeRoutingValue θ U
  let E := exchangeFillingInputAngularWeight o p H φ j
  let R (x : Fin (m + 1) → OutputPoint) := ENNReal.ofReal (‖V x‖ ^ 2) *
    (if exchangeFillingReadRoute (x a) then 0 else E (exchangeFillingForgetRoute (x a)))
  let _ : IsFiniteMeasure (localExchangeSumVolume L M) := by unfold localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure pointVolume := by unfold exchangeFillingWithSpectatorMeasure; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ OutputPoint) a
  have he : MeasurePreserving e.symm ((pointVolume).prod μ') μ :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ pointVolume) a).symm _
  have hV : Measurable V := measurable_exchangeFillingNativeRoutingValue θ hθ hU
  have hE : Measurable E := measurable_exchangeFillingInputAngularWeight o p H hφ j
  have hRead : Measurable (fun x : Fin (m + 1) → OutputPoint ↦ exchangeFillingReadRoute (x a)) :=
    measurable_exchangeFillingReadRoute.comp (measurable_pi_apply a)
  have hR : Measurable R := (ENNReal.measurable_ofReal.comp (hV.norm.pow_const 2)).mul
    (Measurable.ite (hRead (measurableSet_singleton true)) measurable_const
      (hE.comp (measurable_exchangeFillingForgetRoute.comp (measurable_pi_apply a))))
  have hUpd (t : OutputPoint) (y : Fin m → OutputPoint) :
      Function.update (a.insertNth (α := fun _ : Fin (m + 1) ↦ OutputPoint) (Sum.inr 0) y) a t =
        a.insertNth (α := fun _ : Fin (m + 1) ↦ OutputPoint) t y := by
    funext i
    apply (Fin.forall_iff_succAbove a).mpr _ i
    constructor
    · simp only [Function.update_self, Fin.insertNth_apply_same]
    · intro k
      rw [Function.update_of_ne (a.succAbove_ne k), Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  have hCost : (∫⁻ y, ∫⁻ z, exchangeFillingNativeAngularDensity o p φ a j V (a.insertNth (.inr 0) y) z
      ∂((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 H)) ∂μ') =
      ∫⁻ x, R x ∂μ := by
    rw [← he.map_eq, lintegral_map hR he.measurable]
    have hProd : Measurable (fun z : OutputPoint × (Fin m → OutputPoint) ↦ R (e.symm z)) := hR.comp he.measurable
    rw [lintegral_prod_symm' _ hProd]
    apply lintegral_congr
    intro y
    rw [lintegral_exchangeFillingNativeAngularDensity_eq_living o p hL hM hφ a j V hV _]
    apply lintegral_congr
    intro t
    rw [hUpd]
    let w := a.insertNth (α := fun _ : Fin (m + 1) ↦ OutputPoint) t y
    change _ = ENNReal.ofReal (‖V w‖ ^ 2) *
      (if exchangeFillingReadRoute (w a) then 0 else E (exchangeFillingForgetRoute (w a)))
    rw [show w a = t from Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) ↦ OutputPoint) a t y]
  dsimp only
  rw [hCost]
  exact lintegral_exchangeFillingNativeRouting_retainedObservable θ hθ hPhysical U hU a
    (fun x ↦ E (x a)) (hE.comp (measurable_pi_apply a))

/-- Indicator of the actual rotation collar on the two original tori. -/
def exchangeFillingNativeRotationCollarIndicator (H a b : ℝ) : InputPoint → ℝ≥0∞ :=
  Sum.elim ((localExchangeLift L o ⁻¹' canonicalExchangeCollar H a b).indicator (fun _ ↦ 1))
    ((localExchangeLift M p ⁻¹' canonicalExchangeCollar H a b).indicator (fun _ ↦ 1))

private theorem measurable_exchangeFillingNativeRotationCollarIndicator (H a b : ℝ) :
    Measurable (exchangeFillingNativeRotationCollarIndicator o p H a b) :=
  (measurable_const.indicator ((measurePreserving_localExchangeLift L o).measurable
    (isClosed_canonicalExchangeCollar H a b).measurableSet)).sumElim
    (measurable_const.indicator ((measurePreserving_localExchangeLift M p).measurable
      (isClosed_canonicalExchangeCollar H a b).measurableSet))

/-- The canonical rotation charges only the input mass in its collar,
with the squared reciprocal of the transition width as coefficient. -/
theorem exists_exchangeFillingNativeAngularDensity_canonical_bound :
    ∃ C > (0 : ℝ), ∀ {H α β : ℝ}, H ≤ L.val → H ≤ M.val → α < β →
      ∀ {m : ℕ} (a : Fin (m + 1)) (j : Fin 3)
        (θ : Fin (m + 1) → (Fin (m + 1) → InputPoint) → ℝ), (∀ a, Measurable (θ a)) →
        (∀ x a u, x a = Sum.inl u → θ a x = 0) →
        ∀ (U : (Fin (m + 1) → InputPoint) → ℂ), Measurable U →
        let μin := Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume L M
        let μ' := Measure.pi fun _ : Fin m ↦ pointVolume
        let V := exchangeFillingNativeRoutingValue θ U
        (∫⁻ y, ∫⁻ z, exchangeFillingNativeAngularDensity o p (canonicalExchangeRotationAngle H α β) a j
          V (a.insertNth (.inr 0) y) z
          ∂((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 H)) ∂μ') ≤
          ENNReal.ofReal ((C / (β - α)) ^ 2) *
            ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) *
              exchangeFillingNativeRotationCollarIndicator o p H α β (x a) ∂μin := by
  obtain ⟨C, hC, hGrad⟩ := exists_canonicalExchangeRotationAngle_fderiv_bound
  refine ⟨C, hC, fun {H α β} hL hM hab {m} a j θ hθ hPhysical U hU ↦ ?_⟩
  let φ := canonicalExchangeRotationAngle H α β
  let A := exchangeFillingInputAngularWeight o p H φ j
  let B := exchangeFillingNativeRotationCollarIndicator o p H α β
  let D := ENNReal.ofReal ((C / (β - α)) ^ 2)
  have hφ : ContDiff ℝ 1 φ := (contDiff_canonicalExchangeRotationAngle H α β).of_le (by simp)
  dsimp only
  rw [lintegral_exchangeFillingNativeAngularDensity_eq_input o p hL hM hφ a j θ hθ hPhysical U hU]
  have hWeight (S : SideLength) (c : Torus S) (z : Torus S) :
      (localExchangeCell S c H).indicator (fun x ↦ ENNReal.ofReal
        (fderiv ℝ φ (localExchangeLift S c x) (Pi.single j 1) ^ 2)) z ≤
      D * (localExchangeLift S c ⁻¹' canonicalExchangeCollar H α β).indicator (fun _ ↦ 1) z := by
    by_cases hChart : z ∈ localExchangeCell S c H
    · rw [indicator_of_mem hChart]
      by_cases hCollar : localExchangeLift S c z ∈ canonicalExchangeCollar H α β
      · rw [indicator_of_mem (show z ∈ localExchangeLift S c ⁻¹' canonicalExchangeCollar H α β from hCollar), mul_one]
        apply ENNReal.ofReal_le_ofReal
        have hDir := (fderiv ℝ φ (localExchangeLift S c z)).le_opNorm (Pi.single j (1 : ℝ))
        rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at hDir
        have hDer := hDir.trans (hGrad H α β hab (localExchangeLift S c z))
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hDer 2
      · have h0 : fderiv ℝ φ (localExchangeLift S c z) = 0 :=
          fderiv_canonicalExchangeRotationAngle_eq_zero_off_collar hab hCollar
        simp [h0]
    · rw [indicator_of_notMem hChart]
      exact zero_le
  have hAB (z : InputPoint) : A z ≤ D * B z := by
    cases z with
    | inl z => exact hWeight L o z
    | inr z => exact hWeight M p z
  have hMeas : Measurable (fun x : Fin (m + 1) → InputPoint ↦ ENNReal.ofReal (‖U x‖ ^ 2) * B (x a)) :=
    (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)).mul
      ((measurable_exchangeFillingNativeRotationCollarIndicator o p H α β).comp (measurable_pi_apply a))
  rw [← lintegral_const_mul D hMeas]
  apply lintegral_mono
  intro x
  have hCos : ENNReal.ofReal (Real.cos (θ a x) ^ 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [Real.sin_sq_add_cos_sq (θ a x), sq_nonneg (Real.sin (θ a x))])
  change ENNReal.ofReal (‖U x‖ ^ 2) * A (x a) * ENNReal.ofReal (Real.cos (θ a x) ^ 2) ≤
    D * (ENNReal.ofReal (‖U x‖ ^ 2) * B (x a))
  calc
    _ ≤ ENNReal.ofReal (‖U x‖ ^ 2) * (D * B (x a)) * 1 := by
      gcongr
      exact hAB (x a)
    _ = _ := by rw [mul_one, mul_left_comm]

end
end BoseEinstein
