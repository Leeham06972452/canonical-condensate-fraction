import BoseEinstein.ExchangeFillingNativeOneLabelExterior

/-! Integrate the exact native one-label kinetic balance over both tori. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))
private abbrev chartVolume (H : ℝ) : Measure (Fin 3 → ℝ) :=
  (volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 H)
local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 850000 in
private theorem lintegral_exchangeFillingOneLabel_split {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (f : Point → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂pointVolume) =
      (∫⁻ z, (f (Sum.inl (Sum.inl (localExchangeProject L o z))) +
        f (Sum.inl (Sum.inr (localExchangeProject M p z)))) ∂(chartVolume H)) +
        ((∫⁻ x, f (Sum.inl (Sum.inl x)) ∂(volume.restrict (localExchangeCell L o H)ᶜ)) +
          (∫⁻ y, f (Sum.inl (Sum.inr y)) ∂(volume.restrict (localExchangeCell M p H)ᶜ)) +
          (∫⁻ y, f (Sum.inr y) ∂volume)) := by
  let fL (z : Torus L) := f (Sum.inl (Sum.inl z))
  let fM (z : Torus M) := f (Sum.inl (Sum.inr z))
  have hF : Measurable (fun t : Torus L ⊕ Torus M ↦ f (Sum.inl t)) := hf.comp measurable_inl
  have hfL : Measurable fL := hF.comp measurable_inl
  have hfM : Measurable fM := hF.comp measurable_inr
  unfold exchangeFillingWithSpectatorMeasure localExchangeSumVolume
  rw [lintegral_add_measure, lintegral_map hf measurable_inl, lintegral_map hf measurable_inr,
    lintegral_add_measure, lintegral_map hF measurable_inl, lintegral_map hF measurable_inr]
  have hLsplit := lintegral_add_measure fL ((volume : Measure (Torus L)).restrict (localExchangeCell L o H))
    ((volume : Measure (Torus L)).restrict (localExchangeCell L o H)ᶜ)
  have hMsplit := lintegral_add_measure fM ((volume : Measure (Torus M)).restrict (localExchangeCell M p H))
    ((volume : Measure (Torus M)).restrict (localExchangeCell M p H)ᶜ)
  rw [Measure.restrict_add_restrict_compl (measurableSet_localExchangeCell L o H)] at hLsplit
  rw [Measure.restrict_add_restrict_compl (measurableSet_localExchangeCell M p H)] at hMsplit
  have hLchart := measurePreserving_localExchangeProject_restrict L o hL
  have hMchart := measurePreserving_localExchangeProject_restrict M p hM
  have hFChart : Measurable (fun z ↦ fL (localExchangeProject L o z)) := hfL.comp hLchart.measurable
  change (∫⁻ z, fL z ∂volume) + (∫⁻ z, fM z ∂volume) + _ =
    (∫⁻ z, fL (localExchangeProject L o z) + fM (localExchangeProject M p z) ∂(chartVolume H)) + _
  rw [hLsplit, hMsplit, ← hLchart.map_eq, ← hMchart.map_eq,
    lintegral_map hfL hLchart.measurable, lintegral_map hfM hMchart.measurable,
    lintegral_add_left hFChart]
  dsimp only [fL, fM, chartVolume]
  abel

omit [Fintype ι] in
private theorem measurable_exchangeFillingUpdatePoint (a : ι) :
    Measurable (fun zx : (ι → Point) × Point ↦ Function.update zx.1 a zx.2) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i = a
  · subst i
    simpa only [Function.update_self] using
      (measurable_snd : Measurable (Prod.snd : (ι → Point) × Point → Point))
  · simp only [Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp measurable_fst

/-- The exact angular kinetic correction at one common-chart position
for the two matching physical and auxiliary slots. -/
def exchangeFillingNativeAngularDensity (φ : (Fin 3 → ℝ) → ℝ) (a : ι) (j : Fin 3)
    (U : (ι → Point) → ℂ) (x : ι → Point) (z : Fin 3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (fderiv ℝ φ z (Pi.single j 1) ^ 2 *
    (‖U (exchangeFillingOneLabelProjected o p a x false z)‖ ^ 2 +
      ‖U (exchangeFillingOneLabelProjected o p a x true z)‖ ^ 2))

omit [Fintype ι] in
private theorem measurable_exchangeFillingNativeAngularDensity {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (a : ι) (j : Fin 3) {U : (ι → Point) → ℂ} (hU : Measurable U) :
    Measurable (fun xz : (ι → Point) × (Fin 3 → ℝ) ↦
      exchangeFillingNativeAngularDensity o p φ a j U xz.1 xz.2) := by
  have hGrad : Measurable (fun z ↦ fderiv ℝ φ z (Pi.single j 1)) :=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  have hBranchL : Measurable (fun xz : (ι → Point) × (Fin 3 → ℝ) ↦
      exchangeFillingOneLabelProjected o p a xz.1 false xz.2) :=
    (measurable_exchangeFillingUpdatePoint a).comp
      (measurable_fst.prodMk ((measurable_inl.comp (measurable_inl.comp
        (continuous_localExchangeProject L o).measurable)).comp measurable_snd))
  have hBranchM : Measurable (fun xz : (ι → Point) × (Fin 3 → ℝ) ↦
      exchangeFillingOneLabelProjected o p a xz.1 true xz.2) :=
    (measurable_exchangeFillingUpdatePoint a).comp
      (measurable_fst.prodMk ((measurable_inl.comp (measurable_inr.comp
        (continuous_localExchangeProject M p).measurable)).comp measurable_snd))
  exact ENNReal.measurable_ofReal.comp (((hGrad.comp measurable_snd).pow_const 2).mul
    (((hU.comp hBranchL).norm.pow_const 2).add ((hU.comp hBranchM).norm.pow_const 2)))

set_option maxHeartbeats 1250000 in
/-- The exact native directional kinetic energy after rotating one label,
integrated over its full three-species volume at fixed spectator positions. -/
theorem lintegral_exchangeFillingOneLabelKinetic {H δ : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hδ : 0 < δ)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (a : ι) (j : Fin 3) (x : ι → Point) (U : (ι → Point) → ℂ)
    (hU : ExchangeFillingChartSmooth o p p U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingPhysicalTag ∘ x) ≠ n → U x = 0) :
    (∫⁻ t, ENNReal.ofReal (‖exchangeFillingDirectionalDerivative a j
      (exchangeFillingPointwiseChartStep o p H φ a U) (Function.update x a t)‖ ^ 2) ∂pointVolume) =
      (∫⁻ t, ENNReal.ofReal (‖exchangeFillingDirectionalDerivative a j U (Function.update x a t)‖ ^ 2)
        ∂pointVolume) +
        ∫⁻ z, exchangeFillingNativeAngularDensity o p φ a j U x z ∂(chartVolume H) := by
  let V := exchangeFillingPointwiseChartStep o p H φ a U
  have hV : ExchangeFillingChartSmooth o p p V :=
    exchangeFillingPointwiseChartStep_smooth o p p hδ hL hM hφ hSupport a hU
  let K (F : (ι → Point) → ℂ) (t : Point) := ENNReal.ofReal
    (‖exchangeFillingDirectionalDerivative a j F (Function.update x a t)‖ ^ 2)
  have hUpd : Measurable (fun t : Point ↦ Function.update x a t) :=
    (measurable_exchangeFillingUpdatePoint a).comp (measurable_const.prodMk measurable_id)
  have hK {F : (ι → Point) → ℂ} (hF : ExchangeFillingChartSmooth o p p F) : Measurable (K F) :=
    ENNReal.measurable_ofReal.comp (((measurable_exchangeFillingDirectionalDerivative o p hF a j).comp hUpd).norm.pow_const 2)
  have hC (z : Fin 3 → ℝ) (hz : ∀ k, z k ∈ Ioo 0 H) :
      K V (Sum.inl (Sum.inl (localExchangeProject L o z))) +
        K V (Sum.inl (Sum.inr (localExchangeProject M p z))) =
      K U (Sum.inl (Sum.inl (localExchangeProject L o z))) +
        K U (Sum.inl (Sum.inr (localExchangeProject M p z))) +
        exchangeFillingNativeAngularDensity o p φ a j U x z := by
    have h := exchangeFillingOneLabelKinetic_eq_on_chart o p hL hM (hφ.of_le (by simp)) a j x U hU n hNum z hz
    unfold K exchangeFillingNativeAngularDensity
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
    exact congrArg ENNReal.ofReal h
  have hChart := lintegral_congr_ae ((ae_exchangeFillingChartInterior H).mono hC)
  have hMeas : Measurable (fun z : Fin 3 → ℝ ↦ K U (Sum.inl (Sum.inl (localExchangeProject L o z))) +
      K U (Sum.inl (Sum.inr (localExchangeProject M p z)))) :=
    ((hK hU).comp ((measurable_inl.comp measurable_inl).comp (continuous_localExchangeProject L o).measurable)).add
      ((hK hU).comp ((measurable_inl.comp measurable_inr).comp (continuous_localExchangeProject M p).measurable))
  have hExtL : (∫⁻ t, K V (Sum.inl (Sum.inl t)) ∂(volume.restrict (localExchangeCell L o H)ᶜ)) =
      ∫⁻ t, K U (Sum.inl (Sum.inl t)) ∂(volume.restrict (localExchangeCell L o H)ᶜ) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_localExchangeCell L o H).compl] with y hy
    change y ∉ localExchangeCell L o H at hy
    unfold K V
    rw [exchangeFillingOneLabelDerivative_eq_exterior_physical o p hL hδ hSupport a j x U hy]
  have hExtM : (∫⁻ t, K V (Sum.inl (Sum.inr t)) ∂(volume.restrict (localExchangeCell M p H)ᶜ)) =
      ∫⁻ t, K U (Sum.inl (Sum.inr t)) ∂(volume.restrict (localExchangeCell M p H)ᶜ) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_localExchangeCell M p H).compl] with y hy
    change y ∉ localExchangeCell M p H at hy
    unfold K V
    rw [exchangeFillingOneLabelDerivative_eq_exterior_auxiliary o p hM hδ hSupport a j x U hy]
  have hDisc : (∫⁻ t, K V (Sum.inr t) ∂volume) = ∫⁻ t, K U (Sum.inr t) ∂volume := by
    apply lintegral_congr
    intro y
    unfold K V
    rw [exchangeFillingOneLabelDerivative_eq_discarded o p H φ a j x U y]
  change (∫⁻ t, K V t ∂pointVolume) = (∫⁻ t, K U t ∂pointVolume) + _
  rw [lintegral_exchangeFillingOneLabel_split o p hL hM (K V) (hK hV),
    lintegral_exchangeFillingOneLabel_split o p hL hM (K U) (hK hU),
    hExtL, hExtM, hDisc, hChart, lintegral_add_left hMeas]
  ac_rfl

set_option maxHeartbeats 1500000 in
/-- The native rotation has the exact full product-volume kinetic
balance in each direction on the smooth form core. Other labels remain
inside the spectator integral. -/
theorem lintegral_exchangeFillingNativeRotationKinetic {H δ : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hδ : 0 < δ)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    {m : ℕ} (a : Fin (m + 1)) (j : Fin 3) (U : (Fin (m + 1) → Point) → ℂ)
    (hU : ExchangeFillingChartSmooth o p p U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingPhysicalTag ∘ x) ≠ n → U x = 0)
    (order : List (Fin (m + 1))) (hOrder : order.Nodup) (ha : a ∈ order) :
    let μ := Measure.pi fun _ : Fin (m + 1) ↦ pointVolume
    let μ' := Measure.pi fun _ : Fin m ↦ pointVolume
    (∫⁻ x, ENNReal.ofReal (‖exchangeFillingDirectionalDerivative a j
      (exchangeFillingPointwiseChartRotation o p H φ order U) x‖ ^ 2) ∂μ) =
      (∫⁻ x, ENNReal.ofReal (‖exchangeFillingDirectionalDerivative a j U x‖ ^ 2) ∂μ) +
      ∫⁻ y, ∫⁻ z, exchangeFillingNativeAngularDensity o p φ a j U (a.insertNth (.inr 0) y) z
        ∂(chartVolume H) ∂μ' := by
  let μ := Measure.pi fun _ : Fin (m + 1) ↦ pointVolume
  let μ' := Measure.pi fun _ : Fin m ↦ pointVolume
  let V := exchangeFillingPointwiseChartStep o p H φ a U
  let K (V' : (Fin (m + 1) → Point) → ℂ) (x : Fin (m + 1) → Point) :=
    ENNReal.ofReal (‖exchangeFillingDirectionalDerivative a j V' x‖ ^ 2)
  let A (y : Fin m → Point) (z : Fin 3 → ℝ) :=
    exchangeFillingNativeAngularDensity o p φ a j U (a.insertNth (.inr 0) y) z
  let _ : IsFiniteMeasure (localExchangeSumVolume L M) := by unfold localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure pointVolume := by unfold exchangeFillingWithSpectatorMeasure; infer_instance
  have hV : ExchangeFillingChartSmooth o p p V :=
    exchangeFillingPointwiseChartStep_smooth o p p hδ hL hM hφ hSupport a hU
  have hK {F : (Fin (m + 1) → Point) → ℂ} (hF : ExchangeFillingChartSmooth o p p F) :
      Measurable (K F) := ENNReal.measurable_ofReal.comp
    ((measurable_exchangeFillingDirectionalDerivative o p hF a j).norm.pow_const 2)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Point) a
  have he : MeasurePreserving e.symm ((pointVolume).prod μ') μ :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ pointVolume) a).symm _
  have hUpd (t : Point) (y : Fin m → Point) :
      Function.update (a.insertNth (α := fun _ : Fin (m + 1) ↦ Point) (Sum.inr 0) y) a t =
        a.insertNth (α := fun _ : Fin (m + 1) ↦ Point) t y := by
    funext i
    apply (Fin.forall_iff_succAbove a).mpr _ i
    constructor
    · simp only [Function.update_self, Fin.insertNth_apply_same]
    · intro k
      rw [Function.update_of_ne (a.succAbove_ne k), Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  have hSplit (f : (Fin (m + 1) → Point) → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, f x ∂μ) = ∫⁻ y, ∫⁻ t, f (a.insertNth t y) ∂pointVolume ∂μ' := by
    rw [← he.map_eq, lintegral_map hf he.measurable]
    have hF : Measurable (fun z : Point × (Fin m → Point) ↦ f (e.symm z)) := hf.comp he.measurable
    rw [lintegral_prod_symm' _ hF]
    rfl
  have hKin (y : Fin m → Point) :
      (∫⁻ t, K V (a.insertNth t y) ∂pointVolume) =
        (∫⁻ t, K U (a.insertNth t y) ∂pointVolume) + ∫⁻ z, A y z ∂(chartVolume H) := by
    have h := lintegral_exchangeFillingOneLabelKinetic o p hL hM hδ hφ hSupport a j
      (a.insertNth (Sum.inr 0) y) U hU n hNum
    simp_rw [hUpd] at h
    exact h
  have hMeasK : Measurable (fun y : Fin m → Point ↦ ∫⁻ t, K U (a.insertNth t y) ∂pointVolume) := by
    apply Measurable.lintegral_prod_right
    exact (hK hU).comp (he.measurable.comp measurable_swap)
  dsimp only
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  rw [lintegral_exchangeFillingDirectionalDerivative_smooth_eq_oneLabel o p hδ hL hM hφ hSupport j U hU order hOrder ha]
  simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
  change (∫⁻ x, K V x ∂μ) = (∫⁻ x, K U x ∂μ) + ∫⁻ y, ∫⁻ z, A y z ∂(chartVolume H) ∂μ'
  rw [hSplit (K V) (hK hV), hSplit (K U) (hK hU)]
  simp_rw [hKin]
  rw [lintegral_add_left hMeasK]

end
end BoseEinstein
