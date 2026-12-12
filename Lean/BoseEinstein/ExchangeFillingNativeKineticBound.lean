import BoseEinstein.ExchangeFillingNativeJointKinetic

/-! Uniform graph-norm estimate for the actual native exchange. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

open private lintegral_exchangeFillingOneLabel_split
  from BoseEinstein.ExchangeFillingNativeOneLabelIntegral

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "InPoint" => Torus L ⊕ Torus M
local notation "OutPoint" => ExchangeFillingChartPoint L M M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))

private theorem exchangeFilling_lintegral_norm_sq_toLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Ω → ℂ} (hF : MemLp F 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖hF.toLp F‖ ^ 2) := by
  rw [norm_toLp_complex_sq hF, ofReal_integral_eq_lintegral_ofReal
    (hF.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private theorem lintegral_exchangeFillingAngularDensity_le {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) {m : ℕ} (a : Fin (m + 1)) (j : Fin 3)
    (φ : (Fin 3 → ℝ) → ℝ) (U : (Fin (m + 1) → OutPoint) → ℂ)
    (hU : Measurable U) {C : ℝ}
    (hC : ∀ z ∈ localHalfOpenCube 0 H, fderiv ℝ φ z (Pi.single j 1) ^ 2 ≤ C) :
    (∫⁻ y : Fin m → OutPoint, ∫⁻ z,
      exchangeFillingNativeAngularDensity o p φ a j U (a.insertNth (.inr 0) y) z
      ∂(volume.restrict (localHalfOpenCube 0 H)) ∂(Measure.pi fun _ ↦ pointVolume)) ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) ∂(Measure.pi fun _ ↦ pointVolume) := by
  let μ := Measure.pi fun _ : Fin (m + 1) ↦ pointVolume
  let μ' := Measure.pi fun _ : Fin m ↦ pointVolume
  let ρ := (volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 H)
  let F (x : Fin (m + 1) → OutPoint) := ENNReal.ofReal (‖U x‖ ^ 2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)
  let G (y : Fin m → OutPoint) (z : Fin 3 → ℝ) :=
    F (a.insertNth (.inl (.inl (localExchangeProject L o z))) y) +
      F (a.insertNth (.inl (.inr (localExchangeProject M p z))) y)
  have hUpd (y : Fin m → OutPoint) (t : OutPoint) :
      Function.update (a.insertNth (α := fun _ : Fin (m + 1) ↦ OutPoint) (.inr 0) y) a t =
        a.insertNth (α := fun _ : Fin (m + 1) ↦ OutPoint) t y := by
    funext i
    apply (Fin.forall_iff_succAbove a).mpr _ i
    constructor
    · simp
    · intro b
      rw [Function.update_of_ne (a.succAbove_ne b), Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  let _ : IsFiniteMeasure (localExchangeSumVolume L M) := by unfold localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure pointVolume := by unfold exchangeFillingWithSpectatorMeasure; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ OutPoint) a
  have he : MeasurePreserving e.symm ((pointVolume).prod μ') μ :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ pointVolume) a).symm _
  have hSection (y : Fin m → OutPoint) : Measurable (fun t : OutPoint ↦ F (a.insertNth t y)) :=
    hF.comp (he.measurable.comp (measurable_id.prodMk measurable_const))
  calc
    _ ≤ ∫⁻ y, ∫⁻ z, ENNReal.ofReal C * G y z ∂ρ ∂μ' := by
      apply lintegral_mono
      intro y
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin 3 → ℝ))) (measurableSet_localHalfOpenCube _ _)]
        with z hz
      unfold exchangeFillingNativeAngularDensity exchangeFillingOneLabelProjected G F
      rw [hUpd, hUpd, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      simp only [exchangeFillingChartProject]
      gcongr
      exact hC z hz
    _ = ENNReal.ofReal C * ∫⁻ y, ∫⁻ z, G y z ∂ρ ∂μ' := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      gcongr 1
      have hFubini : (∫⁻ x, F x ∂μ) = ∫⁻ y, ∫⁻ t, F (a.insertNth t y) ∂pointVolume ∂μ' := by
        rw [← he.map_eq, lintegral_map hF he.measurable]
        have hComp : Measurable (fun z : OutPoint × (Fin m → OutPoint) ↦ F (e.symm z)) :=
          hF.comp he.measurable
        rw [lintegral_prod_symm' _ hComp]
        rfl
      change _ ≤ ∫⁻ x, F x ∂μ
      rw [hFubini]
      apply lintegral_mono
      intro y
      dsimp only
      rw [lintegral_exchangeFillingOneLabel_split o p hL hM _ (hSection y)]
      exact le_self_add

/-- Bounded angular derivatives make the actual native exchange bounded
in each directional graph norm, uniformly over all smooth inputs in the
same physical number sector. -/
theorem norm_sq_exchangeFillingNativeJointDerivative_toLp_le {H δ : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hδ : 0 < δ)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    {m : ℕ} (a : Fin (m + 1)) (j : Fin 3)
    (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ)
    (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (Fin (m + 1) → InPoint) → ℂ) (hU : ExchangeFillingInputSmooth o p U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n → U x = 0)
    (order : List (Fin (m + 1))) (hOrder : order.Nodup) (ha : a ∈ order)
    {Cs Cr : ℝ} (hCs : 0 ≤ Cs) (hCr : 0 ≤ Cr)
    (hs : ∀ x, (∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2) ≤ Cs)
    (hr : ∀ z ∈ localHalfOpenCube 0 H, fderiv ℝ φ z (Pi.single j 1) ^ 2 ≤ Cr)
    (hULp : MemLp U 2 (Measure.pi fun _ ↦ localExchangeSumVolume L M))
    (hDU : MemLp (exchangeFillingInputDirectionalDerivative a j U) 2
      (Measure.pi fun _ ↦ localExchangeSumVolume L M)) :
    let W := exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ U)
    let hW := exchangeFillingPointwiseChartRotation_smooth o p p hδ hL hM hφ hSupport order
      (exchangeFillingNativeRoutingValue_smooth o p hθ hU)
    let hD := memLp_exchangeFillingDirectionalDerivative o p hW a j
    ‖hD.toLp (exchangeFillingDirectionalDerivative a j W)‖ ^ 2 ≤
      ‖hDU.toLp (exchangeFillingInputDirectionalDerivative a j U)‖ ^ 2 +
        (Cs + Cr) * ‖hULp.toLp U‖ ^ 2 := by
  intro W hW hD
  let V := exchangeFillingNativeRoutingValue θ U
  let μ := Measure.pi fun _ : Fin (m + 1) ↦ pointVolume
  let ν := Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume L M
  let D := exchangeFillingInputDirectionalDerivative a j U
  have hVSmooth : ExchangeFillingChartSmooth o p p V := exchangeFillingNativeRoutingValue_smooth o p hθ hU
  have hVMeas : Measurable V := measurable_exchangeFillingChartFunction o p
    fun s ↦ (hVSmooth s).continuous.measurable
  let E : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    exchangeFillingNativeRouting volume volume θ (hθ.measurable o p) hPhysical
  have hEq : E (hULp.toLp U) =ᵐ[μ] V := exchangeFillingNativeRouting_ae volume volume θ
    (hθ.measurable o p) hPhysical _ U hULp.coeFn_toLp
  have hVLp : MemLp V 2 μ := (Lp.memLp (E (hULp.toLp U))).ae_eq hEq
  have hVNorm : ‖hVLp.toLp V‖ = ‖hULp.toLp U‖ := by
    rw [show hVLp.toLp V = E (hULp.toLp U) from Lp.ext (hVLp.coeFn_toLp.trans hEq.symm), E.norm_map]
  have hS : (∫⁻ x, ENNReal.ofReal (‖D x‖ ^ 2 +
      (∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2) * ‖U x‖ ^ 2) ∂ν) ≤
        ENNReal.ofReal (‖hDU.toLp D‖ ^ 2) + ENNReal.ofReal (Cs * ‖hULp.toLp U‖ ^ 2) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (‖D x‖ ^ 2) + ENNReal.ofReal Cs * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← ENNReal.ofReal_mul hCs, ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hCs (sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (hs x) (sq_nonneg _)))
      _ = _ := by
        have hDMeas : AEMeasurable (fun x ↦ ENNReal.ofReal (‖D x‖ ^ 2)) ν :=
          ENNReal.measurable_ofReal.comp_aemeasurable (hDU.aestronglyMeasurable.norm.aemeasurable.pow_const 2)
        rw [lintegral_add_left' hDMeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            exchangeFilling_lintegral_norm_sq_toLp hDU,
            exchangeFilling_lintegral_norm_sq_toLp hULp, ← ENNReal.ofReal_mul hCs]
  have hR := lintegral_exchangeFillingAngularDensity_le o p hL hM a j φ V hVMeas hr
  rw [exchangeFilling_lintegral_norm_sq_toLp hVLp, hVNorm, ← ENNReal.ofReal_mul hCr] at hR
  have hBalance := lintegral_exchangeFillingNativeJointKinetic o p hL hM hδ hφ hSupport a j θ hθ
    hPhysical U hU n hNum order hOrder ha
  dsimp only at hBalance
  change (∫⁻ x, ENNReal.ofReal (‖exchangeFillingDirectionalDerivative a j W x‖ ^ 2) ∂μ) = _ at hBalance
  rw [exchangeFilling_lintegral_norm_sq_toLp hD] at hBalance
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [hBalance, add_mul, ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc]
  exact add_le_add hS hR

end
end BoseEinstein
