import BoseEinstein.ExchangeFillingNativeManyChartJointKinetic
import BoseEinstein.ExchangeFillingNativeManyChartPositionLaw
import BoseEinstein.ExchangeFillingNativeKineticBound

/-! The actual simultaneous exchange as a linear isometry of the native Hilbert spaces. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

open private rotateLabel_eq_sum from BoseEinstein.ExchangeFillingNativeManyChartLabelled
open private exchangeFilling_lintegral_norm_sq_toLp from BoseEinstein.ExchangeFillingNativeKineticBound

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "Θ" => Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ
local notation "InWave" => (Fin (m + 1) → InPoint) → ℂ
local notation "Wave" => (Fin (m + 1) → Point) → ℂ

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem rotateLabel_add (a : Fin (m + 1)) (U V : Wave) :
    F.rotateLabel a (U + V) = F.rotateLabel a U + F.rotateLabel a V := by
  funext x
  simp only [Pi.add_apply, rotateLabel_eq_sum, mul_add, Finset.sum_add_distrib]

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem rotateLabel_smul (a : Fin (m + 1)) (k : ℂ) (U : Wave) :
    F.rotateLabel a (k • U) = k • F.rotateLabel a U := by
  funext x
  simp only [Pi.smul_apply, rotateLabel_eq_sum, smul_eq_mul, Finset.mul_sum, mul_left_comm]

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem rotate_add (order : List (Fin (m + 1))) (U V : Wave) :
    F.rotate order (U + V) = F.rotate order U + F.rotate order V := by
  induction order with
  | nil => rfl
  | cons a rest ih =>
    simp only [rotate, List.foldr_cons] at ih ⊢
    rw [ih, F.rotateLabel_add]

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem rotate_smul (order : List (Fin (m + 1))) (k : ℂ) (U : Wave) :
    F.rotate order (k • U) = k • F.rotate order U := by
  induction order with
  | nil => rfl
  | cons a rest ih =>
    simp only [rotate, List.foldr_cons] at ih ⊢
    rw [ih, F.rotateLabel_smul]

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private def jointValueLinear (θ : Θ) : InWave →ₗ[ℂ] Wave where
  toFun := F.jointValue θ
  map_add' U V := by
    have h : routingValue θ (U + V) = routingValue θ U + routingValue θ V := by
      funext z
      simp only [routingValue, Pi.add_apply, mul_add]
    simp only [jointValue, h, F.rotate_add]
  map_smul' k U := by
    have h : routingValue θ (k • U) = k • routingValue θ U := by
      funext z
      simp only [routingValue, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    simp only [jointValue, h, F.rotate_smul, RingHom.id_apply]

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem jointValue_sub (θ : Θ) (U V : InWave) :
    F.jointValue θ (U - V) = F.jointValue θ U - F.jointValue θ V :=
  (F.jointValueLinear θ).map_sub U V

theorem measurable_jointValue (θ : Θ) (hθ : ∀ a, Measurable (θ a)) (U : InWave) (hU : Measurable U) :
    Measurable (F.jointValue θ U) :=
  (F.measurable_lintegral_norm_sq_rotate _ _ (measurable_routingValue θ hθ U hU)).1

theorem lintegral_norm_sq_jointValue (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0) (U : InWave) (hU : Measurable U) :
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue θ U z‖ ^ 2) ∂μ) = ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) ∂ν := by
  unfold jointValue
  rw [(F.measurable_lintegral_norm_sq_rotate _ _ (measurable_routingValue θ hθ U hU)).2]
  simpa only [mul_one] using lintegral_routingValue_forgetObservable θ hθ hPhysical U hU
    (fun _ ↦ 1) measurable_const

private theorem memLp_of_lintegral_norm_sq_lt_top {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    {V : Ω → ℂ} (hV : Measurable V) (hFin : (∫⁻ x, ENNReal.ofReal (‖V x‖ ^ 2) ∂η) < ∞) :
    MemLp V 2 η := by
  apply (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).2
  refine ⟨(hV.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖V _‖ : ℝ))] using hFin

theorem memLp_jointValue (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0) (U : InWave) (hU : Measurable U)
    (hULp : MemLp U 2 ν) : MemLp (F.jointValue θ U) 2 μ := by
  apply memLp_of_lintegral_norm_sq_lt_top (F.measurable_jointValue θ hθ U hU)
  rw [F.lintegral_norm_sq_jointValue θ hθ hPhysical U hU, exchangeFilling_lintegral_norm_sq_toLp hULp]
  exact ENNReal.ofReal_lt_top

private theorem jointValue_ae_congr (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0) {U V : InWave}
    (hU : Measurable U) (hV : Measurable V) (hUV : U =ᵐ[ν] V) :
    F.jointValue θ U =ᵐ[μ] F.jointValue θ V := by
  have hZero : (∫⁻ z, ENNReal.ofReal (‖F.jointValue θ (U - V) z‖ ^ 2) ∂μ) = 0 := by
    rw [F.lintegral_norm_sq_jointValue θ hθ hPhysical _ (hU.sub hV), ← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [hUV] with x hx
    simp [hx]
  have hMeas : Measurable (fun z ↦ ENNReal.ofReal (‖F.jointValue θ (U - V) z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((F.measurable_jointValue θ hθ _ (hU.sub hV)).norm.pow_const 2)
  filter_upwards [(lintegral_eq_zero_iff hMeas).mp hZero] with z hz
  simpa [F.jointValue_sub, sub_eq_zero] using hz

/-- The linear isometry on actual native independent input and output product volumes. -/
def jointIsometry (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap :=
    { toFun := fun u ↦ (F.memLp_jointValue θ hθ hPhysical u (Lp.stronglyMeasurable u).measurable (Lp.memLp u)).toLp _
      map_add' := by
        intro u v
        let h (w : Lp ℂ 2 ν) := F.memLp_jointValue θ hθ hPhysical w (Lp.stronglyMeasurable w).measurable (Lp.memLp w)
        have he := F.jointValue_ae_congr θ hθ hPhysical (Lp.stronglyMeasurable (u + v)).measurable
          ((Lp.stronglyMeasurable u).measurable.add (Lp.stronglyMeasurable v).measurable) (Lp.coeFn_add u v)
        apply Lp.ext
        filter_upwards [(h (u + v)).coeFn_toLp, (h u).coeFn_toLp, (h v).coeFn_toLp,
          Lp.coeFn_add ((h u).toLp _) ((h v).toLp _), he] with z huv hu hv hSum he
        change (h (u + v)).toLp _ z = ((h u).toLp _ + (h v).toLp _) z
        rw [huv, hSum, he]
        simp only [Pi.add_apply, hu, hv]
        exact congrFun ((F.jointValueLinear θ).map_add u v) z
      map_smul' := by
        intro k u
        let h (w : Lp ℂ 2 ν) := F.memLp_jointValue θ hθ hPhysical w (Lp.stronglyMeasurable w).measurable (Lp.memLp w)
        have he := F.jointValue_ae_congr θ hθ hPhysical (Lp.stronglyMeasurable (k • u)).measurable
          ((Lp.stronglyMeasurable u).measurable.const_smul k) (Lp.coeFn_smul k u)
        apply Lp.ext
        filter_upwards [(h (k • u)).coeFn_toLp, (h u).coeFn_toLp,
          Lp.coeFn_smul k ((h u).toLp _), he] with z hku hu hMul he
        change (h (k • u)).toLp _ z = (k • (h u).toLp _) z
        rw [hku, hMul, he]
        simp only [Pi.smul_apply, hu]
        exact congrFun ((F.jointValueLinear θ).map_smul k u) z }
  norm_map' u := by
    let h := F.memLp_jointValue θ hθ hPhysical u (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
    change ‖h.toLp _‖ = ‖u‖
    have he := F.lintegral_norm_sq_jointValue θ hθ hPhysical u (Lp.stronglyMeasurable u).measurable
    rw [exchangeFilling_lintegral_norm_sq_toLp h, exchangeFilling_lintegral_norm_sq_toLp (Lp.memLp u),
      Lp.toLp_coeFn] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((ENNReal.ofReal_eq_ofReal_iff
      (sq_nonneg _) (sq_nonneg _)).mp he)

/-- The Hilbert space isometry agrees with the actual screened and rotated representative. -/
theorem jointIsometry_ae (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0) (u : Lp ℂ 2 ν) (U : InWave)
    (hU : Measurable U) (hu : u =ᵐ[ν] U) :
    F.jointIsometry θ hθ hPhysical u =ᵐ[μ] F.jointValue θ U := by
  let h := F.memLp_jointValue θ hθ hPhysical u (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
  exact h.coeFn_toLp.trans (F.jointValue_ae_congr θ hθ hPhysical (Lp.stronglyMeasurable u).measurable hU hu)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
