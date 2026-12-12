import BoseEinstein.ExchangeFillingNativeManyChartPositionLaw
import BoseEinstein.ExchangeFillingNativeManyChartJointKinetic

/-! Exact simultaneous readout of configuration tests supported on deterministic exchanges. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private coefficient destination rotateLabel_eq_sum from BoseEinstein.ExchangeFillingNativeManyChartLabelled

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M

/-- The position features are read identically across every nonzero native
transition. Thus an arbitrary joint multiplier transfers through the rotations. -/
theorem rotate_mul_feature {ι A : Type*} [DecidableEq ι]
    (fi fo : Point → A)
    (hFeature : ∀ y k, coefficient F k y ≠ 0 → fi (destination F k y) = fo y)
    (g : (ι → A) → ℂ) (U : (ι → Point) → ℂ) (order : List ι) (hOrder : order.Nodup)
    (x : ι → Point) :
    F.rotate order (fun y ↦ g (fun a ↦ fi (y a)) * U y) x =
      g (fun a ↦ if a ∈ order then fo (x a) else fi (x a)) * F.rotate order U x := by
  induction order generalizing x with
  | nil => simp [rotate]
  | cons a order ih =>
    have hNot := (List.nodup_cons.mp hOrder).1
    have hTail := (List.nodup_cons.mp hOrder).2
    simp only [rotate, List.foldr_cons] at ih ⊢
    rw [rotateLabel_eq_sum, rotateLabel_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : coefficient F k (x a) = 0
    · simp only [hk, zero_mul, mul_zero]
    let y := Function.update x a (destination F k (x a))
    rw [ih hTail y]
    have hg : (fun b ↦ if b ∈ order then fo (y b) else fi (y b)) =
        fun b ↦ if b ∈ a :: order then fo (x b) else fi (x b) := by
      funext b
      by_cases hb : b = a
      · subst b
        simpa only [hNot, List.mem_cons_self, ite_false, ite_true, y, Function.update_self] using hFeature (x a) k hk
      · simp only [List.mem_cons, hb, false_or, y, Function.update_of_ne hb]
    rw [hg]
    ring

section Measured

variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable {m : ℕ} {A : Type*} [MeasurableSpace A]

local notation "μ" => Measure.pi (fun _ : Fin (m + 1) ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)

set_option maxHeartbeats 1600000 in
/-- The complete upper rotation preserves the exact joint law of features
whose support is transported by every nonzero branch. -/
theorem lintegral_rotate_feature
    (fi fo : Point → A) (hfi : Measurable fi)
    (hFeature : ∀ y k, coefficient F k y ≠ 0 → fi (destination F k y) = fo y)
    (U : (Fin (m + 1) → Point) → ℂ) (hU : Measurable U)
    (G : (Fin (m + 1) → A) → ℝ) (hG : Measurable G) (hG₀ : ∀ z, 0 ≤ G z) :
    (∫⁻ z, ENNReal.ofReal (‖F.rotate (List.finRange (m + 1)) U z‖ ^ 2) *
      ENNReal.ofReal (G (fun a ↦ fo (z a))) ∂μ) =
    ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * ENNReal.ofReal (G (fun a ↦ fi (z a))) ∂μ := by
  let order := List.finRange (m + 1)
  let g (z : Fin (m + 1) → A) : ℂ := Real.sqrt (G z)
  let V (z : Fin (m + 1) → Point) := g (fun a ↦ fi (z a)) * U z
  have hV : Measurable V :=
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
      (hG.comp (Measurable.of_eval (fun a ↦ hfi.comp (measurable_pi_apply a)))))).mul hU
  have hRot (z : Fin (m + 1) → Point) : F.rotate order V z =
      g (fun a ↦ fo (z a)) * F.rotate order U z := by
    simpa only [order, List.mem_finRange, ite_true] using F.rotate_mul_feature fi fo hFeature g U order
      (List.nodup_finRange _) z
  have hSq (z : Fin (m + 1) → A) : ‖g z‖ ^ 2 = G z := by
    simp only [g, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hG₀ z)]
  have hNorm (z : Fin (m + 1) → A) (w : ℂ) :
      ENNReal.ofReal (‖g z * w‖ ^ 2) = ENNReal.ofReal (‖w‖ ^ 2) * ENNReal.ofReal (G z) := by
    rw [norm_mul, mul_pow, hSq, ENNReal.ofReal_mul (hG₀ z), mul_comm]
  calc
    _ = ∫⁻ z, ENNReal.ofReal (‖F.rotate order V z‖ ^ 2) ∂μ :=
      lintegral_congr (fun z ↦ by rw [hRot, hNorm])
    _ = ∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) ∂μ :=
      (F.measurable_lintegral_norm_sq_rotate order V hV).2
    _ = _ := lintegral_congr (fun z ↦ hNorm _ _)

/-- For features independent of the discard tag on input, the joint
measured law goes all the way back to the original unscreened input. -/
theorem lintegral_jointValue_feature
    (fi : InputPoint → A) (fo : Point → A) (hfi : Measurable fi)
    (hFeature : ∀ y k, coefficient F k y ≠ 0 → fi (forgetRoute (destination F k y)) = fo y)
    (θ : Fin (m + 1) → (Fin (m + 1) → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : Measurable U)
    (G : (Fin (m + 1) → A) → ℝ) (hG : Measurable G) (hG₀ : ∀ z, 0 ≤ G z) :
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue θ U z‖ ^ 2) * ENNReal.ofReal (G (fun a ↦ fo (z a))) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * ENNReal.ofReal (G (fun a ↦ fi (z a))) ∂ν := by
  rw [jointValue, F.lintegral_rotate_feature (fi ∘ forgetRoute) fo (hfi.comp measurable_forgetRoute)
    hFeature (routingValue θ U) (measurable_routingValue θ hθ U hU) G hG hG₀]
  exact lintegral_routingValue_forgetObservable θ hθ hPhysical U hU _
    (ENNReal.measurable_ofReal.comp (hG.comp (Measurable.of_eval (fun a ↦ hfi.comp (measurable_pi_apply a)))))

end Measured
end
end ExchangeFillingNativeChartFamily
end BoseEinstein
