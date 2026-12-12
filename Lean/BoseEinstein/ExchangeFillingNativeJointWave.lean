import BoseEinstein.ExchangeFillingNativeRoutingWave
import BoseEinstein.ExchangeFillingLabelledSmoothWave

/-! The native labelled screening and rotation on a common chart. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

/-- Physical and auxiliary positions on their own translated covers. -/
def exchangeFillingInputProject : Bool → (Fin 3 → ℝ) → Torus L ⊕ Torus M
  | false, x => .inl (localExchangeProject L o x)
  | true, x => .inr (localExchangeProject M p x)

/-- A wave on a fixed input species assignment has a smooth lift. -/
def ExchangeFillingInputSmooth (U : (ι → Torus L ⊕ Torus M) → ℂ) : Prop :=
  ∀ s : ι → Bool, ContDiff ℝ smoothOrder (fun X : ι → Fin 3 → ℝ ↦
    U (fun i ↦ exchangeFillingInputProject o p (s i) (X i)))

/-- The screening angles have smooth lifts on each input species assignment. -/
def ExchangeFillingScreenAnglesSmooth (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) : Prop :=
  ∀ (s : ι → Bool) a, ContDiff ℝ smoothOrder (fun X : ι → Fin 3 → ℝ ↦
    θ a (fun i ↦ exchangeFillingInputProject o p (s i) (X i)))

omit [DecidableEq ι] in
/-- The native screen preserves branchwise smoothness because each
routing component is the product of smooth sine and cosine factors. -/
theorem exchangeFillingNativeRoutingValue_smooth
    {θ : ι → (ι → Torus L ⊕ Torus M) → ℝ}
    (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    {U : (ι → Torus L ⊕ Torus M) → ℂ} (hU : ExchangeFillingInputSmooth o p U) :
    ExchangeFillingChartSmooth o p p (exchangeFillingNativeRoutingValue θ U) := by
  intro s
  let src (i : ι) := (s i).getD true
  let d (i : ι) := (s i).isNone
  let x (X : ι → Fin 3 → ℝ) (i : ι) := exchangeFillingInputProject o p (src i) (X i)
  let z (X : ι → Fin 3 → ℝ) (i : ι) := exchangeFillingChartProject o p p (s i) (X i)
  have hx (X : ι → Fin 3 → ℝ) : (fun i ↦ exchangeFillingForgetRoute (z X i)) = x X := by
    funext i
    cases hs : s i with
    | none => simp [z, x, src, hs, exchangeFillingChartProject, exchangeFillingInputProject, exchangeFillingForgetRoute]
    | some b =>
      cases b <;> simp [z, x, src, hs, exchangeFillingChartProject, exchangeFillingInputProject, exchangeFillingForgetRoute]
  have hd (X : ι → Fin 3 → ℝ) : (fun i ↦ exchangeFillingReadRoute (z X i)) = d := by
    funext i
    cases hs : s i with
    | none => simp [z, d, hs, exchangeFillingChartProject, exchangeFillingReadRoute]
    | some b => cases b <;> simp [z, d, hs, exchangeFillingChartProject, exchangeFillingReadRoute]
  have hA : ContDiff ℝ smoothOrder
      (fun X ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ a (x X)) d) := by
    unfold exchangeScreenAssignmentAmplitude
    apply contDiff_prod
    intro a _
    cases d a
    · simp only [Bool.false_eq_true, ite_false]
      exact Real.contDiff_cos.comp (hθ src a)
    · simp only [ite_true]
      exact Real.contDiff_sin.comp (hθ src a)
  have hSmooth := (Complex.ofRealCLM.contDiff.comp hA).mul (hU src)
  convert hSmooth using 1
  funext X
  change exchangeFillingNativeRoutingValue θ U (z X) = _
  dsimp only [exchangeFillingNativeRoutingValue]
  rw [hx, hd]
  rfl

/-- The actual output map for a joint labelled wave across one common
chart. Screening routes auxiliary labels and rotation leaves discarded
positions in their original torus. -/
def exchangeFillingNativeJointRotation {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H) (order : List ι) :
    Lp ℂ 2 inputVolume →ₗᵢ[ℂ] Lp ℂ 2 outputVolume :=
  (exchangeFillingLabelledChartRotationWithSpectators L M o p volume hL hM φ hφ hSupport order).comp
    (exchangeFillingNativeRouting volume volume θ hθ hPhysical)

/-- The native joint output is represented by the exact successive
pointwise screening and rotation formulas. -/
theorem exchangeFillingNativeJointRotation_ae {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H) (order : List ι)
    (u : Lp ℂ 2 inputVolume) (U : (ι → Torus L ⊕ Torus M) → ℂ) (hU : u =ᵐ[inputVolume] U) :
    exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order u
      =ᵐ[outputVolume] exchangeFillingPointwiseChartRotation o p H φ order
        (exchangeFillingNativeRoutingValue θ U) :=
  exchangeFillingLabelledChartRotationWithSpectators_ae o p hL hM φ hφ hSupport order volume _ _
    (exchangeFillingNativeRouting_ae volume volume θ hθ hPhysical u U hU)

/-- The true output of both stages has a smooth representative on
every lifted species assignment when the input and screen are smooth. -/
theorem exists_exchangeFillingNativeJointRotation_smooth {H δ : ℝ}
    (hδ : 0 < δ) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hScreen : ExchangeFillingScreenAnglesSmooth o p θ)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ) (order : List ι)
    (u : Lp ℂ 2 inputVolume) (U : (ι → Torus L ⊕ Torus M) → ℂ)
    (hU : u =ᵐ[inputVolume] U) (hSmooth : ExchangeFillingInputSmooth o p U) :
    ∃ V, ExchangeFillingChartSmooth o p p V ∧
      exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ.continuous.measurable
        (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) order u =ᵐ[outputVolume] V := by
  exact ⟨exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ U),
    exchangeFillingPointwiseChartRotation_smooth o p p hδ hL hM hφ hSupport order
      (exchangeFillingNativeRoutingValue_smooth o p hScreen hSmooth),
    exchangeFillingNativeJointRotation_ae o p hL hM θ hθ hPhysical φ hφ.continuous.measurable
      (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) order u U hU⟩

end
end BoseEinstein
