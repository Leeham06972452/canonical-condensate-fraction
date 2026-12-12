import BoseEinstein.ExchangeFillingChartRotationSmoothWave
import BoseEinstein.ExchangeFillingSpectatorRotationWave

/-! Smooth representatives after rotating each coordinate of a labelled wave. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

open private exchangeOneBodyCosine exchangeOneBodySignedSine exchangeOneBodyCoefficients
  from BoseEinstein.ExchangeFillingOneBodyWave
open private swapAt measurePreserving_swapAt
  from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private measurePreserving_exchangeFillingSpectatorSwap involutive_exchangeFillingSpectatorSwap
  from BoseEinstein.ExchangeFillingSpectatorRotationWave

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M D : SideLength} (o : Torus L) (p : Torus M) (q : Torus D)

/-- A labelled position in the physical, auxiliary, or discarded torus. -/
abbrev ExchangeFillingChartPoint (L M D : SideLength) := (Torus L ⊕ Torus M) ⊕ Torus D

/-- The lifted Cartesian positions for a fixed species assignment. -/
def exchangeFillingChartProject :
    Option Bool → (Fin 3 → ℝ) → ExchangeFillingChartPoint L M D
  | some false, x => Sum.inl (Sum.inl (localExchangeProject L o x))
  | some true, x => Sum.inl (Sum.inr (localExchangeProject M p x))
  | none, x => Sum.inr (localExchangeProject D q x)

/-- Every fixed-species lift of a labelled wave is smooth. -/
def ExchangeFillingChartSmooth (U : (ι → ExchangeFillingChartPoint L M D) → ℂ) : Prop :=
  ∀ s : ι → Option Bool, ContDiff ℝ smoothOrder
    (fun X : ι → Fin 3 → ℝ ↦ U (fun i ↦ exchangeFillingChartProject o p q (s i) (X i)))

private abbrev exchangeFillingChartSwap (H : ℝ) :
    ExchangeFillingChartPoint L M D → ExchangeFillingChartPoint L M D :=
  Sum.map (localExchangeSwap L M o p H) id

private abbrev exchangeFillingChartCos (φ : (Fin 3 → ℝ) → ℝ) :
    ExchangeFillingChartPoint L M D → ℝ :=
  Sum.elim (exchangeOneBodyCosine L M o p φ) (fun _ ↦ 1)

private abbrev exchangeFillingChartSin (φ : (Fin 3 → ℝ) → ℝ) :
    ExchangeFillingChartPoint L M D → ℝ :=
  Sum.elim (exchangeOneBodySignedSine L M o p φ) (fun _ ↦ 0)

/-- Pointwise representative of the native labelled coordinate rotation. -/
def exchangeFillingPointwiseChartStep (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (a : ι) (U : (ι → ExchangeFillingChartPoint L M D) → ℂ)
    (x : ι → ExchangeFillingChartPoint L M D) : ℂ :=
  (exchangeFillingChartCos o p φ (x a) : ℂ) * U x +
    (exchangeFillingChartSin o p φ (x a) : ℂ) *
      U (swapAt (exchangeFillingChartSwap o p H) a x)

set_option maxHeartbeats 1300000 in
/-- Each native coordinate rotation preserves smoothness on every
species branch, jointly with the positions of all other labels. -/
theorem exchangeFillingPointwiseChartStep_smooth {H δ : ℝ}
    (hδ : 0 < δ) (hL : H ≤ L.val) (hM : H ≤ M.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (a : ι) {U : (ι → ExchangeFillingChartPoint L M D) → ℂ}
    (hU : ExchangeFillingChartSmooth o p q U) :
    ExchangeFillingChartSmooth o p q (exchangeFillingPointwiseChartStep o p H φ a U) := by
  intro s
  let Xₛ (X : ι → Fin 3 → ℝ) : ι → ExchangeFillingChartPoint L M D :=
    fun i ↦ exchangeFillingChartProject o p q (s i) (X i)
  let F (X : ι → Fin 3 → ℝ) (z : Torus L ⊕ Torus M) :=
    U (Function.update (Xₛ X) a (.inl z))
  let K (Z : (ι → Fin 3 → ℝ) × (Fin 3 → ℝ)) := Function.update Z.1 a Z.2
  have hK : ContDiff ℝ smoothOrder K := by
    apply contDiff_pi.2
    intro i
    by_cases hi : i = a
    · subst i
      simpa only [K, Function.update_self] using
        (contDiff_snd : ContDiff ℝ smoothOrder (Prod.snd : (ι → Fin 3 → ℝ) × (Fin 3 → ℝ) → _))
    · simp only [K, Function.update_of_ne hi]
      exact (contDiff_apply ℝ (Fin 3 → ℝ) i).comp contDiff_fst
  have hUpdate (b : Bool) (Z : (ι → Fin 3 → ℝ) × (Fin 3 → ℝ)) :
      Function.update (Xₛ Z.1) a (exchangeFillingChartProject o p q (some b) Z.2) =
        fun i ↦ exchangeFillingChartProject o p q (Function.update s a (some b) i) (K Z i) := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [K]
    · simp [K, Xₛ, Function.update_of_ne hi]
  have hFL : ContDiff ℝ smoothOrder
      (fun Z : (ι → Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        F Z.1 (Sum.inl (localExchangeProject L o Z.2))) := by
    have h := (hU (Function.update s a (some false))).comp hK
    convert h using 1
    funext Z
    exact congrArg U (hUpdate false Z)
  have hFM : ContDiff ℝ smoothOrder
      (fun Z : (ι → Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        F Z.1 (Sum.inr (localExchangeProject M p Z.2))) := by
    have h := (hU (Function.update s a (some true))).comp hK
    convert h using 1
    funext Z
    exact congrArg U (hUpdate true Z)
  have hInclude : ContDiff ℝ smoothOrder (fun X : ι → Fin 3 → ℝ ↦ (X, X a)) :=
    contDiff_id.prodMk (contDiff_apply ℝ (Fin 3 → ℝ) a)
  have hSwap (X : ι → Fin 3 → ℝ) :
      Function.update (Xₛ X) a (exchangeFillingChartSwap o p H (Xₛ X a)) =
        swapAt (exchangeFillingChartSwap o p H) a (Xₛ X) := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [swapAt]
    · simp [swapAt, hi]
  cases hs : s a with
  | none =>
    have h := hU s
    convert h using 1
    funext X
    have hXa : Xₛ X a = Sum.inr (localExchangeProject D q (X a)) := by
      simp [Xₛ, hs, exchangeFillingChartProject]
    change exchangeFillingPointwiseChartStep o p H φ a U (Xₛ X) = U (Xₛ X)
    simp [exchangeFillingPointwiseChartStep, hXa]
  | some b =>
    cases b with
    | false =>
      have h := (contDiff_exchangeFilling_chartRotation_inl L M o p hδ hL hφ hSupport F hFL hFM).comp hInclude
      convert h using 1
      funext X
      have hXa : Xₛ X a = Sum.inl (Sum.inl (localExchangeProject L o (X a))) := by
        simp [Xₛ, hs, exchangeFillingChartProject]
      change exchangeFillingPointwiseChartStep o p H φ a U (Xₛ X) = _
      unfold exchangeFillingPointwiseChartStep
      let z : ExchangeFillingChartPoint L M D := .inl (.inl (localExchangeProject L o (X a)))
      change _ = (exchangeFillingChartCos o p φ z : ℂ) * U (Function.update (Xₛ X) a z) +
        (exchangeFillingChartSin o p φ z : ℂ) *
          U (Function.update (Xₛ X) a (exchangeFillingChartSwap o p H z))
      rw [show z = Xₛ X a from hXa.symm, Function.update_eq_self, hSwap]
    | true =>
      have h := (contDiff_exchangeFilling_chartRotation_inr L M o p hδ hM hφ hSupport F hFL hFM).comp hInclude
      convert h using 1
      funext X
      have hXa : Xₛ X a = Sum.inl (Sum.inr (localExchangeProject M p (X a))) := by
        simp [Xₛ, hs, exchangeFillingChartProject]
      change exchangeFillingPointwiseChartStep o p H φ a U (Xₛ X) = _
      unfold exchangeFillingPointwiseChartStep
      let z : ExchangeFillingChartPoint L M D := .inl (.inr (localExchangeProject M p (X a)))
      change _ = (exchangeFillingChartCos o p φ z : ℂ) * U (Function.update (Xₛ X) a z) +
        (exchangeFillingChartSin o p φ z : ℂ) *
          U (Function.update (Xₛ X) a (exchangeFillingChartSwap o p H z))
      rw [show z = Xₛ X a from hXa.symm, Function.update_eq_self, hSwap]

/-- The complete pointwise multiplication and transport in label order. -/
def exchangeFillingPointwiseChartRotation (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (order : List ι) (U : (ι → ExchangeFillingChartPoint L M D) → ℂ) :
    (ι → ExchangeFillingChartPoint L M D) → ℂ :=
  order.foldr (exchangeFillingPointwiseChartStep o p H φ) U

/-- Arbitrarily many chart rotations retain joint smoothness in the
lifted coordinates of every physical, auxiliary, and discarded assignment. -/
theorem exchangeFillingPointwiseChartRotation_smooth {H δ : ℝ}
    (hδ : 0 < δ) (hL : H ≤ L.val) (hM : H ≤ M.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (order : List ι) {U : (ι → ExchangeFillingChartPoint L M D) → ℂ}
    (hU : ExchangeFillingChartSmooth o p q U) :
    ExchangeFillingChartSmooth o p q (exchangeFillingPointwiseChartRotation o p H φ order U) := by
  induction order with
  | nil => exact hU
  | cons a rest ih =>
    exact exchangeFillingPointwiseChartStep_smooth o p q hδ hL hM hφ hSupport a ih

private theorem exchangeFillingRotateCoordinates_ae_fold {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] (S : X → X) (hS : MeasurePreserving S μ μ)
    (hInv : Function.Involutive S) (c d : X → ℝ) (hc : Measurable c) (hd : Measurable d)
    (hEven : ∀ x, c (S x) = c x) (hOdd : ∀ x, d (S x) = -d x)
    (hUnit : ∀ x, c x ^ 2 + d x ^ 2 = 1) (order : List ι)
    (u : Lp ℂ 2 (Measure.pi fun _ : ι ↦ μ)) (U : (ι → X) → ℂ)
    (hU : u =ᵐ[Measure.pi fun _ : ι ↦ μ] U) :
    exchangeFillingRotateCoordinates S hS hInv c d hc hd hEven hOdd hUnit order u
      =ᵐ[Measure.pi fun _ : ι ↦ μ] order.foldr (fun a f x ↦
        (c (x a) : ℂ) * f x + (d (x a) : ℂ) * f (swapAt S a x)) U := by
  let T := exchangeFillingRotateCoordinates (α := ι) S hS hInv c d hc hd hEven hOdd hUnit
  induction order with
  | nil => exact hU
  | cons a rest ih =>
    have hStep := exchangeFillingRotateCoordinate_ae S hS hInv c d hc hd hEven hOdd hUnit a (T rest u)
    have hSwap := (measurePreserving_swapAt S hS a).quasiMeasurePreserving.ae ih
    filter_upwards [hStep, ih, hSwap] with x hx hEq hEqSwap
    change exchangeFillingRotateCoordinate S hS hInv c d hc hd hEven hOdd hUnit a (T rest u) x = _
    simpa only [List.foldr_cons, ← hEq, ← hEqSwap] using hx

/-- The native (L^2) chart rotation has the explicit pointwise
representative, for any input representative. -/
theorem exchangeFillingLabelledChartRotationWithSpectators_ae
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : List ι) (ν : Measure (Torus D)) [IsFiniteMeasure ν]
    (u : Lp ℂ 2 (Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) ν))
    (U : (ι → ExchangeFillingChartPoint L M D) → ℂ)
    (hU : u =ᵐ[Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) ν] U) :
    exchangeFillingLabelledChartRotationWithSpectators L M o p ν hL hM φ hφ hSupport order u
      =ᵐ[Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) ν]
        exchangeFillingPointwiseChartRotation o p H φ order U := by
  let μ := localExchangeSumVolume L M
  let _ : IsFiniteMeasure μ := by unfold μ localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure (exchangeFillingWithSpectatorMeasure μ ν) := by
    unfold exchangeFillingWithSpectatorMeasure
    infer_instance
  unfold exchangeFillingLabelledChartRotationWithSpectators
  exact exchangeFillingRotateCoordinates_ae_fold _ _ _ _ _ _ _ _ _ _ order u U hU

/-- For a smooth branchwise input, the physical native transform has
a smooth pointwise representative on every species branch. -/
theorem exists_exchangeFillingLabelledChartRotationWithSpectators_smooth
    {H δ : ℝ} (hδ : 0 < δ) (hL : H ≤ L.val) (hM : H ≤ M.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (order : List ι) (ν : Measure (Torus D)) [IsFiniteMeasure ν]
    (u : Lp ℂ 2 (Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) ν))
    (U : (ι → ExchangeFillingChartPoint L M D) → ℂ)
    (hU : u =ᵐ[Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) ν] U)
    (hSmooth : ExchangeFillingChartSmooth o p q U) :
    ∃ V, ExchangeFillingChartSmooth o p q V ∧
      exchangeFillingLabelledChartRotationWithSpectators L M o p ν hL hM φ hφ.continuous.measurable
        (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) order u
        =ᵐ[Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) ν] V := by
  exact ⟨exchangeFillingPointwiseChartRotation o p H φ order U,
    exchangeFillingPointwiseChartRotation_smooth o p q hδ hL hM hφ hSupport order hSmooth,
    exchangeFillingLabelledChartRotationWithSpectators_ae o p hL hM φ hφ.continuous.measurable
      (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) order ν u U hU⟩

end
end BoseEinstein
