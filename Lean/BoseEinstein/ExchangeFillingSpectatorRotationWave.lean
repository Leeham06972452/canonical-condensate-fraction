import BoseEinstein.ExchangeFillingCoordinateRotationWave

/-! Native chart rotation with an untouched discarded-species factor. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

open private exchangeOneBodyCosine exchangeOneBodySignedSine exchangeOneBodyCoefficients
  from BoseEinstein.ExchangeFillingOneBodyWave

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Volume on the two rotated species and a spectator position space. -/
def exchangeFillingWithSpectatorMeasure (μ : Measure X) (ν : Measure Y) : Measure (X ⊕ Y) :=
  μ.map Sum.inl + ν.map Sum.inr

private theorem measurePreserving_exchangeFillingSpectatorSwap {μ : Measure X} (ν : Measure Y)
    (S : X → X) (hS : MeasurePreserving S μ μ) :
    MeasurePreserving (Sum.map S id : X ⊕ Y → X ⊕ Y)
      (exchangeFillingWithSpectatorMeasure μ ν) (exchangeFillingWithSpectatorMeasure μ ν) := by
  let G : X ⊕ Y → X ⊕ Y := Sum.map S id
  have hG : Measurable G :=
    (measurable_inl.comp hS.measurable).sumElim measurable_inr
  have h₁ : G ∘ Sum.inl = Sum.inl ∘ S := rfl
  have h₂ : G ∘ Sum.inr = Sum.inr := rfl
  refine ⟨hG, ?_⟩
  change (μ.map Sum.inl + ν.map Sum.inr).map G = μ.map Sum.inl + ν.map Sum.inr
  rw [Measure.map_add _ _ hG, Measure.map_map hG measurable_inl, Measure.map_map hG measurable_inr,
    h₁, h₂, ← Measure.map_map measurable_inl hS.measurable, hS.map_eq]

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem involutive_exchangeFillingSpectatorSwap (S : X → X) (hS : Function.Involutive S) :
    Function.Involutive (Sum.map S id : X ⊕ Y → X ⊕ Y) := by
  intro z
  cases z with
  | inl x => exact congrArg Sum.inl (hS x)
  | inr y => rfl

/-- Second-quantized rotation on the labelled positions of the two living
species and any untouched spectator species. In the spectator component the
one-coordinate coefficients are cosine one and signed sine zero. -/
def exchangeFillingLabelledChartRotationWithSpectators {α : Type*} [Fintype α] [DecidableEq α]
    (L M : SideLength) (o : Torus L) (p : Torus M) (ν : Measure Y) [IsFiniteMeasure ν]
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hsupp : Function.support φ ⊆ localHalfOpenCube 0 H) (order : List α) :
    Lp ℂ 2 (Measure.pi fun _ : α ↦ exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) ν) →ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : α ↦ exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) ν) := by
  let μ := localExchangeSumVolume L M
  let S := localExchangeSwap L M o p H
  let G : (Torus L ⊕ Torus M) ⊕ Y → (Torus L ⊕ Torus M) ⊕ Y := Sum.map S id
  let C := exchangeOneBodyCosine L M o p φ
  let D := exchangeOneBodySignedSine L M o p φ
  let c : (Torus L ⊕ Torus M) ⊕ Y → ℝ := Sum.elim C (fun _ ↦ 1)
  let d : (Torus L ⊕ Torus M) ⊕ Y → ℝ := Sum.elim D (fun _ ↦ 0)
  let _ : IsFiniteMeasure μ := by unfold μ localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure (exchangeFillingWithSpectatorMeasure μ ν) := by
    unfold exchangeFillingWithSpectatorMeasure
    infer_instance
  have h := exchangeOneBodyCoefficients L M o p hL hM φ hφ hsupp
  have hc : Measurable c := h.1.sumElim measurable_const
  have hd : Measurable d := h.2.1.sumElim measurable_const
  have hEven (x) : c (G x) = c x := by
    cases x
    · exact h.2.2.1 _
    · rfl
  have hOdd (x) : d (G x) = -d x := by
    cases x
    · exact h.2.2.2.1 _
    · change (0 : ℝ) = -0; rw [neg_zero]
  have hUnit (x) : c x ^ 2 + d x ^ 2 = 1 := by
    cases x
    · exact h.2.2.2.2 _
    · change (1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num
  exact exchangeFillingRotateCoordinates G
    (measurePreserving_exchangeFillingSpectatorSwap ν S (measurePreserving_localExchangeSwap L M o p hL hM))
    (involutive_exchangeFillingSpectatorSwap S (localExchangeSwap_involutive L M o p hL hM))
    c d hc hd hEven hOdd hUnit order

end
end BoseEinstein
