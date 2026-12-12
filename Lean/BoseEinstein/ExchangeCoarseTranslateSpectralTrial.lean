import BoseEinstein.ExchangeCoarseTranslatedMultiple
import BoseEinstein.LocalStateTranslationCovariance
import BoseEinstein.CanonicalExchangeWeightedOccupancy

/-! Translation covariance of the native exchange inputs. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

open private translatedFormState translatedFormState_jet from BoseEinstein.LocalStateTranslationCovariance

noncomputable section

variable {b : Box} {v : Interaction}

private theorem exchangeTranslatedFormState_energy (z : Torus b.side) (u : hilbertFormDomain b v) :
    quadraticEnergy b v (hilbertJetEquiv b (translatedFormState z u).val) =
      quadraticEnergy b v (hilbertJetEquiv b u.val) := by
  rw [translatedFormState_jet, quadraticEnergy_cuttingTranslationJet]

private theorem exchangeTranslatedFormState_wave (z : Torus b.side) (u : hilbertFormDomain b v) :
    (formEmbedding b v (translatedFormState z u)).val = cuttingTranslationL2 b z (formEmbedding b v u).val :=
  congrArg Prod.fst (translatedFormState_jet z u)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- A common translation is an exact change of coordinates on the original
sector trial. Both its interaction energy and its entropy are preserved. -/
def SectorSpectralTrial.exchangeTranslated (U : SectorSpectralTrial b v) (z : Torus b.side) :
    SectorSpectralTrial b v where
  Index := U.Index
  state i := translatedFormState z (U.state i)
  orthonormal_state := by
    let e := (bosonicSubmodule b).subtypeₗᵢ
    let f : U.Index → BosonicL2 b := fun i ↦ formEmbedding b v (U.state i)
    let g : U.Index → BosonicL2 b := fun i ↦ formEmbedding b v (translatedFormState z (U.state i))
    have hf : Orthonormal ℂ f := U.orthonormal_state
    have h : Orthonormal ℂ (e ∘ f) := (e.orthonormal_comp_iff).2 hf
    have hEq : e ∘ g = cuttingTranslationL2 b z ∘ (e ∘ f) :=
      funext fun i ↦ exchangeTranslatedFormState_wave z (U.state i)
    have hg : Orthonormal ℂ (e ∘ g) := hEq.symm ▸ (cuttingTranslationL2 b z).orthonormal_comp_iff.2 h
    exact (e.orthonormal_comp_iff).1 hg
  weight := U.weight
  weight_nonneg := U.weight_nonneg
  weight_sum := U.weight_sum
  energy_summable := by simpa only [exchangeTranslatedFormState_energy] using U.energy_summable

theorem SectorSpectralTrial.exchangeTranslated_energy (U : SectorSpectralTrial b v) (z : Torus b.side) :
    (U.exchangeTranslated z).energy = U.energy := by
  unfold SectorSpectralTrial.energy
  exact tsum_congr fun i ↦ congrArg (U.weight i * ·) (exchangeTranslatedFormState_energy z (U.state i))

theorem SectorSpectralTrial.exchangeTranslated_entropy (U : SectorSpectralTrial b v) (z : Torus b.side) :
    (U.exchangeTranslated z).entropy = U.entropy := rfl

set_option maxHeartbeats 1250000 in
/-- Bounded configuration observables of the translated trial use exactly
the coordinate pushforward of the original position law. -/
theorem SectorSpectralTrial.integral_exchangeTranslated_eq_chart
    (U : SectorSpectralTrial b v) (z : Torus b.side) {g : Configuration b → ℝ}
    (hg : Measurable g) {A : ℝ} (hA : ∀ X, ‖g X‖ ≤ A) :
    (∫ X, g X ∂(U.exchangeTranslated z).exchangePositionMeasure) =
      ∫ X, g X ∂exchangeCoarseChartMeasure b.side z U.exchangePositionMeasure := by
  let g₀ (X : Configuration b) := g (fun i ↦ X i - z)
  have hg₀ : Measurable g₀ := hg.comp (measurable_exchangeCoarseChartCoordinates b.side z)
  rw [exchangeCoarseChartMeasure, integral_map
    (measurable_exchangeCoarseChartCoordinates b.side z).aemeasurable hg.aestronglyMeasurable]
  change (∫ X, g X ∂(U.exchangeTranslated z).exchangePositionMeasure) = ∫ X, g₀ X ∂U.exchangePositionMeasure
  rw [(U.exchangeTranslated z).integral_exchangePositionMeasure hg hA,
    U.integral_exchangePositionMeasure hg₀ (fun _ ↦ hA _)]
  apply tsum_congr
  intro i
  congr 1
  let ψ := (formEmbedding b v (U.state i)).val
  let a : Configuration b := fun _ ↦ z
  let _ := configurationVolume_isAddHaarMeasure b
  change (∫ X, g X * ‖(formEmbedding b v (translatedFormState z (U.state i))).val X‖ ^ 2) =
    ∫ X, g₀ X * ‖ψ X‖ ^ 2
  rw [exchangeTranslatedFormState_wave]
  calc
    _ = ∫ X : Configuration b, (g₀ (X + a) * ‖ψ (X + a)‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards [cuttingTranslationL2_ae b z ψ] with X hX
      have hX' : cuttingTranslationL2 b z ψ X = ψ (X + a) := hX
      change g X * ‖cuttingTranslationL2 b z ψ X‖ ^ 2 = g₀ (X + a) * ‖ψ (X + a)‖ ^ 2
      have hCancel : (fun i ↦ (X + a) i - z) = X := funext fun i ↦ add_sub_cancel_right (X i) z
      simp only [hX', g₀, hCancel]
    _ = _ := integral_add_right_eq_self (fun X ↦ g₀ X * ‖ψ X‖ ^ 2) a

/-- Exact equality of the original chart pushforward and the translated
spectral law, on every measurable configuration event. -/
theorem SectorSpectralTrial.exchangePositionMeasure_exchangeTranslated_eq_chart
    (U : SectorSpectralTrial b v) (z : Torus b.side) :
    (U.exchangeTranslated z).exchangePositionMeasure =
      exchangeCoarseChartMeasure b.side z U.exchangePositionMeasure := by
  let _ := isProbabilityMeasure_exchangeCoarseChartMeasure b.side z U.exchangePositionMeasure
  ext Q hQ
  let g := Q.indicator (fun _ : Configuration b ↦ (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hQ
  have hG (X : Configuration b) : ‖g X‖ ≤ 1 := by
    by_cases h : X ∈ Q <;> simp [g, h]
  have h := U.integral_exchangeTranslated_eq_chart z hg hG
  simp only [g, integral_indicator hQ, integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply_univ] at h
  have h' := congrArg ENNReal.ofReal h
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'

/-- An exchange theorem on the standard grid for the translated trial is
the exact same comparison budget on the translated grid for the original trial. -/
theorem SectorSpectralTrial.exchangeCoarseTranslatedAuxiliary_of_exchangeTranslated
    (U : SectorSpectralTrial b v) (z : Torus b.side) (H : SideLength) (vAux : Interaction)
    {m : ℕ} (K E β u nominal D : ℝ) (s : Finset (Child m))
    (hn : 0 < exchangeCoarseMeshSubdivision b.side m nominal)
    (hAux : ExchangeCoarseTranslatedAuxiliary b.side H (U.exchangeTranslated z).exchangePositionMeasure
      vAux K E β u nominal D 0 s hn) :
    ExchangeCoarseTranslatedAuxiliary b.side H U.exchangePositionMeasure
      vAux K E β u nominal D z s hn := by
  obtain ⟨A, hEnergy, hPlateau, hDefect⟩ := hAux
  have hZero : ∀ Q : Set (Torus b.side), exchangeCoarseTranslatedRegion b.side 0 Q = Q := by
    intro Q
    ext x
    simp only [exchangeCoarseTranslatedRegion, mem_preimage, sub_zero]
  simp_rw [hZero] at hPlateau hDefect
  have hCount (Q : Set (Torus b.side)) (hQ : MeasurableSet Q) :
      (∫ X, (localNumber Q X : ℝ) ∂(U.exchangeTranslated z).exchangePositionMeasure) =
        ∫ X, (localNumber (exchangeCoarseTranslatedRegion b.side z Q) X : ℝ) ∂U.exchangePositionMeasure := by
    have hMeas : Measurable (fun X : Configuration b ↦ (localNumber Q X : ℝ)) :=
      (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localNumber hQ)
    have hBound (X : Configuration b) : ‖(localNumber Q X : ℝ)‖ ≤ b.particles := by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (localNumber_le_card Q X).trans_eq (Fintype.card_fin b.particles)
    exact (U.integral_exchangeTranslated_eq_chart z hMeas hBound).trans
      (integral_exchangeCoarseChartMeasure_localNumber b.side z U.exchangePositionMeasure hQ)
  have hMultiple (Q : Set (Torus b.side)) (hQ : MeasurableSet Q) :
      (∫ X, (localMultipleCount Q X : ℝ) ∂(U.exchangeTranslated z).exchangePositionMeasure) =
        ∫ X, (localMultipleCount (exchangeCoarseTranslatedRegion b.side z Q) X : ℝ) ∂U.exchangePositionMeasure := by
    have hMeas : Measurable (fun X : Configuration b ↦ (localMultipleCount Q X : ℝ)) :=
      (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localMultipleCount hQ)
    have hBound (X : Configuration b) : ‖(localMultipleCount Q X : ℝ)‖ ≤ b.particles := by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (localMultipleCount_le_labels Q X).trans_eq (Fintype.card_fin b.particles)
    exact (U.integral_exchangeTranslated_eq_chart z hMeas hBound).trans
      (integral_exchangeCoarseChartMeasure_localMultipleCount b.side z U.exchangePositionMeasure hQ)
  simp_rw [fun i ↦ hMultiple (torusMeshCell b.side i) (measurableSet_torusMeshCell b.side i)] at hPlateau
  rw [hCount _ (measurableSet_exchangeCoarseMeshEnlarged b.side s K)] at hDefect
  exact ⟨A, hEnergy, hPlateau, hDefect⟩

end
end BoseEinstein
