import BoseEinstein.ExchangeFillingManyChartBoundedArmFormEnergy
import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryKinetic
import BoseEinstein.ExchangeFillingMixedPairEnergy

/-! Exact bounded selected form energy of the native spectator columns. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory
open scoped Classical BigOperators InnerProductSpace

open private summable_exchangeFilling_pairEnergyColumns from BoseEinstein.ExchangeFillingMixedPairEnergy

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))

open private tsum_column_kinetic_eq_diagonal from BoseEinstein.ExchangeFillingManyChartBoundedArmFormEnergy

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The full bounded-sector energy of the true form columns on the selected
arm is its measured Fourier kinetic diagonal plus its measured pair energy. -/
theorem exists_manyChartSelectedBoundedArmFormEnergy (s : S) (k : S → ℕ) (v : BoundedRepulsion)
    (W : exchangeBosonicSector η k) :
    let b : Box := ⟨k s, side s⟩
    let μ := exchangeSectorSpectatorMeasure η k s
    let B := manyChartPhysicalSpectatorBasis (L := L) (M := M) k s
    let f := exchangeSectorArmWave η k s W.val
    let K (i : Occupation b.particles) := occupationKineticEnergy (side s) i *
      (localExchangeOutputMarginal B f (localExchangeRankOne ((occupationBasis b) i).val)).re
    Summable K →
    ∃ D : finiteMeasureL2BasisIndex μ → hilbertFormDomain b (.bounded v),
      Summable (fun j ↦ ‖D j‖ ^ 2) ∧
      (∀ j, (formEmbedding b (.bounded v) (D j)).val = localExchangeOutputColumn f (B j)) ∧
      HasSum (fun j ↦ quadraticEnergy b (.bounded v) (hilbertJetEquiv b (D j).val))
        ((∑' i, K i) + ∫ x, (Interaction.bounded v).pairEnergy b (x s) * ‖W.val x‖ ^ 2
          ∂exchangeSectorMeasure η k) ∧
      (∑' j, ‖D j‖ ^ 2) = ‖W.val‖ ^ 2 + ∑' i, K i := by
  intro b μ B f K hK
  let A := finiteMeasureL2HilbertBasis (volume : Measure (Configuration b))
  have hSym (j : finiteMeasureL2BasisIndex μ) : IsBosonic b (localExchangeOutputColumn f (B j)) := by
    apply isBosonic_localExchangeOutputColumn
    intro σ
    have h := exchangeSectorArmWave_ae_relabel η k s W σ
    filter_upwards [h] with x hx
    have hR : relabelConfiguration b σ x.1 = x.1 ∘ σ := funext (relabelConfiguration_apply b σ x.1)
    rw [hR]
    exact hx
  obtain ⟨D, hD, hCol⟩ := exists_exchangeFillingBoundedFormColumns b v A B f hSym hK
  let grad (j : finiteMeasureL2BasisIndex μ) := ∑ p : Direction b, ‖(hilbertJetEquiv b (D j).val).2 p‖ ^ 2
  let pair (j : finiteMeasureL2BasisIndex μ) := ∫ x, (Interaction.bounded v).pairEnergy b x *
    ‖(formEmbedding b (.bounded v) (D j)).val x‖ ^ 2
  have hGrad : Summable grad := hD.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    (fun j ↦ by
      change grad j ≤ ‖(D j).val‖ ^ 2
      rw [hilbertJet_norm_sq]
      exact le_add_of_nonneg_left (sq_nonneg _))
  have hPair : Summable pair := summable_exchangeFilling_pairEnergyColumns D hD
  have hNorm := hasSum_localExchangeOutputColumn_norm_sq A B f
  have hG := tsum_column_kinetic_eq_diagonal b v A B f D hD hCol
  obtain ⟨R, _, hR⟩ := (Interaction.bounded v).pairEnergy_bounded b
  have hP := integral_exchangeSectorArmWave_eq_sum_column_position η k s W.val A B
    ((Interaction.bounded v).pairEnergy b) ((Interaction.bounded v).measurable_pairEnergy b)
    ((Interaction.bounded v).pairEnergy_nonneg b) hR
  change _ = ∑' j, ∫ x, (Interaction.bounded v).pairEnergy b x *
    ‖localExchangeOutputColumn f (B j) x‖ ^ 2 at hP
  simp_rw [← hCol] at hP
  have hK' : (∑' j, grad j) = ∑' i, K i := hG
  have hP' : (∫ x, (Interaction.bounded v).pairEnergy b (x s) * ‖W.val x‖ ^ 2
      ∂exchangeSectorMeasure η k) = ∑' j, pair j := hP
  refine ⟨D, hD, hCol, ?_, ?_⟩
  · rw [hP', ← hK']
    exact (hGrad.hasSum.add hPair.hasSum).congr_fun (fun _ ↦ rfl)
  · have hMass : Summable (fun j ↦ ‖(formEmbedding b (.bounded v) (D j)).val‖ ^ 2) :=
      hNorm.summable.congr (fun j ↦ by rw [hCol])
    have hQ (j : finiteMeasureL2BasisIndex μ) : ‖D j‖ ^ 2 =
        ‖(formEmbedding b (.bounded v) (D j)).val‖ ^ 2 + grad j := hilbertJet_norm_sq (D j).val
    rw [tsum_congr hQ, Summable.tsum_add hMass hGrad, hK']
    simp only [hCol, hNorm.tsum_eq, f, (exchangeSectorArmWave η k s).norm_map]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

