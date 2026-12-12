import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryKinetic
import BoseEinstein.ExchangeFillingMixedPairEnergy

/-! Exact bounded physical form energy of the native spectator columns. -/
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1150000 in
private theorem tsum_column_kinetic_eq_diagonal {Y I J : Type} [MeasurableSpace Y] [Countable I]
    {ν : Measure Y} [IsFiniteMeasure ν]
    (b : Box) (v : BoundedRepulsion) (A : HilbertBasis I ℂ (ConfigurationL2 b))
    (B : HilbertBasis J ℂ (Lp ℂ 2 ν)) (f : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν))
    (D : J → hilbertFormDomain b (.bounded v))
    (hD : Summable (fun j ↦ ‖D j‖ ^ 2))
    (hCol : ∀ j, (formEmbedding b (.bounded v) (D j)).val = localExchangeOutputColumn f (B j)) :
    (∑' j, ∑ d : Direction b, ‖(hilbertJetEquiv b (D j).val).2 d‖ ^ 2) =
      ∑' i, occupationKineticEnergy b.side i *
        (localExchangeOutputMarginal B f (localExchangeRankOne ((occupationBasis b) i).val)).re := by
  let Q (j : J) (i : Occupation b.particles) := occupationKineticEnergy b.side i *
    ‖(occupationBasis b).repr (formEmbedding b (.bounded v) (D j)) i‖ ^ 2
  let E (j : J) := ∑ p : Direction b, ‖(hilbertJetEquiv b (D j).val).2 p‖ ^ 2
  have hQ (j : J) : HasSum (Q j) (E j) := formEmbedding_kinetic_hasSum b (.bounded v) (D j)
  have hQ₀ (j : J) (i : Occupation b.particles) : 0 ≤ Q j i :=
    mul_nonneg (occupationKineticEnergy_nonneg _ _) (sq_nonneg _)
  have hES : Summable E := hD.of_nonneg_of_le (fun j ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    (fun j ↦ by
      change E j ≤ ‖(D j).val‖ ^ 2
      rw [hilbertJet_norm_sq]
      exact le_add_of_nonneg_left (sq_nonneg _))
  have hS : Summable (fun ji : J × Occupation b.particles ↦ Q ji.1 ji.2) :=
    (summable_prod_of_nonneg (fun ji ↦ hQ₀ ji.1 ji.2)).mpr
      ⟨fun j ↦ (hQ j).summable, hES.congr (fun j ↦ (hQ j).tsum_eq.symm)⟩
  change (∑' j, E j) = _
  calc
    _ = ∑' j, ∑' i, Q j i := tsum_congr (fun j ↦ (hQ j).tsum_eq.symm)
    _ = ∑' i, ∑' j, Q j i := (hS.tsum_comm).symm
    _ = _ := by
      apply tsum_congr
      intro i
      let x := ((occupationBasis b) i).val
      have h (j : J) : Q j i = occupationKineticEnergy b.side i * ‖⟪cutProductL2 x (B j), f⟫_ℂ‖ ^ 2 := by
        unfold Q
        rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner]
        change occupationKineticEnergy b.side i * ‖⟪x, (formEmbedding b (.bounded v) (D j)).val⟫_ℂ‖ ^ 2 = _
        rw [hCol j, inner_localExchangeOutputColumn]
      rw [tsum_congr h, tsum_mul_left, localExchangeOutputMarginal_rankOne A]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The full bounded-sector energy of the true form columns on the physical
arm is its measured Fourier kinetic diagonal plus its measured pair energy. -/
theorem exists_manyChartBoundedArmFormEnergy (k : S → ℕ) (v : BoundedRepulsion)
    (W : exchangeBosonicSector η k) :
    let b : Box := ⟨k none, L⟩
    let μ := exchangeSectorSpectatorMeasure η k (none : S)
    let B := manyChartPhysicalSpectatorBasis (L := L) (M := M) k (none : S)
    let f := exchangeSectorArmWave η k (none : S) W.val
    let K (i : Occupation b.particles) := occupationKineticEnergy L i *
      (localExchangeOutputMarginal B f (localExchangeRankOne ((occupationBasis b) i).val)).re
    Summable K →
    ∃ D : finiteMeasureL2BasisIndex μ → hilbertFormDomain b (.bounded v),
      Summable (fun j ↦ ‖D j‖ ^ 2) ∧
      (∀ j, (formEmbedding b (.bounded v) (D j)).val = localExchangeOutputColumn f (B j)) ∧
      HasSum (fun j ↦ quadraticEnergy b (.bounded v) (hilbertJetEquiv b (D j).val))
        ((∑' i, K i) + ∫ x, (Interaction.bounded v).pairEnergy b (x none) * ‖W.val x‖ ^ 2
          ∂exchangeSectorMeasure η k) ∧
      (∑' j, ‖D j‖ ^ 2) = ‖W.val‖ ^ 2 + ∑' i, K i := by
  intro b μ B f K hK
  let A := finiteMeasureL2HilbertBasis (volume : Measure (Configuration b))
  have hSym (j : finiteMeasureL2BasisIndex μ) : IsBosonic b (localExchangeOutputColumn f (B j)) := by
    apply isBosonic_localExchangeOutputColumn
    intro σ
    have h := exchangeSectorArmWave_ae_relabel η k (none : S) W σ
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
  have hP := integral_exchangeSectorArmWave_eq_sum_column_position η k (none : S) W.val A B
    ((Interaction.bounded v).pairEnergy b) ((Interaction.bounded v).measurable_pairEnergy b)
    ((Interaction.bounded v).pairEnergy_nonneg b) hR
  change _ = ∑' j, ∫ x, (Interaction.bounded v).pairEnergy b x *
    ‖localExchangeOutputColumn f (B j) x‖ ^ 2 at hP
  simp_rw [← hCol] at hP
  have hK' : (∑' j, grad j) = ∑' i, K i := hG
  have hP' : (∫ x, (Interaction.bounded v).pairEnergy b (x none) * ‖W.val x‖ ^ 2
      ∂exchangeSectorMeasure η k) = ∑' j, pair j := hP
  refine ⟨D, hD, hCol, ?_, ?_⟩
  · rw [hP', ← hK']
    exact (hGrad.hasSum.add hPair.hasSum).congr_fun (fun _ ↦ rfl)
  · have hMass : Summable (fun j ↦ ‖(formEmbedding b (.bounded v) (D j)).val‖ ^ 2) :=
      hNorm.summable.congr (fun j ↦ by rw [hCol])
    have hQ (j : finiteMeasureL2BasisIndex μ) : ‖D j‖ ^ 2 =
        ‖(formEmbedding b (.bounded v) (D j)).val‖ ^ 2 + grad j := hilbertJet_norm_sq (D j).val
    rw [tsum_congr hQ, Summable.tsum_add hMass hGrad, hK']
    simp only [hCol, hNorm.tsum_eq, f, (exchangeSectorArmWave η k (none : S)).norm_map]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
