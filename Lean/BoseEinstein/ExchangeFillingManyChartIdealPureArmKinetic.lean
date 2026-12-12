import BoseEinstein.ExchangeFillingManyChartCanonicalSmoothCore
import BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe
import BoseEinstein.ExchangeFillingManyChartIdealGibbsOutput

/-! Pure canonical-ideal Gibbs output kinetic diagonals in the exact entropy coordinates. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private auxiliaryPhysicalOccupationWave_apply_of_total from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M : SideLength} {v : Interaction} (F : ExchangeFillingNativeChartFamily C b.side M)

local notation "S" => Option (C × Bool)
local notation "Lout" => outputSpeciesSide b.side M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (Lout t)))
local notation "μ" => outputSpeciesVolume b.side M (C := C)

local instance idealPureArmKineticOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- For every original Gibbs eigenlabel the exact outgoing periodic-arm
kinetic diagonals are summable, with total energy bounded by the original
physical and auxiliary kinetic plus the actual native screen/rotation charge. -/
theorem exists_manyChartIdealUpper_pureArmKinetic {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val)
    (s : SectorSpectralTrial b v) (w : BoundedRepulsion) (hb : 0 < b.particles)
    (j : ManyChartIdealInputLabel s C) :
    let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let q := manyChartIdealInputNumberBySpecies (b := b) j.2
    let e := manyChartIdealInputLabels hb j.2
    let U := manyChartIdealInputJet s M w j
    let W := manyChartIdealUpperOutput F K r s w hb j
    let ψ := auxiliaryPhysicalOccupationWave N W
    let Occ := ExchangeOccupations S (Fintype.card (Fin N))
    ∀ {J : Occ → S → Type} (A : ∀ (k : Occ) (t : S),
      HilbertBasis (J k t) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure η k.val t))),
    ∃ E : Occ → S → ℝ,
      (∀ k t, HasSum (fun x : Occupation (k.val t) ↦ occupationKineticEnergy (Lout t) x *
        (localExchangeOutputMarginal (A k t)
          (exchangeSectorArmWave η k.val t (ψ k.val))
          (localExchangeRankOne ((occupationBasis ⟨k.val t, Lout t⟩) x).val)).re) (E k t)) ∧
      (∑ k, ∑ t, E k t) ≤ (∑ t : Option C, ∑ p : Direction (inputSpeciesBox b.side M q t), ‖(U t).2 p‖ ^ 2) +
        ∑ p : Fin N × Fin 3, ∫ z, (F.kineticWeight (F.upperScreenAngle K r) p z).toReal *
          ‖(symmetricProductJetAt b.side M q e U).1 z‖ ^ 2 ∂Measure.pi (fun _ : Fin N ↦ inputVolume C b.side M) := by
  intro N q e U W ψ Occ J A
  let θ := F.upperScreenAngle K r (ι := Fin N)
  let hθ := F.measurable_upperScreenAngle K r (ι := Fin N)
  let hz := F.upperScreenAngle_physical_zero K r (m := manyChartIdealInputLastLabel (b := b) j.2)
  let U₁ := (symmetricProductJetAt b.side M q e U).1
  let U₀ := symmetricProductInputRepresentative b.side M q e U
  let X := F.jointIsometry θ hθ hz U₁
  have hForm := manyChartIdealInputJet_mem_formDomain s M w j
  have hNorm := norm_manyChartIdealInputJet_wave s M w j
  obtain ⟨D, hGraph, hD⟩ := F.exists_upperSymmetricProduct_smoothCore_kinetic q e hK hF hr hrL hrM U hForm hNorm
  have hGraph' : (X, D) ∈ closure (outputDirectionalJets manyChartSmoothBosonicCore) := hGraph
  let V := F.jointLabelled θ hθ hz (F.upperScreenAngle_relabel K r) U₁ U₀
    (measurable_symmetricProductInputRepresentative b.side M q e U)
    (symmetricProductInputRepresentative_ae b.side M q e U)
    (symmetricProductInputRepresentative_symmetric b.side M q e U)
  have hWave (k : Occ) : physicalGroupedOutputWave k X = ψ k.val := by
    have hX : exchangeFillingAssignmentIsometry μ (outputTagging X) ∈ exchangeBosonicLabelled μ := V.property
    rw [physicalGroupedOutputWave_eq_bosonicReblock X hX k]
    have hR : exchangeBosonicReblock μ ⟨exchangeFillingAssignmentIsometry μ (outputTagging X), hX⟩ = W := by
      change exchangeBosonicReblock μ V = W
      dsimp only [W, manyChartIdealUpperOutput, upperProductOccupations, upperOccupations, jointOccupations, V]
    let T (d : DecidableEq C) : ExchangeOccupationHilbertSum (I := Fin N) μ :=
      @exchangeBosonicReblock (Fin N) S _ _ (@Option.instDecidableEq _ (@instDecidableEqProd C Bool d _)) _ _ μ _
        ⟨exchangeFillingAssignmentIsometry μ (outputTagging X), hX⟩
    have hT : T (Classical.decEq C) = W :=
      (congrArg T (Subsingleton.elim (Classical.decEq C) inferInstance)).trans hR
    exact (congrArg (fun (W₀ : ExchangeOccupationHilbertSum (I := Fin N) μ) ↦
      physicalOutputSectorWave k.val (W₀ k).val) hT).trans (auxiliaryPhysicalOccupationWave_apply_of_total N W k).symm
  have hArm (k : Occ) (t : S) : physicalGroupedArmWave k t X = exchangeSectorArmWave η k.val t (ψ k.val) := by
    change exchangeSectorArmWave η k.val t (physicalGroupedOutputWave k X) = exchangeSectorArmWave η k.val t (ψ k.val)
    exact congrArg (exchangeSectorArmWave η k.val t) (hWave k)
  obtain ⟨E, hE, hTot⟩ := exists_manyChartSmoothBosonicCore_armKinetic w A X D hGraph'
  exact ⟨E, fun k t ↦ hArm k t ▸ hE k t, hTot.trans_eq hD⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
