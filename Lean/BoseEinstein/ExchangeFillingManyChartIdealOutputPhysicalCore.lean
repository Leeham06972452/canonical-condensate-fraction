import BoseEinstein.ExchangeFillingNativeManyChartUpperPhysicalCore
import BoseEinstein.ExchangeFillingManyChartIdealGibbsOutput

/-! Strict hard-sphere support of each actual upper Gibbs physical marginal. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M a : SideLength} (F : ExchangeFillingNativeChartFamily C b.side M)

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume b.side M (C := C)

set_option maxHeartbeats 250000 in
private theorem ae_upperProductOccupations_physicalStrictCore {L : SideLength}
    (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ} {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (hdr : a.val ≤ 2 * r)
    (q : Option C → ℕ) (E : (Σ t, Fin (q t)) ≃ Fin (m + 1))
    (V : ∀ t, Jet (inputSpeciesBox L M q t)) (hV : V none ∈ formDomain (inputSpeciesBox L M q none) (.hardSphere a))
    (k : ExchangeOccupations S (Fintype.card (Fin (m + 1)))) :
    let W := F.upperProductOccupations K r q E V
    ∀ᵐ x ∂exchangeSectorMeasure (outputSpeciesVolume L M (C := C)) k.val, (W k).val x = 0 ∨
      x none ∈ hardSphereDomain ⟨k.val none, L⟩ a.val := by
  intro W
  let ψ := (symmetricProductJetAt L M q E V).1
  let U := symmetricProductInputRepresentative L M q E V
  have hU : Measurable U := measurable_symmetricProductInputRepresentative L M q E V
  have hRep : ψ =ᵐ[Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)] U :=
    symmetricProductInputRepresentative_ae L M q E V
  have hSym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, U (x ∘ σ) = U x :=
    symmetricProductInputRepresentative_symmetric L M q E V
  have hCore := symmetricProductInputRepresentative_ae_strictPhysicalHardCore L M q E V a hV
  change ∀ᵐ x ∂exchangeSectorMeasure (outputSpeciesVolume L M (C := C)) k.val,
    (F.upperOccupations K r ψ U hU hRep hSym k).val x = 0 ∨ x none ∈ hardSphereDomain ⟨k.val none, L⟩ a.val
  exact F.ae_upperOccupations_physicalStrictCore (m := m) hK hr hF hRange hdr ψ U hU hRep hSym hCore k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 250000 in
/-- Exact strict hard-sphere support for every true outgoing physical block
of the normalized canonical-ideal many-chart Gibbs input. -/
theorem ae_manyChartIdealUpperOutput_physicalStrictCore {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (hdr : a.val ≤ 2 * r)
    (s : SectorSpectralTrial b (.hardSphere a)) (w : BoundedRepulsion) (hb : 0 < b.particles)
    (j : ManyChartIdealInputLabel s C) :
    let n := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb j
    ∀ k : ExchangeOccupations S (Fintype.card (Fin n)),
      ∀ᵐ x ∂exchangeSectorMeasure μ k.val, (W k).val x = 0 ∨
        x none ∈ hardSphereDomain ⟨k.val none, b.side⟩ a.val := by
  intro n W k
  let q := manyChartIdealInputNumberBySpecies (b := b) j.2
  let E := manyChartIdealInputLabels hb j.2
  let V := manyChartIdealInputJet s M w j
  have hV : V none ∈ formDomain (inputSpeciesBox b.side M q none) (.hardSphere a) :=
    manyChartIdealInputJet_mem_formDomain s M w j none
  dsimp only [W, manyChartIdealUpperOutput]
  exact ae_upperProductOccupations_physicalStrictCore F hK hr hF hRange hdr q E V hV k

set_option backward.isDefEq.respectTransparency false in
/-- The same strict support holds in the actual Cartesian wave whose
spectator columns define the outgoing physical Fock state. -/
theorem ae_manyChartIdealUpperOutput_physicalCartesianCore {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (hdr : a.val ≤ 2 * r)
    (s : SectorSpectralTrial b (.hardSphere a)) (w : BoundedRepulsion) (hb : 0 < b.particles)
    (j : ManyChartIdealInputLabel s C) :
    let n := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb j
    ∀ k : ExchangeOccupations S (Fintype.card (Fin n)),
      let f := exchangeSectorArmWave μ k.val none (W k).val
      ∀ᵐ z ∂((volume : Measure (Configuration ⟨k.val none, b.side⟩)).prod
        (exchangeSectorSpectatorMeasure μ k.val none)), f z = 0 ∨
        z.1 ∈ hardSphereDomain ⟨k.val none, b.side⟩ a.val := by
  intro n W k f
  exact exchangeSectorArmWave_ae_support μ k.val (none : S) (W k).val
    (· ∈ hardSphereDomain ⟨k.val none, b.side⟩ a.val)
    (F.ae_manyChartIdealUpperOutput_physicalStrictCore hK hr hF hRange hdr s w hb j k)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
