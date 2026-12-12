import BoseEinstein.ExchangeFillingManyChartIdealOutputPhysicalCore
import BoseEinstein.ExchangeFillingHardSphereColumnWave
import BoseEinstein.ExchangeFillingOccupationArmSymmetry

/-! True hard-sphere physical form columns of the actual upper Gibbs exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Filter Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M a : SideLength} (F : ExchangeFillingNativeChartFamily C b.side M)

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume b.side M (C := C)

/-- The actual physical grouped occupation wave in selected and spectator coordinates. -/
def manyChartIdealUpperPhysicalWave (K r : ℝ) (s : SectorSpectralTrial b (.hardSphere a))
    (w : BoundedRepulsion) (hb : 0 < b.particles) (j : ManyChartIdealInputLabel s C)
    (k : ExchangeOccupations S (Fintype.card (Fin (manyChartIdealInputLastLabel (b := b) j.2 + 1)))) :
    Lp ℂ 2 ((volume : Measure (Configuration ⟨k.val none, b.side⟩)).prod (exchangeSectorSpectatorMeasure μ k.val (none : S))) :=
  exchangeSectorArmWave μ k.val (none : S) (manyChartIdealUpperOutput F K r s w hb j k).val

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1850000 in
/-- Each true outgoing physical block has square-summable hard-sphere form
lifts of its actual spectator columns whenever its measured kinetic
diagonal is finite. The strict hard-sphere support is intrinsic to the
screened exchange and needs no independent assumption. -/
theorem exists_manyChartIdealUpperOutput_physicalFormColumns {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (hdr : a.val ≤ 2 * r)
    (s : SectorSpectralTrial b (.hardSphere a)) (w : BoundedRepulsion) (hb : 0 < b.particles)
    (j : ManyChartIdealInputLabel s C)
    (k : ExchangeOccupations S (Fintype.card (Fin (manyChartIdealInputLastLabel (b := b) j.2 + 1)))) {I J : Type} [Countable I]
    (A : HilbertBasis I ℂ (ConfigurationL2 ⟨k.val none, b.side⟩))
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ k.val (none : S))))
    (hKinetic : Summable (fun i : HardSphereEigenIndex ⟨k.val none, b.side⟩ a ↦ hardSphereEigenenergy ⟨k.val none, b.side⟩ a i *
      (localExchangeOutputMarginal B (F.manyChartIdealUpperPhysicalWave K r s w hb j k)
        (localExchangeRankOne (hardSphereEigenvector ⟨k.val none, b.side⟩ a i).val)).re)) :
    ∃ u : J → hilbertFormDomain ⟨k.val none, b.side⟩ (.hardSphere a), Summable (fun q ↦ ‖u q‖ ^ 2) ∧
      ∀ q, (formEmbedding ⟨k.val none, b.side⟩ (.hardSphere a) (u q)).val =
        localExchangeOutputColumn (F.manyChartIdealUpperPhysicalWave K r s w hb j k) (B q) := by
  let g : Box := ⟨k.val none, b.side⟩
  let f := F.manyChartIdealUpperPhysicalWave K r s w hb j k
  let W := manyChartIdealUpperOutput F K r s w hb j
  have hSupport : ∀ᵐ z ∂((volume : Measure (Configuration g)).prod (exchangeSectorSpectatorMeasure μ k.val (none : S))),
      z.1 ∉ hardSphereDomain g a.val → f z = 0 := by
    filter_upwards [F.ae_manyChartIdealUpperOutput_physicalCartesianCore hK hr hF hRange hdr s w hb j k] with z hz hBad
    exact hz.resolve_right hBad
  have hBos (q : J) : IsBosonic g (localExchangeOutputColumn f (B q)) := by
    apply isBosonic_localExchangeOutputColumn
    intro σ
    have h := exchangeSectorArmWave_ae_relabel μ k.val (none : S) (W k) σ
    filter_upwards [h] with z hz
    have hr : relabelConfiguration g σ z.1 = z.1 ∘ σ := funext (relabelConfiguration_apply g σ z.1)
    rw [hr]
    exact hz
  exact exists_exchangeFillingHardSphereFormColumns g a A B f hSupport hBos hKinetic

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
