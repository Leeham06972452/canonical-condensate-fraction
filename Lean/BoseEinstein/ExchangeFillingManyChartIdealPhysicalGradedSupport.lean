import BoseEinstein.ExchangeFillingManyChartPhysicalFock
import BoseEinstein.ExchangeFillingManyChartPhysicalSectorSupport
import BoseEinstein.ExchangeFillingManyChartIdealOutputPhysicalCore

/-! Exact support and symmetry of the actual canonical physical marginal in measured Fock coordinates. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private auxiliaryPhysicalOccupationWave_apply_of_total auxiliaryPhysicalOccupationWave_apply_of_other
  from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe

variable {C : Type} [Fintype C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide L M t)))
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "s₀" => (none : S)
local notation "Rest" => ({t : S // t ≠ s₀} → ℕ)
local notation "counts" => exchangeFillingGradedArmCounts s₀

set_option maxHeartbeats 1650000 in
private theorem selectedPhysicalSupportAndSymmetry (a : SideLength) (ψ : ExchangeFillingOccupationAmbient η)
    (k : S → ℕ) (n : ℕ) (hn : k s₀ = n)
    (hSupp : ∀ᵐ x ∂exchangeSectorMeasure η k, ψ k x = 0 ∨ x none ∈ hardSphereDomain ⟨k s₀, L⟩ a.val)
    (hSym : ψ k ∈ exchangeBosonicSector η k) :
    let f := exchangeFillingSelectedArmWave (outputSpeciesSide L M) s₀ ψ k n hn
    let ν := (volume : Measure (Configuration ⟨n, L⟩)).prod (exchangeSectorSpectatorMeasure η k s₀)
    (∀ᵐ z ∂ν, z.1 ∉ hardSphereDomain ⟨n, L⟩ a.val → f z = 0) ∧
    ∀ σ : Equiv.Perm (Fin n), ∀ᵐ z ∂ν, f (relabelConfiguration ⟨n, L⟩ σ z.1, z.2) = f z := by
  subst n
  intro f ν
  refine ⟨?_, fun σ ↦ ?_⟩
  · filter_upwards [exchangeSectorArmWave_ae_support η k s₀ (ψ k)
      (· ∈ hardSphereDomain ⟨k s₀, L⟩ a.val) hSupp] with z hz hBad
    exact hz.resolve_right hBad
  · have h := exchangeSectorArmWave_ae_relabel η k s₀ ⟨ψ k, hSym⟩ σ
    filter_upwards [h] with z hz
    rw [show relabelConfiguration ⟨k s₀, L⟩ σ z.1 = z.1 ∘ σ from funext (relabelConfiguration_apply _ _ _)]
    exact hz

variable [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]

set_option maxHeartbeats 1650000 in
/-- Every actual outgoing canonical hard-sphere Fock slice has its strict
original physical support and bosonic symmetry in the measured arm. -/
theorem manyChartIdealUpper_physicalGradedSupport {b : Box} {a : SideLength}
    (F : ExchangeFillingNativeChartFamily C b.side M) {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (ha : a.val ≤ 2 * r)
    (s : SectorSpectralTrial b (.hardSphere a)) (w : BoundedRepulsion) (hb : 0 < b.particles)
    (j : ManyChartIdealInputLabel s C) (n : ℕ) (d : Rest) :
    let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb j
    let ψ := auxiliaryPhysicalOccupationWave N W
    let f := physicalGradedArmWave ψ n d
    let ν := (volume : Measure (Configuration ⟨n, b.side⟩)).prod
      (exchangeSectorSpectatorMeasure (fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide b.side M t)))) (counts n d) s₀)
    (∀ᵐ z ∂ν, z.1 ∉ hardSphereDomain ⟨n, b.side⟩ a.val → f z = 0) ∧
    ∀ σ : Equiv.Perm (Fin n), ∀ᵐ z ∂ν, f (relabelConfiguration ⟨n, b.side⟩ σ z.1, z.2) = f z := by
  intro N W ψ f ν
  let k := counts n d
  let η₀ := fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide b.side M t)))
  have hCore : (∀ᵐ x ∂exchangeSectorMeasure η₀ k, ψ k x = 0 ∨ x none ∈ hardSphereDomain ⟨k s₀, b.side⟩ a.val) ∧
      ψ k ∈ exchangeBosonicSector η₀ k := by
    by_cases h : (∑ t, k t) = N
    · let x : ExchangeOccupations S (Fintype.card (Fin N)) := ⟨k, h.trans (Fintype.card_fin _).symm⟩
      have hΨ : ψ k = physicalOutputSectorWave k (W x).val := auxiliaryPhysicalOccupationWave_apply_of_total N W x
      rw [hΨ]
      exact ⟨physicalOutputSectorWave_ae_hardSphere k a (W x).val
        (F.ae_manyChartIdealUpperOutput_physicalStrictCore hK hr hF hRange ha s w hb j x),
        physicalOutputSectorWave_mem_bosonic k (W x)⟩
    · rw [auxiliaryPhysicalOccupationWave_apply_of_other N W k h]
      refine ⟨?_, Submodule.zero_mem _⟩
      filter_upwards [Lp.coeFn_zero ℂ («μ» := exchangeSectorMeasure η₀ k) (p := 2)] with x hx
      exact Or.inl hx
  exact selectedPhysicalSupportAndSymmetry a ψ k n (exchangeFillingGradedArmCounts_self s₀ n d) hCore.1 hCore.2

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
