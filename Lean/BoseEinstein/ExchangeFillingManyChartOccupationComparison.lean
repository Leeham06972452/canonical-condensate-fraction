import BoseEinstein.ExchangeFillingNativeManyChartOccupationSupport
import BoseEinstein.ExchangeFillingNativeManyChartComparisonSupport
import BoseEinstein.ExchangeFillingManyChartSymmetricInputHardCore
import BoseEinstein.ExchangeFillingManyChartArmColumns

/-! The actual independent upper occupation blocks exclude every comparison-core pair on the grid. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "Label" => Fin (m + 1)
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)
local notation "S" => Option (C × Bool)
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)
local notation "OccupationBlock" => ExchangeOccupations S (Fintype.card Label)

set_option maxHeartbeats 1600000 in
/-- Exact upper hard-core exclusion for the actual grouped auxiliary positions. -/
theorem ae_upperOccupations_auxiliaryPlateau_exclusion {K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (hr : r < 3 * K / 2) (screen : ℝ) (c : C)
    (u : Lp ℂ 2 ν) (U : (Label → InputPoint) → ℂ) (hU : Measurable U)
    (hRep : u =ᵐ[ν] U) (hSym : ∀ (σ : Equiv.Perm Label) x, U (x ∘ σ) = U x)
    (hCore : ∀ᵐ z ∂ν, U z = 0 ∨ ∀ a b : Label, a ≠ b → ∀ x y : Torus L,
      z a = .inl x → z b = .inl y → r < torusDistance L x y) (k : OccupationBlock) :
    let s : S := some (c, false)
    let V := (F.upperOccupations K screen u U hU hRep hSym k).val
    ∀ᵐ x ∂exchangeSectorMeasure SpeciesVolume k.val, V x = 0 ∨ ∀ i j : Fin (k.val s), i ≠ j →
      localExchangeLift M (F.auxiliaryOrigin c) (x s i) ∈ localExchangeInset (5 * K) (3 * K / 2) →
      localExchangeLift M (F.auxiliaryOrigin c) (x s j) ∈ localExchangeInset (5 * K) (3 * K / 2) →
      r < torusDistance M (x s i) (x s j) := by
  intro s V
  let θ := (F.upperScreenAngle K screen : Label → (Label → InputPoint) → ℝ)
  have hTheta := F.measurable_upperScreenAngle (ι := Label) K screen
  have h0 := F.upperScreenAngle_physical_zero (m := m) K screen
  have hNative := F.ae_canonicalUpper_joint_auxiliaryPlateau_exclusion hK hF hr c θ hTheta h0 U hU hCore
  have hRead := F.jointOccupations_ae_nativeValue θ hTheta h0 (F.upperScreenAngle_relabel K screen) u U hU hRep hSym k
  have hPush := (quasiMeasurePreserving_occupationNativePositions k).ae hNative
  filter_upwards [hRead, hPush] with x hx hP
  rcases hP with hP | hP
  · left
    rw [show V x = _ from hx, hP, mul_zero]
  · right
    intro i j hij hi hj
    obtain ⟨e, he⟩ := occupationNativePositions_apply_species k x
    exact hP (e ⟨s, i⟩) (e ⟨s, j⟩) (fun h ↦ hij ((Sigma.mk.inj_iff.mp (e.injective h)).2.eq))
      (x s i) (x s j) (he s i) (he s j) hi hj

set_option maxHeartbeats 1800000 in
/-- The comparison range is excluded on every refined auxiliary grid cell
by the actual hard-sphere canonical product, before forming the marginal. -/
theorem ae_upperProductOccupations_auxiliaryGrid_exclusion
    {K r d l : ℝ} {n : ℕ} (hK : 0 < K) (hF : F.IsCanonicalUpper K) (hr : r < 3 * K / 2)
    (screen : ℝ) (c : C) (hc : F.auxiliaryOrigin c = exchangeUpperAuxiliaryChartCorner M K)
    (hl : 0 < l) (hd : d ≤ 2 * K) (hn : l * (n : ℝ) = d)
    (q : Option C → ℕ) (E : (Σ s, Fin (q s)) ≃ Label)
    (u : ∀ s, Jet (inputSpeciesBox L M q s)) (a : SideLength) (ha : r < a.val)
    (hu : u none ∈ formDomain (inputSpeciesBox L M q none) (.hardSphere a)) (k : OccupationBlock) :
    let U := symmetricProductInputRepresentative L M q E u
    let v := (symmetricProductJetAt L M q E u).1
    let W := F.upperOccupations K screen v U (measurable_symmetricProductInputRepresentative L M q E u)
      (symmetricProductInputRepresentative_ae L M q E u) (symmetricProductInputRepresentative_symmetric L M q E u)
    let s : S := some (c, false)
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    ∀ᵐ x ∂exchangeSectorMeasure SpeciesVolume k.val, (W k).val x = 0 ∨ ∀ i j : Fin (k.val s), i ≠ j →
      x s ∈ localTorusGridPairSupport ⟨k.val s, M⟩ base l (localSubdivisionFinset n) i j →
      r < torusDistance M (x s i) (x s j) := by
  intro U v W s base
  have hCore := symmetricProductInputRepresentative_ae_physicalHardCore L M q E u a hu
  have h := F.ae_upperOccupations_auxiliaryPlateau_exclusion hK hF hr screen c v U
    (measurable_symmetricProductInputRepresentative L M q E u) (symmetricProductInputRepresentative_ae L M q E u)
    (symmetricProductInputRepresentative_symmetric L M q E u)
    (hCore.mono (fun _ hz ↦ hz.imp_right (fun h i j hij x y hx hy ↦ ha.trans_le (h i j hij x y hx hy)))) k
  have hM : 5 * K ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  filter_upwards [h] with x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  right
  intro i j hij hGrid
  obtain ⟨k', hk', hi, hj⟩ := mem_iUnion₂.mp hGrid
  have hCell := exchangeUpperAuxiliaryChart_subcell_eq_grid M hK hM hl hd hn hk'
  have hMem {y : Torus M} (hy : y ∈ localTorusPositionLift M ⁻¹' localHalfOpenCube (localGridOrigin base l k') l) :
      localExchangeLift M (F.auxiliaryOrigin c) y ∈ localExchangeInset (5 * K) (3 * K / 2) := by
    apply exchangeUpperPlateauSubcell_subset_inset hl hd hn hk'
    change y ∈ localExchangeLift M (F.auxiliaryOrigin c) ⁻¹' exchangeUpperPlateauSubcell K d l k'
    rw [hc, hCell]
    exact hy
  exact hx i j hij (hMem hi) (hMem hj)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
