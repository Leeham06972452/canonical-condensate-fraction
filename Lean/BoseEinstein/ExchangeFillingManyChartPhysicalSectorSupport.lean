import BoseEinstein.ExchangeFillingManyChartPhysicalOutput
import BoseEinstein.ExchangeFillingOccupationArmSymmetry

/-! Support and permutation invariance survive the physical coordinate identification. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

open private measurePreserving_exchangeSectorPermute from BoseEinstein.ExchangeFillingFockReblockingWave

variable {C : Type} [Fintype C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "Tori" => fun t : S ↦ Torus (outputSpeciesSide L M t)
local notation "η" => fun t : S ↦ (volume : Measure (Tori t))

set_option maxHeartbeats 1300000 in
/-- The exact physical coordinates preserve bosonic symmetry in every arm. -/
theorem physicalOutputSectorWave_mem_bosonic (k : S → ℕ) (W : exchangeBosonicSector μ k) :
    physicalOutputSectorWave k W.val ∈ exchangeBosonicSector η k := by
  let e := physicalOutputSectorEquiv (L := L) (M := M) k
  let he := (measurePreserving_physicalOutputSectorEquiv (L := L) (M := M) k).symm e
  let V := physicalOutputSectorWave k W.val
  apply (mem_exchangeBosonicSector η k V).2
  intro σ
  let p (x : ExchangeSectorPositions Tori k) := fun t i ↦ x t (σ t i)
  let q (x : ExchangeSectorPositions (outputTorus L M) k) := fun t i ↦ x t (σ t i)
  have hp : MeasurePreserving p (exchangeSectorMeasure η k) (exchangeSectorMeasure η k) :=
    measurePreserving_exchangeSectorPermute η k σ
  have hq : MeasurePreserving q (exchangeSectorMeasure μ k) (exchangeSectorMeasure μ k) :=
    measurePreserving_exchangeSectorPermute μ k σ
  have hEq := (mem_exchangeBosonicSector μ k W.val).1 W.property σ
  have hW := Lp.coeFn_compMeasurePreserving W.val hq
  change exchangeSectorPermuteL2 μ k σ W.val =ᵐ[exchangeSectorMeasure μ k] W.val ∘ q at hW
  rw [hEq] at hW
  have hV : V =ᵐ[exchangeSectorMeasure η k] W.val ∘ e.symm := Lp.coeFn_compMeasurePreserving W.val he
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving V hp, hV, hp.quasiMeasurePreserving.ae hV,
    he.quasiMeasurePreserving.ae hW] with x h₁ h₂ h₃ h₄
  change exchangeSectorPermuteL2 η k σ V x = V (p x) at h₁
  exact (h₁.trans h₃).trans (h₄.symm.trans h₂.symm)

/-- The strict physical hard core is unchanged by transport to the exact
physical torus of the selected arm. -/
theorem physicalOutputSectorWave_ae_hardSphere (k : S → ℕ) (a : SideLength) (W : ExchangeSectorL2 μ k)
    (h : ∀ᵐ z ∂exchangeSectorMeasure μ k, W z = 0 ∨ z none ∈ hardSphereDomain ⟨k none, L⟩ a.val) :
    ∀ᵐ z ∂exchangeSectorMeasure η k, physicalOutputSectorWave k W z = 0 ∨ z none ∈ hardSphereDomain ⟨k none, L⟩ a.val := by
  let e := physicalOutputSectorEquiv (L := L) (M := M) k
  let he := (measurePreserving_physicalOutputSectorEquiv (L := L) (M := M) k).symm e
  have hW : physicalOutputSectorWave k W =ᵐ[exchangeSectorMeasure η k] W ∘ e.symm := Lp.coeFn_compMeasurePreserving W he
  filter_upwards [he.quasiMeasurePreserving.ae h, hW] with x hx hEq
  rw [hEq]
  exact hx

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
