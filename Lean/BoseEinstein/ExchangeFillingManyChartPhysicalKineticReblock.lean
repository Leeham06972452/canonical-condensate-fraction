import BoseEinstein.ExchangeFillingManyChartPhysicalGroupedDerivative

/-! Exact total kinetic identity in the physical occupation and spectator coordinates. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped BigOperators Classical ENNReal
noncomputable section

open private exchangeFibresFin exchangeOccupationRepresentative exchangeOccupationRepresentative_spec
  from BoseEinstein.ExchangeFillingFockReblockingWave

variable {C : Type} [Fintype C] [MeasurableSpace C] {L M : SideLength} {m : ℕ}
local notation "I" => Fin (m + 1)
local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Tori" => fun s : S ↦ Torus (outputSpeciesSide L M s)
local notation "Occ" => ExchangeOccupations S (Fintype.card I)
local notation "nativeVolume" => Measure.pi (fun _ : I ↦ pointVolume C L M)
local notation "W" => Lp ℂ 2 nativeVolume
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Tori s))

local instance manyChartPhysicalKineticFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

/-- The true physical occupation shift derivative can be read by first reblocking its native tag. -/
theorem physicalGroupedOutputDerivative_eq_tagged (e : I × Fin 3 → W) (k : Occ)
    (q : (Σ s, Fin (k.val s)) × Fin 3) :
    physicalGroupedOutputWave k (e (physicalGroupedNativeLabel k q.1, q.2)) = physicalOutputSectorWave k.val
      (exchangeFillingTaggedReblockedDerivative μ (fun j ↦ outputTagging (e j)) k q) := by
  unfold exchangeFillingTaggedReblockedDerivative
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  rfl

set_option maxHeartbeats 900000 in
/-- The native graph has exactly the same total kinetic norm in all Cartesian
arm and spectator coordinates of its true physical occupation output. -/
theorem sum_norm_sq_physicalGroupedOutputDerivatives
    (A : Set ((I → Point) → ℂ)) (hSym : ∀ V ∈ A, ∀ (σ : Equiv.Perm I) z, V (z ∘ σ) = V z)
    (u : W) (e : I × Fin 3 → W) (hGraph : (u, e) ∈ closure (outputDirectionalJets A)) :
    (∑ k : Occ, ∑ q : (Σ s, Fin (k.val s)) × Fin 3,
      ‖exchangeSectorArmWave η k.val q.1.1
        (physicalGroupedOutputWave k (e (physicalGroupedNativeLabel k q.1, q.2)))‖ ^ 2) = ∑ q, ‖e q‖ ^ 2 := by
  have hCov := derivative_equivariant_of_mem_outputDirectionalJets_closure A hSym (u, e) hGraph
  have hTag := outputTagging_derivative_equivariant e hCov
  simp_rw [physicalGroupedOutputDerivative_eq_tagged, LinearIsometry.norm_map]
  have h := sum_norm_sq_exchangeFillingTaggedReblockedDerivative μ (fun j ↦ outputTagging (e j)) hTag
  simpa only [LinearIsometry.norm_map] using h

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
