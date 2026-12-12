import BoseEinstein.ExchangeFillingManyChartPhysicalArmSpectralKinetic
import BoseEinstein.ExchangeFillingManyChartSmoothSlices
import BoseEinstein.ExchangeFillingNativeManyChartOccupations

/-! Kinetic energy of the actual many-chart bosonic occupation blocks. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Finset MeasureTheory Set
open scoped BigOperators Classical ENNReal
noncomputable section

open private exchangeReblockComponent exchangeOccupationRepresentative exchangeOccupationRepresentative_spec
  from BoseEinstein.ExchangeFillingFockReblockingWave

variable {C : Type} [Fintype C] [MeasurableSpace C] {L M : SideLength} {m : ℕ}
local notation "I" => Fin (m + 1)
local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Tori" => fun s : S ↦ Torus (outputSpeciesSide L M s)
local notation "Occ" => ExchangeOccupations S (Fintype.card I)
local notation "η" => fun s : S ↦ (volume : Measure (Tori s))
local notation "nativeVolume" => Measure.pi (fun _ : I ↦ pointVolume C L M)
local notation "nativeWave" => Lp ℂ 2 nativeVolume
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "B[" k "," s "]" => Box.mk ((Subtype.val k) s) (outputSpeciesSide L M s)

local instance manyChartOccupationKineticFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option maxHeartbeats 1000000 in
/-- The graph projection is exactly the native normalized bosonic reblock,
transported to the ordinary physical torus in each arm. -/
theorem physicalGroupedOutputWave_eq_bosonicReblock (u : nativeWave)
    (hu : exchangeFillingAssignmentIsometry μ (outputTagging u) ∈ exchangeBosonicLabelled μ)
    (k : Occ) : physicalGroupedOutputWave k u =
      physicalOutputSectorWave k.val ((exchangeBosonicReblock μ ⟨exchangeFillingAssignmentIsometry μ (outputTagging u), hu⟩) k).val := by
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let v := exchangeFillingAssignmentIsometry μ (outputTagging u)
  let r := Real.sqrt (Fintype.card (ExchangeOccupationFiber k))
  have hR : ((exchangeBosonicReblock μ ⟨v, hu⟩) k).val = (r : ℂ) • exchangeGroupSector μ a k ha (v a) := by
    change (exchangeReblockComponent μ ⟨v, hu⟩ k).val = _
    simp only [exchangeReblockComponent, Submodule.coe_smul_of_tower, r, a]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    congr 4
    exact @Fintype.card_congr _ _ (exchangeOccupationFiberFintype k) _ (Equiv.refl _)
  rw [hR]
  unfold physicalGroupedOutputWave
  simp only [smul_apply, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [map_smul]
  rfl

/-- Branchwise smooth symmetric native waves form the approximating kinetic core. -/
def manyChartSmoothBosonicCore : Set ((I → Point) → ℂ) :=
  {V | OutputBranchSmooth V ∧ ∀ (σ : Equiv.Perm I) z, V (z ∘ σ) = V z}

set_option maxHeartbeats 1200000 in
/-- Summing the finite kinetic diagonals of all occupation blocks and arms
bounds their total energy by the actual native form kinetic. -/
theorem exists_manyChartSmoothBosonicCore_armKinetic (w : BoundedRepulsion)
    {J : Occ → S → Type*}
    (A : ∀ k, ∀ s, HilbertBasis (J k s) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure η k.val s)))
    (u : nativeWave) (e : I × Fin 3 → nativeWave)
    (hGraph : (u, e) ∈ closure (outputDirectionalJets manyChartSmoothBosonicCore)) :
    ∃ E : Occ → S → ℝ,
      (∀ k s, HasSum (fun n : Occupation (k.val s) ↦ occupationKineticEnergy (outputSpeciesSide L M s) n *
        (localExchangeOutputMarginal (A k s) (physicalGroupedArmWave k s u)
          (localExchangeRankOne ((occupationBasis B[k,s]) n).val)).re) (E k s)) ∧
      (∑ k, ∑ s, E k s) ≤ ∑ q, ‖e q‖ ^ 2 := by
  choose E hSum hE using fun (k : Occ) (s : S) ↦
    exists_physicalGroupedArm_kinetic_of_graph k s (v := .bounded w) (A k s) manyChartSmoothBosonicCore
      (fun _ hV ↦ let ⟨c, _, hB⟩ := exists_bound_outputBranchSmooth hV.1; ⟨c, hB⟩)
      (fun _ hV ↦ ⟨physicalGroupedArmBoundedSmoothTest k s w hV.1, fun _ _ ↦ rfl,
        fun y σ x ↦ physicalGroupedArmValue_symmetric k s hV.2 y σ x⟩) u e hGraph
  refine ⟨E, hSum, (sum_le_sum fun k _ ↦ sum_le_sum fun s _ ↦ hE k s).trans ?_⟩
  rw [← sum_norm_sq_physicalGroupedOutputDerivatives manyChartSmoothBosonicCore (fun _ hV ↦ hV.2) u e hGraph]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k _
  let j : (Σ s : S, Direction B[k,s]) ≃ (Σ s : S, Fin (k.val s)) × Fin 3 :=
    ⟨fun q ↦ (⟨q.1, q.2.1⟩, q.2.2), fun q ↦ ⟨q.1.1, q.1.2, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let f (q : Σ s : S, Direction B[k,s]) :=
    ‖physicalGroupedArmWave k q.1 (e (physicalGroupedNativeLabel k ⟨q.1, q.2.1⟩, q.2.2))‖ ^ 2
  calc
    _ = ∑ q, f q := (Fintype.sum_sigma f).symm
    _ = _ := Fintype.sum_equiv j f _ (fun _ ↦ rfl)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
