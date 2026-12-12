import BoseEinstein.ExchangeFillingManyChartLowerHardSphereCore
import BoseEinstein.ExchangeFillingManyChartHardSphereArmKinetic

/-! A single lower kinetic bound with the true retained Dirichlet spectra. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Finset MeasureTheory Set
open scoped BigOperators Classical ENNReal Topology
noncomputable section

variable {C : Type} [Fintype C] [MeasurableSpace C] {L M : SideLength} {m : ℕ}
local notation "I" => Fin (m + 1)
local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Tori" => fun s : S ↦ Torus (outputSpeciesSide L M s)
local notation "Occ" => ExchangeOccupations S (Fintype.card I)
local notation "η" => fun s : S ↦ (volume : Measure (Tori s))
local notation "nativeVolume" => Measure.pi (fun _ : I ↦ pointVolume C L M)
local notation "nativeWave" => Lp ℂ 2 nativeVolume
local notation "B[" k "," s "]" => Box.mk ((Subtype.val k) s) (outputSpeciesSide L M s)

local instance manyChartLowerHardSphereKineticFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option maxHeartbeats 1450000 in
/-- The actual closed lower graph preserves each selected live-arm exclusion
in the measured Cartesian arm and its joint spectator space. -/
theorem ae_physicalGroupedArmWave_lowerHardSphereCore (a : SideLength) (k : Occ) (s : S)
    (hs : IsLowerLiveSpecies s) (u : nativeWave) (e : I × Fin 3 → nativeWave)
    (hGraph : (u, e) ∈ closure (outputDirectionalJets (manyChartLowerHardSphereBosonicCore a))) :
    ∀ᵐ z ∂((volume : Measure (Configuration B[k,s])).prod (exchangeSectorSpectatorMeasure η k.val s)),
      z.1 ∉ hardSphereDomain B[k,s] a.val → physicalGroupedArmWave k s u z = 0 := by
  let b := B[k,s]
  obtain ⟨X, hX, hLim⟩ := mem_closure_iff_seq_limit.mp hGraph
  choose V hV hMeas hDiff hVLp hDLp hEq using hX
  let W := physicalGroupedArmWave (L := L) (M := M) k s
  have hFirst : Tendsto (fun n ↦ (X n).1) atTop (𝓝 u) := (continuous_fst.tendsto (u, e)).comp hLim
  have hLimU : Tendsto (fun n ↦ W (X n).1) atTop (𝓝 (W u)) := (W.continuous.tendsto u).comp hFirst
  have hBad : MeasurableSet {z : Configuration b × ExchangeSectorSpectators (X := Tori) k.val s |
      z.1 ∉ hardSphereDomain b a.val} := ((isOpen_hardSphereDomain b a.val).measurableSet.preimage measurable_fst).compl
  refine ae_eq_zero_of_tendsto_exchangeFilling_on_measurableSet hBad hLimU (fun n ↦ ?_)
  have hRep : (X n).1 =ᵐ[nativeVolume] V n := by
    rw [hEq n]
    exact (hVLp n).coeFn_toLp
  filter_upwards [physicalGroupedArmWave_ae k s (X n).1 (V n) hRep] with z hz hOut
  rw [hz]
  by_contra hNonzero
  exact hOut ((hV n).2 k s hs z.2 (subset_tsupport _ hNonzero))

set_option maxHeartbeats 1750000 in
/-- The physical and all live hard-sphere output and the discarded periodic
output diagonals use the same native form and its single total kinetic bound. -/
theorem exists_manyChartLowerHardSphereBosonicCore_armKinetic (a : SideLength) (w : BoundedRepulsion)
    {J : Occ → S → Type*} [∀ k s, Countable (J k s)]
    (A : ∀ k, ∀ s, HilbertBasis (J k s) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure η k.val s)))
    (u : nativeWave) (e : I × Fin 3 → nativeWave)
    (hGraph : (u, e) ∈ closure (outputDirectionalJets (manyChartLowerHardSphereBosonicCore a))) :
    ∃ E : Occ → S → ℝ,
      (∀ k s, IsLowerLiveSpecies s → HasSum (fun n : HardSphereEigenIndex B[k,s] a ↦ hardSphereEigenenergy B[k,s] a n *
        (localExchangeOutputMarginal (A k s) (physicalGroupedArmWave k s u)
          (localExchangeRankOne (hardSphereEigenvector B[k,s] a n).val)).re) (E k s)) ∧
      (∀ k s, ¬ IsLowerLiveSpecies s → HasSum (fun n : Occupation (k.val s) ↦ occupationKineticEnergy (outputSpeciesSide L M s) n *
        (localExchangeOutputMarginal (A k s) (physicalGroupedArmWave k s u)
          (localExchangeRankOne ((occupationBasis B[k,s]) n).val)).re) (E k s)) ∧
      (∑ k, ∑ s, E k s) ≤ ∑ q, ‖e q‖ ^ 2 := by
  let G := manyChartLowerHardSphereBosonicCore (C := C) (L := L) (M := M) (m := m) a
  have H (V) (hV : V ∈ G) : ∃ c : ℝ, ∀ x, ‖V x‖ ≤ c := by
    obtain ⟨c, _, hc⟩ := exists_bound_outputBranchSmooth hV.1.1
    exact ⟨c, hc⟩
  choose E₀ hSum₀ hE₀ using fun (k : Occ) (s : S) (hs : IsLowerLiveSpecies s) ↦
    exists_physicalGroupedArm_hardSphereKinetic_of_graph k s a (A k s) G H
      (fun V hV ↦ ⟨fun y ↦ SmoothTest.ofContDiff _ _ (fun x ↦ physicalGroupedArmValue k s V (x, y))
          (contDiff_physicalGroupedArmValue k s hV.1.1 y) (hV.2 k s hs y),
        fun _ _ ↦ rfl, fun y σ x ↦ physicalGroupedArmValue_symmetric k s hV.1.2 y σ x⟩) u e hGraph
  choose E₁ hSum₁ hE₁ using fun (k : Occ) (s : S) ↦
    exists_physicalGroupedArm_kinetic_of_graph k s (v := .bounded w) (A k s) G H
      (fun _ hV ↦ ⟨physicalGroupedArmBoundedSmoothTest k s w hV.1.1, fun _ _ ↦ rfl,
        fun y σ x ↦ physicalGroupedArmValue_symmetric k s hV.1.2 y σ x⟩) u e hGraph
  let E (k : Occ) (s : S) := if h : IsLowerLiveSpecies s then E₀ k s h else E₁ k s
  have hE (k : Occ) (s : S) : E k s ≤
      ∑ q : Direction B[k,s], ‖physicalGroupedArmWave k s (e (physicalGroupedNativeLabel k ⟨s, q.1⟩, q.2))‖ ^ 2 := by
    by_cases hs : IsLowerLiveSpecies s
    · simpa only [E, dite_eq_left hs] using hE₀ k s hs
    · simpa only [E, dite_eq_right hs] using hE₁ k s
  refine ⟨E, fun k s hs ↦ by simpa only [E, dite_eq_left hs] using hSum₀ k s hs,
    fun k s hs ↦ by simpa only [E, dite_eq_right hs] using hSum₁ k s,
    (sum_le_sum fun k _ ↦ sum_le_sum fun s _ ↦ hE k s).trans ?_⟩
  rw [← sum_norm_sq_physicalGroupedOutputDerivatives G (fun _ hV ↦ hV.1.2) u e hGraph]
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


