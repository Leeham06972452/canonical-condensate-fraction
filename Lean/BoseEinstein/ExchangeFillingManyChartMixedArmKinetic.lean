import BoseEinstein.ExchangeFillingManyChartOccupationKinetic
import BoseEinstein.ExchangeFillingManyChartHardSphereArmKinetic

/-! A simultaneous kinetic bound using the physical hard-sphere spectrum and ideal auxiliary spectra. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Finset MeasureTheory Set
open scoped BigOperators Classical ENNReal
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

local instance manyChartMixedArmKineticFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

omit [MeasurableSpace C] in
/-- Smooth symmetric native waves whose original physical arm lies in its
strict Dirichlet support for every actual occupation and every spectator. -/
def manyChartHardSphereBosonicCore (a : SideLength) : Set ((I → Point) → ℂ) :=
  {V ∈ manyChartSmoothBosonicCore | ∀ (k : Occ) (y : ExchangeSectorSpectators (X := Tori) k.val none),
    tsupport (fun x ↦ physicalGroupedArmValue k none V (x, y)) ⊆ hardSphereDomain B[k,none] a.val}

set_option maxHeartbeats 1350000 in
/-- Both the actual hard-sphere output and all ideal auxiliary/discarded
output diagonals use the same native form and its single total kinetic bound. -/
theorem exists_manyChartHardSphereBosonicCore_armKinetic (a : SideLength) (w : BoundedRepulsion)
    {J : Occ → S → Type*} [∀ k, Countable (J k none)]
    (A : ∀ k, ∀ s, HilbertBasis (J k s) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure η k.val s)))
    (u : nativeWave) (e : I × Fin 3 → nativeWave)
    (hGraph : (u, e) ∈ closure (outputDirectionalJets (manyChartHardSphereBosonicCore a))) :
    ∃ E : Occ → S → ℝ,
      (∀ k, HasSum (fun n : HardSphereEigenIndex B[k,none] a ↦ hardSphereEigenenergy B[k,none] a n *
        (localExchangeOutputMarginal (A k none) (physicalGroupedArmWave k none u)
          (localExchangeRankOne (hardSphereEigenvector B[k,none] a n).val)).re) (E k none)) ∧
      (∀ k s, s ≠ none → HasSum (fun n : Occupation (k.val s) ↦ occupationKineticEnergy (outputSpeciesSide L M s) n *
        (localExchangeOutputMarginal (A k s) (physicalGroupedArmWave k s u)
          (localExchangeRankOne ((occupationBasis B[k,s]) n).val)).re) (E k s)) ∧
      (∑ k, ∑ s, E k s) ≤ ∑ q, ‖e q‖ ^ 2 := by
  let G := manyChartHardSphereBosonicCore (C := C) (L := L) (M := M) (m := m) a
  have H (V) (hV : V ∈ G) : ∃ c : ℝ, ∀ x, ‖V x‖ ≤ c := by
    obtain ⟨c, _, hc⟩ := exists_bound_outputBranchSmooth hV.1.1
    exact ⟨c, hc⟩
  choose E₀ hSum₀ hE₀ using fun k : Occ ↦
    exists_physicalGroupedArm_hardSphereKinetic_of_graph k none a (A k none) G H
      (fun V hV ↦ ⟨fun y ↦ SmoothTest.ofContDiff _ _ (fun x ↦ physicalGroupedArmValue k none V (x, y))
          (contDiff_physicalGroupedArmValue k none hV.1.1 y) (hV.2 k y),
        fun _ _ ↦ rfl, fun y σ x ↦ physicalGroupedArmValue_symmetric k none hV.1.2 y σ x⟩) u e hGraph
  choose E₁ hSum₁ hE₁ using fun (k : Occ) (s : S) ↦
    exists_physicalGroupedArm_kinetic_of_graph k s (v := .bounded w) (A k s) G H
      (fun _ hV ↦ ⟨physicalGroupedArmBoundedSmoothTest k s w hV.1.1, fun _ _ ↦ rfl,
        fun y σ x ↦ physicalGroupedArmValue_symmetric k s hV.1.2 y σ x⟩) u e hGraph
  let E (k : Occ) (s : S) := if s = none then E₀ k else E₁ k s
  have hE (k : Occ) (s : S) : E k s ≤
      ∑ q : Direction B[k,s], ‖physicalGroupedArmWave k s (e (physicalGroupedNativeLabel k ⟨s, q.1⟩, q.2))‖ ^ 2 := by
    by_cases hs : s = none
    · subst s; exact (ite_eq_left rfl).trans_le (hE₀ k)
    · exact (ite_eq_right hs).trans_le (hE₁ k s)
  refine ⟨E, fun k ↦ by simpa only [E, ite_eq_left rfl] using hSum₀ k,
    fun k s hs ↦ by simpa only [E, ite_eq_right hs] using hSum₁ k s,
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
