import BoseEinstein.WarmTransportOrderedHomeLabels

/-! Exact observed terminal counts in the held label and position
coordinates of a physical retained-set stratum. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1250000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "E" => s.warmTransportOrderedClosedRoute t mark hRoot
local notation "retain" => s.warmTransportRetainedMovingSet t
local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen

/-- On its actual retained-set stratum, the held home test picks exactly
the physical retained labels whose incoming anchors are in that home. -/
theorem mem_warmTransportOrderedHomeLabels_iff_retained (r : ℝ)
    (home sites : Set X) (z : C)
    (hStratum : retain r sites z.1.1 = G) (i : Fin (m + 1)) :
    i ∈ labels home (E z).1 ↔ mark i ∈ retain r home z.1.1 := by
  let a := (E z).1
  let u := (E z).2
  have hx := s.warmTransportOrderedIncomingAnchor_eq_physical t mark hRoot hFrozen a u i
  have hBack : (E).symm (a,u) = z := (E).symm_apply_apply z
  rw [hBack] at hx
  have hG : mark i ∈ retain r sites z.1.1 :=
    hStratum.symm ▸ (deletionOrderedRouteLabels mark i).property
  obtain ⟨hf, hAux, hSel, _, hNear⟩ := (Finset.mem_filter.mp hG).2
  simp only [warmTransportOrderedHomeLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  change s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen a i ∈ home ↔ _
  rw [hx]
  constructor
  · intro hHome
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hAux, hSel, hHome, hNear⟩
  · intro hHome
    obtain ⟨_, _, _, hAnchor, _⟩ := (Finset.mem_filter.mp hHome).2
    exact hAnchor

set_option maxHeartbeats 1700000 in
/-- Every terminal-region indicator in the observed physical sum is
read once in the held-home labels and ordered positions. -/
theorem sum_warmTransportRetainedMovingSet_eq_orderedHomeLabels {V : Type*} [AddCommMonoid V]
    (r : ℝ) (home sites : Set X) (hSubset : home ⊆ sites) (z : C)
    (hStratum : retain r sites z.1.1 = G) (f : X → V) :
    (∑ j ∈ retain r home z.1.1, f (s.physicalFreezeEnds z.1 j 0)) =
      ∑ i ∈ labels home (E z).1, f ((E z).2 i) := by
  have hMem := s.mem_warmTransportOrderedHomeLabels_iff_retained t mark hRoot hFrozen r home sites
    z hStratum
  symm
  apply Finset.sum_bij (fun i _ ↦ mark i)
  · exact fun i hi ↦ (hMem i).mp hi
  · intro i hi j hj he
    exact mark.injective he
  · intro j hj
    obtain ⟨hf, hAux, hSel, hHome, hNear⟩ := (Finset.mem_filter.mp hj).2
    have hJ : j ∈ retain r sites z.1.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hAux, hSel, hSubset hHome, hNear⟩
    rw [hStratum] at hJ
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hJ
    exact ⟨i, (hMem i).mpr (hi.symm ▸ hj), hi⟩
  · intro i hi
    apply congrArg f
    rw [s.warmTransportOrderedClosedRoute_position t mark hRoot]
    simp only [physicalFreezeEnds, freezeMarkPosition, projectLiftedExterior, s.freezePins_eq_exposed]
    rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
