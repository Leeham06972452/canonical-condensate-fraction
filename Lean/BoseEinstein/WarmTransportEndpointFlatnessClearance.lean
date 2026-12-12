import BoseEinstein.WarmTransportEndpointFlatnessArmPass
import BoseEinstein.WarmTransportDeletionDensity
import BoseEinstein.DeletionTransportTerminalExclusions

/-! The exact phase-zero exclusions on the terminal endpoint cube. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "L" => b.side
local notation "H" => s.warmTerminalFrozenLayout t r reg clearance cap visitors fill
local notation "vertices" => s.warmTerminalFrozenEndpointVertices t r reg clearance cap visitors fill
local notation "frozenAllowed" => s.warmTerminalFrozenEndpointAllowed t r reg clearance cap visitors fill

/-- Each frozen vertex is counted once across both root sides. The other
active marks supply their phase-zero positions separately. -/
def warmTerminalEndpointExclusionIds (z : Z) : Finset (s.PhysicalFreezeVertex ⊕ s.Active) :=
  (vertices z 0 ∪ vertices z 1).disjSum (Finset.univ.erase t.root)

/-- The positions excluded by the actual grouped and individual tests. -/
def warmTerminalEndpointExclusionCenter (z : Z) : s.PhysicalFreezeVertex ⊕ s.Active → Torus L :=
  Sum.elim (H z).vertexPosition (s.openRootDeletionCenter t z)

local notation "ids" => s.warmTerminalEndpointExclusionIds t r reg clearance cap visitors fill
local notation "center" => s.warmTerminalEndpointExclusionCenter t r reg clearance cap visitors fill
local notation "allowed" => fun z ↦ deletionRetainedFixedAllowed L (ids z) (center z) clearance

set_option maxHeartbeats 700000 in
/-- The one combined exclusion set preserves the exact root mask and
supplies both individual frozen-vertex clearance tests. -/
theorem mem_warmTerminalEndpointAllowed_iff (z : Z) (x : Torus L) :
    x ∈ allowed z ↔
      x ∈ deletionRetainedFixedAllowed L (Finset.univ.erase t.root) (s.openRootDeletionCenter t z) clearance ∧
      x ∈ frozenAllowed z 0 ∧ x ∈ frozenAllowed z 1 := by
  simp only [warmTerminalFrozenEndpointAllowed, deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · intro h
    refine ⟨fun i hi hBall ↦ h (.inr i) ?_ hBall,
      fun f hf hBall ↦ h (.inl f) ?_ hBall, fun f hf hBall ↦ h (.inl f) ?_ hBall⟩
    · exact Finset.inr_mem_disjSum.mpr hi
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_union_left _ hf)
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_union_right _ hf)
  · rintro ⟨hm, h₀, h₁⟩ (f | i) hId hBall
    · have h : f ∈ vertices z 0 ∪ vertices z 1 := Finset.inl_mem_disjSum.mp hId
      exact (Finset.mem_union.mp h).elim (fun hw ↦ h₀ f hw hBall) (fun hw ↦ h₁ f hw hBall)
    · exact hm i (Finset.inr_mem_disjSum.mp hId) hBall

/-- Only a local count of the combined phase-zero exclusions is needed
to obtain the actual permitted subset and its normalized cube volume. -/
theorem warmTerminalEndpointPermitted_of_local_count (z : Z)
    {U : Set (Torus L)} (hU : MeasurableSet U) (hU₀ : (volume : Measure (Torus L)) U ≠ 0)
    (a : Torus L) {R : ℝ} (hs : 0 ≤ clearance) (hSR : clearance ≤ R)
    (hNear : ∀ x ∈ U, torusDistance L a x ≤ 6 * R) {d : ℕ}
    (hCount : ((ids z).filter fun j ↦ torusDistance L a (center z j) ≤ 7 * R).card ≤ d) :
    let G := (allowed z) ∩ U
    MeasurableSet G ∧
      G ⊆ (deletionRetainedFixedAllowed L (Finset.univ.erase t.root) (s.openRootDeletionCenter t z) clearance) ∩ U ∧
      (∀ x ∈ G, ∀ j, x ∈ frozenAllowed z j) ∧
      1 - (d : ℝ) * (4 * Real.pi * clearance ^ 3) / (volume : Measure (Torus L)).real U ≤
        (terminalEndpointMeasure volume U G).toReal := by
  intro G
  let μ := terminalEndpointMeasure (volume : Measure (Torus L)) U
  have hA : MeasurableSet (allowed z) :=
    measurableSet_deletionRetainedFixedAllowed L _ _ _
  have hG : MeasurableSet G := hA.inter hU
  refine ⟨hG, fun x hx ↦ ⟨((s.mem_warmTerminalEndpointAllowed_iff t r reg clearance cap visitors fill z x).mp hx.1).1, hx.2⟩,
    fun x hx j ↦ ?_, ?_⟩
  · have h := ((s.mem_warmTerminalEndpointAllowed_iff t r reg clearance cap visitors fill z x).mp hx.1).2
    fin_cases j
    · exact h.1
    · exact h.2
  · have hMass : μ G = μ (allowed z) := by
      simp only [G, μ, terminalEndpointMeasure, Measure.smul_apply, Measure.restrict_apply hG,
        Measure.restrict_apply hA, inter_assoc, inter_self]
    change _ ≤ (μ G).toReal
    rw [hMass]
    exact deletionTerminalEndpointMeasure_allowed_ge L _ _ a hU₀ hs hSR hNear hCount

end
end BoseEinstein.OpenArmWholePeriodStitch
