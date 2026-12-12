import BoseEinstein.WarmTransportCrossedOrbitPieces

/-! The observed endpoint geometry of the same physical warm crossing. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory OAI.HardSphere OpenArmFreezeContext
open scoped Classical ENNReal

open private warmTransportCrossedOrbitFreezePins from BoseEinstein.WarmTransportCrossedOrbitPrior

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}
  (p : WholePeriodCanonicalRawBranch b T k) (a a' : p.Left) (c c' : p.Right)

local notation "s" => p.crossedStitch a c
local notation "s'" => p.crossedStitch a' c'
local notation "E[" h "]" => p.warmTransportCrossedOrbitLiftedEquiv a a' c c' h

/-- All physical anchor and terminal positions remain the original pins. -/
theorem warmTransportCrossedOrbit_physicalFreezeEnds (h : (s).closure = (s').closure)
    (z : (s).LiftedExterior) (i : (p.stitch).Active) (j : Fin 2) :
    (s').physicalFreezeEnds (E[h] z) i j = (s).physicalFreezeEnds z i j :=
  congrArg (fun e : LabelledEndpoints ⟨1, b.side⟩ ↦ e.2 0)
    (warmTransportCrossedOrbitFreezePins p a a' c c' h z.1 ((s).freezeArmIndex (i, j)))

theorem warmTransportCrossedOrbit_observedFreezeAnchor (h : (s).closure = (s').closure)
    (F : Finset (p.stitch).Active) (z : (s).LiftedExterior) (j : RemainingArm F) :
    (s').observedFreezeAnchor F (E[h] z).1 j = (s).observedFreezeAnchor F z.1 j :=
  congrArg (fun e : LabelledEndpoints ⟨1, b.side⟩ ↦ e.1 0)
    (warmTransportCrossedOrbitFreezePins p a a' c c' h z.1 ((s).freezeArmIndex j.val))

set_option maxHeartbeats 1100000 in
/-- The physical cutoff graph is independent of the names counted over
the same crossing. -/
theorem warmTransportCrossedOrbit_freezeCutoffEdges (h : (s).closure = (s').closure)
    (F : Finset (p.stitch).Active) (r : ℝ) (cap : ℕ) (z : (s).LiftedExterior) :
    (s').freezeCutoffEdges F r cap (E[h] z).1 = (s).freezeCutoffEdges F r cap z.1 := by
  have hPin (j : (s).Arm) : (s').freezePins j (E[h] z).1 = (s).freezePins j z.1 :=
    warmTransportCrossedOrbitFreezePins p a a' c c' h z.1 j
  have hNeighbors (j : RemainingArm F) :
      (s').freezeAnchorNeighbors F r (E[h] z).1 j = (s).freezeAnchorNeighbors F r z.1 j := by
    ext i
    unfold OpenArmWholePeriodStitch.freezeAnchorNeighbors
    erw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have he := Iff.of_eq (congrArg₂ (fun (x y : Torus b.side) ↦ torusDistance b.side x y ≤ 50 * r)
      (p.warmTransportCrossedOrbit_observedFreezeAnchor a a' c c' h F z j)
      (congrArg (fun e : LabelledEndpoints ⟨1, b.side⟩ ↦ e.1 0) (hPin i)))
    exact ⟨fun h' ↦ ⟨Finset.mem_univ _, he.mp h'⟩, fun h' ↦ he.mpr h'.2⟩
  ext e
  erw [(s').mem_freezeCutoffEdges, (s).mem_freezeCutoffEdges]
  have hDist := congrArg₂ (fun (x y : Torus b.side) ↦ torusDistance b.side x y ≤ 21 * r)
    (p.warmTransportCrossedOrbit_observedFreezeAnchor a a' c c' h F z e.out.1)
    (p.warmTransportCrossedOrbit_observedFreezeAnchor a a' c c' h F z e.out.2)
  have hCap (j : RemainingArm F) := congrArg (fun S : Finset (p.stitch).Arm ↦ S.card ≤ cap) (hNeighbors j)
  exact and_congr Iff.rfl (and_congr (Iff.of_eq hDist)
    (and_congr (Iff.of_eq (hCap e.out.1)) (Iff.of_eq (hCap e.out.2))))

end
end BoseEinstein.WholePeriodCanonicalRawBranch
