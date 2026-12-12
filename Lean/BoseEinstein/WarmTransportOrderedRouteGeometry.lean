import BoseEinstein.WarmTransportOrderedRouteAnchorComparison
import BoseEinstein.DeletionTransportRouteComparisonCaps

/-! The local terminal geometry supplies the two warm route anchor clips. -/

namespace BoseEinstein.DeletionTransportSurvivorGeometry

open Filter MeasureTheory Set OpenArmFreezeContext
open scoped Classical

noncomputable section

variable {I A X P V : Type*} [DecidableEq I] [DecidableEq P] [DecidableEq V]
  {C : OpenArmFreezeContext I A X P V} {S : Finset I} {d : I → OpenArmFreezeRecord A X}
  {L : SideLength} {r : ℝ} (geom : DeletionTransportSurvivorGeometry C S d L r)

open private nonzero_of_deletionCompleteGibbsWeight from BoseEinstein.DeletionTransportRouteComparison

/-- Under the terminal survivor cap, the two missing anchor factors have
the same lower bound at every surviving Gibbs configuration. -/
theorem warmTransportOrderedRouteAnchorClips {K : Type*} [Fintype K] {m : ℕ}
    (outside : K ↪ I) (route : Fin (m + 1) ↪ I)
    (hDisjoint : Disjoint (Set.range outside) (Set.range route))
    (hOut : ∀ j, outside j ∈ C.terminalSurvivors S d)
    (hRoute : ∀ i, route i ∈ C.terminalSurvivors S d)
    (ext : K → Torus L) {clearance M : ℝ} (hs : 0 ≤ clearance) (hsr : clearance ≤ r)
    (hExt : ∀ j, torusDistance L (geom.anchor (outside j)) (ext j) ≤ 6 * r)
    (f : I → Torus L → ℝ) (g : Fin m → Torus L → ℝ)
    (hf : ∀ i : Fin (m + 1), Integrable (f (route i)) volume ∧ (∫ z, f (route i) z) = 1 ∧
      ∀ z, 0 ≤ f (route i) z ∧ f (route i) z ≤ M ∧
        (f (route i) z ≠ 0 → torusDistance L (geom.anchor (route i)) z ≤ 6 * r))
    (hg : ∀ i z, g i z ≠ 0 →
      torusDistance L (geom.anchor (route i.succ)) z ≤ 6 * r ∧
      torusDistance L (geom.anchor (route i.castSucc)) z ≤ 6 * r) :
    let ε := M * (C.anchorCap : ℝ) * (4 * Real.pi * clearance ^ 3)
    let fixed := deletionRetainedFixedAllowed L Finset.univ ext clearance
    let bad := fun z w ↦ torusDistance L z w ≤ clearance
    let W := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i))
    ∀ y, W y ≠ 0 →
      deletionRouteAnchorFactor volume bad fixed (f (route 0)) y ∈ Icc (1 - ε) 1 ∧
      deletionRouteAnchorFactor volume bad fixed (f (route (Fin.last m))) y ∈ Icc (1 - ε) 1 := by
  intro ε fixed bad W y hy
  have hY (i : Fin m) : g i (y i) ≠ 0 := fun h ↦
    nonzero_of_deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i)) y hy i
      (by simp [h])
  obtain ⟨hFirst, hLast⟩ := geom.card_routeComparisonAnchors_le outside route hDisjoint hOut hRoute (hs.trans hsr)
  exact ⟨deletionRouteAnchorFactor_torus_bounds L ext y (geom.anchor (route 0))
    (Sum.elim (geom.anchor ∘ outside) (fun i ↦ geom.anchor (route i.succ))) hs hsr
    (hf 0).1 (hf 0).2.1 (fun z ↦ ((hf 0).2.2 z).1) (fun z ↦ ((hf 0).2.2 z).2.1)
    (fun z ↦ ((hf 0).2.2 z).2.2) (Sum.rec hExt (fun i ↦ (hg i _ (hY i)).1)) hFirst,
    deletionRouteAnchorFactor_torus_bounds L ext y (geom.anchor (route (Fin.last m)))
      (Sum.elim (geom.anchor ∘ outside) (fun i ↦ geom.anchor (route i.castSucc))) hs hsr
      (hf (Fin.last m)).1 (hf (Fin.last m)).2.1 (fun z ↦ ((hf (Fin.last m)).2.2 z).1)
      (fun z ↦ ((hf (Fin.last m)).2.2 z).2.1) (fun z ↦ ((hf (Fin.last m)).2.2 z).2.2)
      (Sum.rec hExt (fun i ↦ (hg i _ (hY i)).2)) hLast⟩

end
end BoseEinstein.DeletionTransportSurvivorGeometry
