import BoseEinstein.WarmTransportCommonEdgeVolume
import BoseEinstein.WarmTransportPhysicalSubrouteFitted

/-! The two fitted physical root records supply a common permitted
edge region inside the fine held clearance mask. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

open private warmTransportReroot_anchor_eq from BoseEinstein.WarmTransportHeldUnaryFittedReroot

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1350000
attribute [local irreducible] torusDistance warmTransportOrderedNormalizedUnary

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → j.val.1 ∉ deletionOrderedRouteSupport all)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport all
local notation "R" => ordered.trans all
local notation "H" => deletionOrderedRouteSupport R
local notation "Held" => s.WarmTransportOrderedHeld t R hRoute
local notation "EA" => s.warmTransportOrderedClosedRoute t all hAll
local notation "ER" => s.warmTransportOrderedClosedRoute t R hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll R hRoute
local notation "label" => fun (e : Fin m) (d : Fin 2) ↦ ordered (if d = 0 then e.castSucc else e.succ)
local notation "tag" => fun (e : Fin m) (d : Fin 2) ↦ s.warmTransportHeldFreeRoot t all hFrozen hSelected (label e d)

theorem warmTransportCommonEdgeAllowed_fitted_volume
    (a : Held) (u : Fin (m + 1) → X) (q low : ℝ) (site : Child N) (e : Fin m) (hN : 0 < N)
    (hWidth : r = torusMeshWidth b.side N) (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r)
    (hSmall : ((2 * (4 * visitors + cap) : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3) < (r / 2) ^ 3)
    (hNear : ∀ d x, x ∈ torusMeshCell b.side site →
      torusDistance b.side (s.warmTransportOrderedIncomingAnchor t all hAll hFrozen (outer a) (label e d)) x ≤ 6 * r) :
    let p := (ER).symm (a, u)
    let obs := fun d ↦ s.splitRootFreezeRecord F (all (label e d)) p
    let ids := fun d ↦ s.warmTerminalEndpointExclusionIds (tag e d) r reg clearance cap visitors fill (obs d).1
    let cen := fun d ↦ s.warmTerminalEndpointExclusionCenter (tag e d) r reg clearance cap visitors fill (obs d).1
    let A := fun d ↦ deletionRetainedFixedAllowed b.side (ids d) (cen d) clearance
    let U := torusMeshCell b.side site
    let allowed := s.warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill
      site (ordered e.castSucc) (ordered e.succ) low (outer a)
    (s.warmTransportClosedSelectionWeight F v r reg clearance cap visitors fill q t.selection p).toReal ≠ 0 →
    (∀ d, s.OpenRootFrozenPiecePinsFit (tag e d) 0 0 r reg clearance cap visitors fill (obs d).1) →
    (∀ d x, x ∈ U → x ∈ A d →
      low ≤ deletionNormalizedDensity volume
        (s.warmRootFixedUnaryWeight (tag e d) v r reg clearance cap visitors fill (Finset.univ \ G) (obs d).1) x) →
    r ^ 3 / 2 ≤ (volume : Measure X).real allowed ∧
      0 < (volume : Measure X) (torusTrimmedMeshCell b.side site (1 / 4) ∩
        s.warmTransportHeldFixedAllowed t R hRoute clearance a ∩ allowed) := by
  intro p obs ids cen A U allowed hClosed hFit hLow
  let B := s.warmTransportHeldFixedAllowed t R hRoute clearance a
  let T := torusTrimmedMeshCell b.side site (1 / 4)
  let D := U \ (A 0 ∩ A 1)
  let anchors := fun d ↦ s.warmTransportOrderedIncomingAnchor t all hAll hFrozen (outer a) (label e d)
  have hr : 0 < r := hWidth.symm ▸ div_pos b.side.property (Nat.cast_pos.mpr hN)
  have hSub : H ⊆ G := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨ordered i, Finset.mem_univ _, rfl⟩
  have hOut := s.warmTransportHeldOfSubroute_eq t all hAll R hRoute hSub a u
  have hPos (d : Fin 2) : (s.openRootPositiveBranchWeight (tag e d) v (obs d).2 (obs d).2
      r reg clearance cap visitors fill q (tag e d).selection (obs d).1).toReal ≠ 0 := by
    rw [s.openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance cap visitors fill (tag e d) p q]
    exact hClosed
  have hAnchor (d : Fin 2) : s.rootRecordAnchor (tag e d) 0 (obs d).1 = anchors d := by
    have hh := warmTransportReroot_anchor_eq s t all hFrozen hSelected p (label e d) 0
    have he := s.warmTransportOrderedIncomingAnchor_eq_physical t all hAll hFrozen (EA p).1 (EA p).2 (label e d)
    rw [(EA).symm_apply_apply] at he
    exact hh.trans (he.symm.trans (congrArg (fun a ↦ s.warmTransportOrderedIncomingAnchor t all hAll hFrozen
      a (label e d)) hOut))
  have hCount (d : Fin 2) : ((ids d).filter fun j ↦
      torusDistance b.side (anchors d) (cen d j) ≤ 7 * r).card ≤ 4 * visitors + cap := by
    rw [← hAnchor d]
    exact s.card_warmTerminalNearbyEndpointExclusions_le (tag e d) r reg clearance cap visitors fill v
      (obs d).1 (obs d).2 0 q (hPos d) (hFit d) hr (le_refl r)
  have hMassD : (volume : Measure X).real D ≤ ((2 * (4 * visitors + cap) : ℕ) : ℝ) *
      (4 * Real.pi * clearance ^ 3) := by
    have h := volume_deletionEdgeTargetExcluded_le_of_local_caps b.side site anchors ids cen hClear
      (hWidth ▸ hClearR) (hWidth ▸ hNear) (hWidth ▸ hCount)
    simpa only [two_mul] using h
  have hBoth (x : X) (hx : x ∈ U) (hA : x ∈ A 0 ∩ A 1) : x ∈ allowed := by
    have he (d : Fin 2) := s.warmTransportOrderedUnary_eq_rerooted_fixed t all hAll hFrozen v r reg clearance cap visitors fill
      hSelected (EA p).1 (EA p).2 (label e d)
    have hEq (d : Fin 2) :
        s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen (outer a) (label e d) =
          s.warmRootFixedUnaryWeight (tag e d) v r reg clearance cap visitors fill (Finset.univ \ G) (obs d).1 := by
      have hh := he d
      rw [(EA).symm_apply_apply, hOut] at hh
      exact hh
    have hPoint (d : Fin 2) (hd : x ∈ A d) :
        low ≤ s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
          (label e d) (outer a, x) := by
      unfold warmTransportOrderedNormalizedUnary
      rw [hEq d]
      exact hLow d x hx hd
    have hn : (1 : Fin 2) ≠ 0 := by decide
    exact ⟨⟨hx, by simpa only [ite_eq_left, mem_ofPred_eq] using hPoint 0 hA.1⟩,
      by simpa only [hn, ite_false, mem_ofPred_eq] using hPoint 1 hA.2⟩
  have hFine (x : X) (hx : x ∈ A 0) : x ∈ B := by
    have hRootClear :=
      ((s.mem_warmTerminalEndpointAllowed_iff (tag e 0) r reg clearance cap visitors fill (obs 0).1 x).mp hx).1
    intro j hj
    have hj' : j ≠ (tag e 0).root := by
      intro he
      exact hj (Finset.mem_map.mpr ⟨e.castSucc, Finset.mem_univ _, he.symm⟩)
    simp only [deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion, not_exists,
      deletionTorusExclusionBall, mem_ofPred_eq] at hRootClear
    have h : clearance < torusDistance b.side (s.openRootDeletionCenter (tag e 0) (obs 0).1 j) x :=
      lt_of_not_ge (hRootClear j (Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩))
    have hCenter : s.openRootDeletionCenter (tag e 0) (obs 0).1 j =
        s.warmTransportHeldPosition t R hRoute a j := by
      unfold openRootDeletionCenter
      rw [s.openRootPhysicalFreezeEnds_congr_nonroot (tag e 0) 0 0 (obs 0).2 (obs 0).2 (obs 0).1 j hj' 0]
      have hh := congrArg (fun x ↦ x j 0)
        (s.openRootPhysicalFreezeEnds_diag (tag e 0) (obs 0).2 (obs 0).1.1)
      have hAttach : (s.splitRootFreezeRecord F (tag e 0).root).symm (obs 0) = p :=
        (s.splitRootFreezeRecord F (all (label e 0))).symm_apply_apply p
      change _ = s.physicalFreezeEnds ((s.splitRootFreezeRecord F (tag e 0).root).symm (obs 0)).1 j 0 at hh
      rw [hAttach] at hh
      refine hh.trans ?_
      rw [s.warmTransportHeldPosition_eq t R hRoute a u j hj]
      simp only [physicalFreezeEnds, freezeMarkPosition, projectLiftedExterior, s.freezePins_eq_exposed]
      rfl
    rw [torusDistance_comm b.side x, ← hCenter]
    exact h
  have hMain : U ⊆ allowed ∪ D := by
    intro x hx
    by_cases h : x ∈ A 0 ∩ A 1
    · exact Or.inl (hBoth x hx h)
    · exact Or.inr ⟨hx, h⟩
  have hTrim : T ⊆ (T ∩ B ∩ allowed) ∪ D := by
    intro x hx
    have hx' := torusTrimmedMeshCell_subset b.side hN site (show 0 ≤ (1 / 4 : ℝ) by norm_num) hx
    by_cases h : x ∈ A 0 ∩ A 1
    · exact Or.inl ⟨⟨hx, hFine x h.1⟩, hBoth x hx' h⟩
    · exact Or.inr ⟨hx', h⟩
  have hU : (volume : Measure X).real U = r ^ 3 := by
    rw [measureReal_def, volume_torusMeshCell b.side hN, ← hWidth, ENNReal.toReal_ofReal (by positivity)]
  have hT : (volume : Measure X).real T = (r / 2) ^ 3 := by
    rw [measureReal_def, volume_torusTrimmedMeshCell b.side hN site (by norm_num) (by norm_num), ← hWidth,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hOne := (measureReal_mono (μ := (volume : Measure X)) hMain).trans (measureReal_union_le allowed D)
  have hTwo := (measureReal_mono (μ := (volume : Measure X)) hTrim).trans (measureReal_union_le (T ∩ B ∩ allowed) D)
  have hSmall' : (r / 2) ^ 3 ≤ r ^ 3 / 2 := by nlinarith only [pow_nonneg hr.le 3]
  refine ⟨by linarith only [hOne, hU, hMassD, hSmall, hSmall'], ?_⟩
  exact ENNReal.toReal_pos_iff.mp (show 0 < (volume : Measure X).real (T ∩ B ∩ allowed) from
    by linarith only [hTwo, hT, hMassD, hSmall]) |>.1

end
end BoseEinstein.OpenArmWholePeriodStitch
