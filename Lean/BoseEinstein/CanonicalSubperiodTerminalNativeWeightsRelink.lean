import BoseEinstein.CanonicalSubperiodTerminalNativeSupport

/-! # The native one-body weight in the representative Gibbs coordinates -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open OAI.HardSphere
open scoped ENNReal Classical

open private recordedOutside freeOutside out_recorded out_free pairNameOutside
  from BoseEinstein.CanonicalSubperiodTerminalPairExteriorEquiv

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)
  (v : Interaction) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Anchor" => CanonicalSubperiodPairAnchor b j
local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Fixed" => CanonicalSubperiodRecordedLiveMark b F s
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "Assignments" => canonicalFreeAssignmentPairNames D τ σ
local notation "ac" => Equiv.symm Assignments (π, initial)
local notation "R[" c "]" => canonicalSubperiodPairCellNamedRetained b j initial c
local notation "E[" c "]" => canonicalSubperiodPairCellExteriorEquiv b j initial c
local notation "cells[" c "]" => canonicalSubperiodPairCellNamedCells b j initial c
local notation "lift[" c "]" => canonicalSubperiodPairCellRetainedEquiv b j initial c

set_option maxHeartbeats 1600000 in
private theorem nativeCellAllowed_eq_representativeMask {m : ℕ}
    (c : CanonicalSubperiodPairCellCode b j m) (p : CanonicalSubperiodPairCellFibre b j c) :
    let e := E[c].symm p
    canonicalSubperiodPairCellAllowed b j clearance c p =
      deletionRetainedPositionMask R[c] (fun x y ↦ torusDistance b.side x y ≤ clearance) e.2 ∩
        canonicalSubperiodFixedAllowed b F clearance e.1 := by
  intro e
  let R := R[c]
  let E := E[c]
  have hObs : p.1 = e.1 := rfl
  have hOutside (i : {i : Live // i ∉ R}) :
      e.2 i = if hi : i.val.val ∈ D then p.2.1 ⟨i.val, hi⟩ else
        p.2.2 ⟨initial ⟨i.val.val, hi⟩, pairNameOutside b j initial c i hi⟩ := rfl
  have hRec (k : Fixed) : p.2.1 k = e.2 (recordedOutside b j initial c k) := by
    exact (congrArg (fun z : CanonicalSubperiodPairCellFibre b j c ↦ z.2.1 k)
      (E.apply_symm_apply p)).symm.trans (out_recorded b j initial c e k)
  have hFree (a : {a : Anchor // a ∉ c.1}) : p.2.2 a = e.2 (freeOutside b j initial c a) := by
    exact (congrArg (fun z : CanonicalSubperiodPairCellFibre b j c ↦ z.2.2 a)
      (E.apply_symm_apply p)).symm.trans (out_free b j initial c e a)
  ext x
  have hMask : x ∈ deletionRetainedPositionMask R (fun x y ↦ torusDistance b.side x y ≤ clearance) e.2 ↔
      ∀ i : {i // i ∉ R}, clearance < torusDistance b.side (e.2 i) x := by
    simp [deletionRetainedPositionMask, torusDistance_comm b.side x]
  rw [mem_inter_iff, hMask]
  change ((∀ k : ↥F, clearance < torusDistance b.side (p.1.1.2 k) x) ∧
    (∀ k : Fixed, clearance < torusDistance b.side (p.2.1 k) x) ∧
    ∀ k : {a : Anchor // a ∉ c.1}, clearance < torusDistance b.side (p.2.2 k) x) ↔
    (∀ i : {i // i ∉ R}, clearance < torusDistance b.side (e.2 i) x) ∧
    ∀ k : ↥F, clearance < torusDistance b.side x (e.1.1.2 k)
  constructor
  · rintro ⟨hF, hR, hO⟩
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · by_cases hi : i.val.val ∈ D
      · rw [hOutside, dite_eq_left hi]
        exact hR ⟨i.val, hi⟩
      · rw [hOutside, dite_eq_right hi]
        exact hO ⟨_, pairNameOutside b j initial c i hi⟩
    · rw [torusDistance_comm, ← hObs]
      exact hF k
  · rintro ⟨hO, hF⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [torusDistance_comm, hObs]
      exact hF k
    · rw [hRec]
      exact hO _
    · rw [hFree]
      exact hO _

set_option maxHeartbeats 1300000 in
/-- In representative coordinates, the native one-body factor is the
same physically masked paired Gibbs unary. -/
theorem canonicalSubperiodPairCellEndpointUnary_eq_representative
    {m : ℕ} (c : CanonicalSubperiodPairCellCode b j m) (a : c.1)
    (p : CanonicalSubperiodPairCellFibre b j c) :
    canonicalSubperiodPairCellEndpointUnary b j v hr radius regularity clearance anchorCap visitorCap
      baseline fill c p a =
    canonicalSubperiodCommonUnary b v hr ac.1.val ac.2.val F radius regularity clearance anchorCap
      visitorCap baseline fill cells[c] R[c] (lift[c] a) (E[c].symm p) := by
  have hCell := canonicalSubperiodPairCellNamedCells_retained_univ b j c (lift[c] a)
  unfold canonicalSubperiodCommonUnary deletionRetainedPositionUnary canonicalSubperiodCellUnary
    canonicalSubperiodRetainedUnary canonicalSubperiodPairCellEndpointUnary
  dsimp only
  rw [hCell, indicator_univ, indicator_indicator, ← nativeCellAllowed_eq_representativeMask b j clearance c p]
  rfl


local notation "I[" c "]" => (Obs × ({i : Live // i ∉ R[c]} → Pos))

/-- The home predicate in the representative Gibbs coordinates. -/
def canonicalSubperiodPairCellRepresentativeHome {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (site : Child m) (i : R[c]) : Set I[c] :=
  {e | canonicalSubperiodRouteHome b ac.1.val ac.2.val F hm e.1 i.val = site}

theorem canonicalSubperiodPairCellRepresentativeHome_iff {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (site : Child m) (a : c.1)
    (p : CanonicalSubperiodPairCellFibre b j c) :
    E[c].symm p ∈ canonicalSubperiodPairCellRepresentativeHome b j hm c site (lift[c] a) ↔
      torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j p.1 a.val 0) = site := by
  let q := (initial).symm a.val
  have hπ : (Assignments) ac = (π, initial) := (Assignments).apply_symm_apply _
  have hIn : ac.1.val.symm q.val = a.val := by
    exact (canonicalFreeAssignmentPairNames_incoming D τ σ ac.1 ac.2 q).symm.trans
      ((congrArg (fun x : (_ ≃ _) × (_ ≃ Anchor) ↦ (x.2 q).val) hπ).trans
        (congrArg Subtype.val ((initial).apply_symm_apply a.val)))
  change torusRouteHome b.side hm ((subperiodHalfAt p.1.1.1.2 0).1 (ac.1.val.symm q.val)) = site ↔
    torusRouteHome b.side hm ((subperiodHalfAt p.1.1.1.2 0).1
      (if (0 : Fin 2) = 0 then a.val.val else (π a.val).val)) = site
  rw [ite_eq_left rfl, hIn]

set_option maxHeartbeats 1500000 in
/-- The native endpoint weight and the representative route weight are
exactly the same unary integral on the same physical home event. -/
theorem canonicalSubperiodPairCellEndpointWeight_eq_representative
    {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m) (a : c.1)
    (site : Child m) (denom : ℝ) (Q : Set Pos) (p : CanonicalSubperiodPairCellFibre b j c) :
    canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm c a site denom Q p =
    canonicalSubperiodCommonLabelWeight b v hr ac.1.val ac.2.val F radius regularity clearance anchorCap
      visitorCap baseline fill cells[c] R[c] (canonicalSubperiodPairCellRepresentativeHome b j hm c site)
      denom Q (lift[c] a) (E[c].symm p) := by
  let e := E[c].symm p
  let B := canonicalSubperiodPairCellRepresentativeHome b j hm c site (lift[c] a)
  have hHome := canonicalSubperiodPairCellRepresentativeHome_iff b j hm c site a p
  unfold canonicalSubperiodPairCellEndpointWeight canonicalSubperiodCommonLabelWeight
  by_cases h : e ∈ B
  · rw [ite_eq_left (hHome.mp h), indicator_of_mem h]
    exact congrArg (fun f : Pos → ℝ ↦ (∫ x in Q, deletionNormalizedDensity volume f x) / denom)
      (canonicalSubperiodPairCellEndpointUnary_eq_representative b j v hr radius regularity clearance
        anchorCap visitorCap baseline fill c a p)
  · rw [ite_eq_right (fun hh ↦ h (hHome.mpr hh)), indicator_of_notMem h]


/-- The whole intensity is preserved by the finite equivalence between
native and representative retained labels. -/
theorem canonicalSubperiodTerminalCellIntensity_eq_representative
    {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m)
    (site : Child m) (denom : ℝ) (Q : Set Pos) (p : CanonicalSubperiodPairCellFibre b j c) :
    canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance anchorCap visitorCap
      baseline fill hm ⟨j, c⟩ site denom Q p =
    deletionLabelWeight (canonicalSubperiodCommonLabelWeight b v hr ac.1.val ac.2.val F radius regularity clearance
      anchorCap visitorCap baseline fill cells[c] R[c] (canonicalSubperiodPairCellRepresentativeHome b j hm c site)
      denom Q) (E[c].symm p) := by
  let f (i : R[c]) := canonicalSubperiodCommonLabelWeight b v hr ac.1.val ac.2.val F radius regularity clearance
    anchorCap visitorCap baseline fill cells[c] R[c] (canonicalSubperiodPairCellRepresentativeHome b j hm c site)
    denom Q i (E[c].symm p)
  calc
    _ = ∑ a : c.1, f (lift[c] a) :=
      Finset.sum_congr rfl fun a _ ↦ canonicalSubperiodPairCellEndpointWeight_eq_representative b j v hr
        radius regularity clearance anchorCap visitorCap baseline fill hm c a site denom Q p
    _ = _ := (lift[c]).sum_comp f


set_option maxHeartbeats 1200000 in
/-- The actual normalized native sampler gives precisely the endpoint
label probability computed by the fixed-tag representative route law. -/
theorem canonicalSubperiodPairCellEndpointProbability_eq_routeProbability
    {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m) (a : c.1)
    (site : Child m) {denom : ℝ} (hD : denom ≠ 0) (Q : Set Pos) (p : CanonicalSubperiodPairCellFibre b j c)
    (hMass : ∀ i : R[c], (∫ x,
      (canonicalSubperiodPairedArmFactor b v hr ac.1.val ac.2.val F radius regularity clearance anchorCap
        visitorCap baseline fill (E[c].symm p).1 i.val x).toReal) ≠ 0) :
    let e := E[c].symm p
    let fixed := (Finset.univ : Finset ((↥F) ⊕ {i : Live // i ∉ R[c]}))
    let center := Sum.elim (fun k : ↥F ↦ e.1.1.2 k) e.2
    let mask := deletionRetainedFixedAllowed b.side fixed center clearance
    let f (i : R[c]) := deletionNormalizedDensity volume (mask.indicator
      (canonicalSubperiodRouteUnary b v hr ac.1.val ac.2.val F radius regularity clearance
        anchorCap visitorCap baseline fill e.1 i.val))
    let labels := Finset.univ.filter (fun i : R[c] ↦
      e ∈ canonicalSubperiodPairCellRepresentativeHome b j hm c site i)
    canonicalSubperiodPairCellEndpointWeight b j v hr radius regularity clearance anchorCap visitorCap
        baseline fill hm c a site denom Q p /
      canonicalSubperiodTerminalCellIntensity v hr radius regularity clearance anchorCap visitorCap
        baseline fill hm ⟨j, c⟩ site denom Q p =
    deletionEndpointLabelProbability (μ := volume) labels Q f (lift[c] a) := by
  intro e fixed center mask f labels
  rw [canonicalSubperiodPairCellEndpointWeight_eq_representative b j v hr radius regularity clearance anchorCap
    visitorCap baseline fill hm c a site denom Q p,
    canonicalSubperiodTerminalCellIntensity_eq_representative b j v hr radius regularity clearance
      anchorCap visitorCap baseline fill hm c site denom Q p]
  exact canonicalSubperiodCommonLabelWeight_eq_routeProbability b v hr ac.1.val ac.2.val F radius regularity
    clearance anchorCap visitorCap baseline fill cells[c] R[c]
    (canonicalSubperiodPairCellNamedCells_retained_univ b j c)
    (canonicalSubperiodPairCellRepresentativeHome b j hm c site) e hD Q hMass (lift[c] a)

end
end BoseEinstein
