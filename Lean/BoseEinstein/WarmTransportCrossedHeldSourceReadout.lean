import BoseEinstein.WarmTransportCrossedHeldProbability
import BoseEinstein.WarmTransportCrossedOrbitObservedRoute
import BoseEinstein.WarmTransportReservedHeldPhysicalRoute

/-! Preserve observed counts and the original recursive route under the crossed source reindexing. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportCrossedReservedSourceEquiv_raw warmTransportRawSelected warmTransportRawSelected_relink
  from BoseEinstein.WarmTransportCrossedHeldSource
open private warmTransportCrossedOrbit_pairing from BoseEinstein.WarmTransportCrossedOrbitAggregate
open private selectedRecordCongr from BoseEinstein.WarmTransportGlobalNamedDeletion

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k : ℕ} (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "Ω" => WarmTransportClosedEnvironment b T k
local notation "N" => warmTransportReservedNamedRawEquiv (b := b) (T := T) (k := k)
local notation "M" => warmTransportCrossedReservedSourceEquiv (b := b) (T := T) (k := k)
local notation "Crossed" => WarmTransportCrossedReservedSourceIndex b T k
local notation "base[" i "," c "]" => (rep i).warmTransportCrossedOrbitRepresentative c
local notation "orbit[" i "," c "," n "]" => (rep i).warmTransportCrossedOrbitNamed c n
local notation "st[" a "]" => warmTransportClosedStitch b T k a
local notation "t[" a "," i "]" => warmTransportReservedTag b T k a i
local notation "P[" q "," i "," c "]" =>
  wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors (rep i) (base[i,c]).1 (base[i,c]).2 q
local notation "R[" q "," a "," i "]" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors q a i
local notation "embed[" a "," i "]" => warmTransportFreeRootClosedEnvironment b T k a t[a,i]
local notation "C[" p "]" => (WholePeriodCanonicalRawBranch.stitch p).PhysicalFreezeBranchRecord
  (WholePeriodCanonicalRawBranch.tag p).frozen

private def warmTransportRawClosedRead (p : Raw) : C[p] → Ω :=
  warmTransportFreeRootClosedEnvironment b T k (p.1, p.2.1, p.2.2.1) p.tag

private theorem warmTransportObservedTerminalCount_selectedRecordCongr {s s' : OpenArmWholePeriodStitch b k}
    (h : s = s') (t : s.FreeRootTag) (home U : Set X) (z : s.PhysicalFreezeBranchRecord t.frozen) :
    s'.warmTransportObservedTerminalCount (h ▸ t).frozen r (h ▸ t).selection home U (selectedRecordCongr h t z) =
      s.warmTransportObservedTerminalCount t.frozen r t.selection home U z := by
  subst s'
  rfl

variable {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base) (quota : ℕ)

local notation "rawRoute" => warmTransportRetainedPhysicalKernel b T k r quota (depth := depth) hb x y

set_option maxHeartbeats 3700000 in
/-- The corresponding original physical section reads the same observed
terminal counts and draws the same whole recursive route, with rejection. -/
theorem exists_measurePreserving_warmTransportCrossedReservedSource_readout (q : ℝ) (z : Crossed) :
    let p := rep z.1
    let a := (base[z.1,z.2.1]).1
    let c := (base[z.1,z.2.1]).2
    let s := p.crossedStitch a c
    ∃ e : s.PhysicalFreezeBranchRecord p.tag.frozen ≃ᵐ
        (st[(M z).1]).PhysicalFreezeBranchRecord (t[(M z).1,(M z).2]).frozen,
      MeasurePreserving e (P[q,z.1,z.2.1]) (R[q,(M z).1,(M z).2]) ∧
      (∀ home U ξ, warmTransportEnvironmentObservedTerminalCount b T k r home U (embed[(M z).1,(M z).2] (e ξ)) =
        s.warmTransportObservedTerminalCount p.tag.frozen r p.tag.selection home U ξ) ∧
      ∀ ξ, rawRoute (embed[(M z).1,(M z).2] (e ξ)) =
        p.warmTransportCrossedPhysicalRouteKernel (depth := depth) hb x y a c r quota ξ := by
  intro p a c s
  let i := z.1
  let cross := z.2.1
  let n := z.2.2.val
  let a' := (orbit[i,cross,n]).1
  let c' := (orbit[i,cross,n]).2
  let φ := p.warmTransportCrossedOrbitRead cross n
  let h := p.rawFibre_stitch_eq a' c'
  let t' := p.crossedTag a' c'
  let e := selectedRecordCongr h t'
  let raw := p.relink a' c'
  let raw' := N ⟨(M z).1, (M z).2, warmTransportReservedNamedRoot (M z).1 (M z).2⟩
  let ψ : s.PhysicalFreezeBranchRecord p.tag.frozen ≃ᵐ C[raw] := φ.trans e
  have hMap : (P[q,i,cross]).map φ = wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a' c' q :=
    p.map_wholePeriodCanonicalTerminalSelectedRecord_crossedOrbit _ _ _ _
      (warmTransportCrossedOrbit_pairing p cross n) v r reg clearance cap visitors q
  have hMap' : ((P[q,i,cross]).map φ).map e = warmTransportRawSelected v r reg clearance cap visitors q raw := by
    rw [hMap]
    exact warmTransportRawSelected_relink v r reg clearance cap visitors q i a' c'
  have hPres : MeasurePreserving ψ (P[q,i,cross]) (warmTransportRawSelected v r reg clearance cap visitors q raw) :=
    ⟨ψ.measurable, (Measure.map_map e.measurable φ.measurable).symm.trans hMap'⟩
  have hObs (home U : Set X) (ξ : s.PhysicalFreezeBranchRecord p.tag.frozen) :
      warmTransportEnvironmentObservedTerminalCount b T k r home U (warmTransportRawClosedRead raw (ψ ξ)) =
        s.warmTransportObservedTerminalCount p.tag.frozen r p.tag.selection home U ξ := by
    have h₀ : warmTransportEnvironmentObservedTerminalCount b T k r home U (warmTransportRawClosedRead raw (ψ ξ)) =
        (p.crossedStitch a' c').warmTransportObservedTerminalCount t'.frozen r t'.selection home U (φ ξ) :=
      warmTransportObservedTerminalCount_selectedRecordCongr r h t' home U (φ ξ)
    exact h₀.trans (p.warmTransportCrossedOrbitRead_observedTerminalCount cross n r home U ξ)
  have hRoute (ξ : s.PhysicalFreezeBranchRecord p.tag.frozen) :
      rawRoute (warmTransportRawClosedRead raw (ψ ξ)) =
        p.warmTransportCrossedPhysicalRouteKernel (depth := depth) hb x y a c r quota ξ := by
    let leaf (l : ℕ) (site : Child (base ^ l)) := ∃ hw : ∀ i, (site i).val < base ^ depth,
      s.warmTransportObservedTerminalCount p.tag.frozen r p.tag.selection
        (torusMeshCell b.side (fun i ↦ ⟨(site i).val, hw i⟩)) univ ξ < (quota : ℝ≥0∞)
    have hLeaf : warmTransportRetainedPhysicalLeaf b T k r quota (base := base) (depth := depth)
        (warmTransportRawClosedRead raw (ψ ξ)) = leaf := by
      funext l site
      unfold leaf warmTransportRetainedPhysicalLeaf warmTransportFineHomeShortage
      simp only [hObs]
    change warmPhysicalRoutePatternLaw hb x y (routeLeafPattern _ depth) =
      warmPhysicalRoutePatternLaw hb x y (routeLeafPattern leaf depth)
    rw [hLeaf]
  have hRead : ∃ ψ : s.PhysicalFreezeBranchRecord p.tag.frozen ≃ᵐ C[raw],
      MeasurePreserving ψ (P[q,i,cross]) (warmTransportRawSelected v r reg clearance cap visitors q raw) ∧
      (∀ home U ξ, warmTransportEnvironmentObservedTerminalCount b T k r home U (warmTransportRawClosedRead raw (ψ ξ)) =
        s.warmTransportObservedTerminalCount p.tag.frozen r p.tag.selection home U ξ) ∧
      ∀ ξ, rawRoute (warmTransportRawClosedRead raw (ψ ξ)) =
        p.warmTransportCrossedPhysicalRouteKernel (depth := depth) hb x y a c r quota ξ := ⟨ψ, hPres, hObs, hRoute⟩
  have hEq : raw = raw' := (warmTransportCrossedReservedSourceEquiv_raw z).symm
  change ∃ ψ : s.PhysicalFreezeBranchRecord p.tag.frozen ≃ᵐ C[raw'],
    MeasurePreserving ψ (P[q,i,cross]) (warmTransportRawSelected v r reg clearance cap visitors q raw') ∧
    (∀ home U ξ, warmTransportEnvironmentObservedTerminalCount b T k r home U (warmTransportRawClosedRead raw' (ψ ξ)) =
      s.warmTransportObservedTerminalCount p.tag.frozen r p.tag.selection home U ξ) ∧
    ∀ ξ, rawRoute (warmTransportRawClosedRead raw' (ψ ξ)) =
      p.warmTransportCrossedPhysicalRouteKernel (depth := depth) hb x y a c r quota ξ
  exact hEq ▸ hRead

end
end BoseEinstein
