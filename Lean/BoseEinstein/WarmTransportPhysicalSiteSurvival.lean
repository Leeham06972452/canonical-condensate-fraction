import BoseEinstein.WarmTransportLiftedTerminalCount
import BoseEinstein.OpenArmWholePeriodPhysicalFreezeReadout
import BoseEinstein.DeletionTransportGoodSiteCoverage

/-! Local certificates for survival through every physical whole-period freezing round. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Fintype s.Exterior]
variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "D" => s.PhysicalFreezeRecords
local notation "Q" => s.PhysicalFreezePiece
local notation "V" => s.PhysicalFreezeVertex
local notation "Y" => s.LiftedFreezeSample
local notation "H" => s.physicalFreezeSampledLayout r reg clearance cap visitors
local notation "data" => fun p ↦ (Prod.fst p, s.physicalFreezeRecord p)
local notation "pos" => fun p ↦ s.physicalFreezeVertex (data p)
local notation "C" => fun p ↦ OpenArmSampledFreezeLayout.context H (data p)

/-- All actual elementary pieces visiting the enlarged site, including
exterior pieces that are already in the bath before the first round. -/
def warmTransportPhysicalSiteVisitors (p : Y) (x : X) : Finset Q :=
  Finset.univ.filter fun j ↦ ∃ q ∈ Icc (0 : ℝ) s.halfTime.val,
    torusDistance b.side x (localTorusPositionProject b.side
        (s.physicalFreezePath (data p) j (openArmElapsedClock s.halfTime.val q))) < 200 * r

/-- The local cap and regularity and separation tests on the complete
physical record. The site inequalities are independent of freezing order. -/
structure WarmTransportPhysicalSitePass (p : Y) (x : X) : Prop where
  anchorCap : (s.physicalFreezeAnchorVertices.filter (fun w ↦ torusDistance b.side x (pos p w) < 200 * r)).card ≤ cap
  visitorCap : (s.warmTransportPhysicalSiteVisitors r p x).card ≤ visitors
  regularVisitor : ∀ j ∈ s.warmTransportPhysicalSiteVisitors r p x, ¬ (C p).pieceIrregular j
  separated : ∀ a c : V, a ≠ c → s.physicalFreezeVertexPhase a = s.physicalFreezeVertexPhase c →
    torusDistance b.side x (pos p a) < 200 * r → torusDistance b.side x (pos p c) < 200 * r →
    clearance < torusDistance b.side (pos p a) (pos p c)

set_option maxHeartbeats 1900000 in
/-- A short and regular mark at a passing site has no initial or later
physical freezing witness, even after every other arm is included in the bath. -/
theorem not_mem_physicalFreezeTerminal_of_warmTransportPhysicalSitePass
    (fill : s.FreezeArm) (p : Y) (x : X) (i : s.Active) (hr : 0 < r) (hClear : clearance ≤ r)
    (hFits : ∀ d : Fin 2, s.PhysicalFreezeArmFits (i, d) (p.1, p.2 (i, d)))
    (hPass : s.WarmTransportPhysicalSitePass r reg clearance cap visitors p x)
    (hLocal : ∀ d : Fin 2, torusDistance b.side x (s.physicalFreezeEnds p.1 i d) ≤ r)
    (hShort : ∀ d : Fin 2, torusDistance b.side (openArmPhysicalAnchor b.side (p.2 (i, d)))
      (s.physicalFreezeEnds p.1 i d) ≤ r)
    (hOwnRegular : ∀ d : Fin 2, ¬ (C p).armIrregular (p.2 (i, d)))
    (hOwnConfined : ∀ d : Fin 2, ¬ (C p).armUnconfined (p.2 (i, d))) :
    i ∉ s.physicalFreezeTerminal r reg clearance cap visitors fill p := by
  let A (d : Fin 2) := s.physicalFreezeAnchor (s.freezeArmIndex (i, d))
  let M (d : Fin 2) := s.physicalFreezeMark i d
  have hA (d : Fin 2) : pos p (A d) = openArmPhysicalAnchor b.side (p.2 (i, d)) :=
    (s.physicalFreezeAnchor_vertex p _).trans (hFits d).2.1.symm
  have hM (j : s.Active) (d : Fin 2) : pos p (s.physicalFreezeMark j d) = s.physicalFreezeEnds p.1 j d :=
    s.physicalFreezeMark_vertex p j d
  have hNearA (d : Fin 2) : torusDistance b.side x (openArmPhysicalAnchor b.side (p.2 (i, d))) ≤ 2 * r := by
    have ht := torusDistance_triangle b.side x (s.physicalFreezeEnds p.1 i d)
      (openArmPhysicalAnchor b.side (p.2 (i, d)))
    rw [torusDistance_comm b.side (s.physicalFreezeEnds p.1 i d)] at ht
    linarith only [ht, hLocal d, hShort d]
  have hNoClose (a w : V) (ha : torusDistance b.side x (pos p a) ≤ 2 * r)
      (hne : a ≠ w) (hphase : s.physicalFreezeVertexPhase a = s.physicalFreezeVertexPhase w)
      (hclose : torusDistance b.side (pos p a) (pos p w) ≤ clearance) : False := by
    have ht := torusDistance_triangle b.side x (pos p a) (pos p w)
    exact (hPass.separated a w hne hphase (by linarith only [ha, hr])
      (by linarith only [ht, ha, hclose, hClear, hr])).not_ge hclose
  have hNoA (d : Fin 2) (w : V) : ¬ (C p).anchorTooClose (p.2 (i, d)) w := by
    rintro ⟨⟨hne, hphase⟩, hclose⟩
    have hId := (hFits d).1
    change s.physicalFreezeAnchor (p.2 (i, d)).1 ≠ w at hne
    change s.physicalFreezeVertexPhase (s.physicalFreezeAnchor (p.2 (i, d)).1) =
      s.physicalFreezeVertexPhase w at hphase
    rw [hId] at hne hphase
    exact hNoClose (A d) w (by rw [hA]; exact hNearA d) hne hphase (by rw [hA]; exact hclose)
  have hNoM (d : Fin 2) (w : V) (hne : M d ≠ w) (hphase : 0 = s.physicalFreezeVertexPhase w)
      (hclose : torusDistance b.side (s.physicalFreezeEnds p.1 i d) (pos p w) ≤ clearance) : False := by
    have hPhase : s.physicalFreezeVertexPhase (M d) = 0 := by
      simp only [M, physicalFreezeVertexPhase, s.physicalFreezeMark_index, ite_true]
    exact hNoClose (M d) w (by rw [hM]; linarith only [hLocal d, hr]) hne (hPhase.trans hphase)
      (by rw [hM]; exact hclose)
  rw [s.physicalFreezeTerminal_eq_context r reg clearance cap visitors fill p]
  apply (C p).not_mem_final_of_armPass Finset.univ (s.physicalFreezeRecord p)
  · intro d
    refine ⟨?_, ?_⟩
    · rintro (hir | hun | hfar | hcap | ⟨w, _, hw⟩)
      · exact hOwnRegular d hir
      · exact hOwnConfined d hun
      · change 6 * r < torusDistance b.side (openArmPhysicalAnchor b.side (p.2 (i, d)))
          (s.physicalFreezeEnds p.1 i d) at hfar
        linarith only [hfar, hShort d, hr]
      · apply hcap.not_ge
        refine (Finset.card_le_card ?_).trans hPass.anchorCap
        intro w hw
        obtain ⟨hw, hDist⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_filter.mpr ⟨hw, ?_⟩
        have hNear : torusDistance b.side (openArmPhysicalAnchor b.side (p.2 (i, d))) (pos p w) ≤ 50 * r :=
          hDist.2
        have ht := torusDistance_triangle b.side x (openArmPhysicalAnchor b.side (p.2 (i, d))) (pos p w)
        linarith only [ht, hNear, hNearA d, hr]
      · exact hNoA d w hw
    · have hVisit (j : Q) (hj : (C p).visits (p.2 (i, d)) j) : j ∈ s.warmTransportPhysicalSiteVisitors r p x := by
        obtain ⟨q, hq, hDist⟩ := hj
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, q, hq, ?_⟩
        let y := localTorusPositionProject b.side (s.physicalFreezePath (data p) j
          (openArmElapsedClock s.halfTime.val q))
        change torusDistance b.side (openArmPhysicalAnchor b.side (p.2 (i, d))) y < 12 * r at hDist
        change torusDistance b.side x y < 200 * r
        linarith only [hDist, hNearA d, torusDistance_triangle b.side x (openArmPhysicalAnchor b.side (p.2 (i, d))) y, hr]
      rintro (hcap | ⟨j, _, hj, hIrreg⟩ | ⟨w, _, hClose | hClose⟩)
      · exact hcap.not_ge ((Finset.card_le_card fun j hj ↦ hVisit j (Finset.mem_filter.mp hj).2).trans hPass.visitorCap)
      · exact hPass.regularVisitor j (hVisit j hj) hIrreg
      · exact hNoA d w hClose
      · exact hNoM d w hClose.1.1 hClose.1.2 hClose.2
  · intro j _ hji d e hClose
    have hNe : M d ≠ s.physicalFreezeMark j e := by
      intro he
      have hh := congrArg (fun a : V ↦ (s.physicalFreezeVertexIndex a).2) he
      simp only [M, s.physicalFreezeMark_index] at hh
      exact hji (Subtype.ext hh.symm)
    have hPhase : 0 = s.physicalFreezeVertexPhase (s.physicalFreezeMark j e) := by
      simp only [physicalFreezeVertexPhase, s.physicalFreezeMark_index, ite_true]
    exact hNoM d _ hNe hPhase (by rw [hM]; exact hClose)

end
end BoseEinstein.OpenArmWholePeriodStitch
