import BoseEinstein.CanonicalSubperiodTerminalCandidateReadout

/-! # The actual joint retained shortage under the native measured law -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OpenArmFreezeContext OpenArmSubperiodFreezeData
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Paths" => CanonicalSubperiodPathSelectionSample b
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "Selected" => (Σ j : CanonicalSubperiodSelectedStratum b, CanonicalSubperiodSelectedFibre b j)
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "lifted" => canonicalSubperiodLiftedMeasure b v T l hr
local notation "selected" => canonicalSubperiodPathSelectionSelected b
local notation "path" => canonicalSubperiodPathSelectionPath b
local notation "before" => canonicalSubperiodSelectedEndpointShortCount b
local notation "after" => canonicalSubperiodSelectedRetainedSiteCount b v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "ν[" q "," hm "]" => canonicalSubperiodTerminalCellEnvironment b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill T q hm

set_option maxHeartbeats 2700000 in
/-- Joint shortages of actual retained compact pairs on the normalized
native law, from the joint physical test tails and the positive expansion.
The selection factor is the actual finite quota cost. -/
theorem measure_canonicalSubperiodTerminalFineBad_le_of_physicalTests
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hRadius₀ : 0 ≤ radius) (hRange : confinementRange v ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    (hSplit : ∀ (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
      (root : Fin b.particles) (hRoot : root ∉ F) (x : Torus b.side),
      SubperiodSplitDeficitBoundAE b root v l hr τ σ F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill ε x x)
    {m n L : ℕ} (hm : 0 < m) {R ζ : ℝ}
    (hRadius : radius = torusMeshWidth b.side m) (hClearance : clearance ≤ radius)
    (a : ℝ) (S : Finset GoodSiteWitness.Position) (hS : BalancedPeriodicSites n L R ζ S)
    {Φ : Type} [Fintype Φ]
    (visitor irregular : Lift → GoodSiteWitness.Position → Prop)
    (close : Φ → Lift → GoodSiteWitness.Position → Prop)
    (shortage : Lift → GoodSiteWitness.Position → Prop)
    (hVisitorMeas : ∀ w, MeasurableSet {x | visitor x w})
    (hIrregularMeas : ∀ w, MeasurableSet {x | irregular x w})
    (hCloseMeas : ∀ phase w, MeasurableSet {x | close phase x w})
    (hShortageMeas : ∀ w, MeasurableSet {x | shortage x w})
    {pTest : ℝ≥0∞} (hTestBase : pTest ≤ 1)
    (hVisitor : ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V →
      lifted {x | ∀ w ∈ V, visitor x w} ≤ pTest ^ V.card)
    (hIrregular : ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V →
      lifted {x | ∀ w ∈ V, irregular x w} ≤ pTest ^ V.card)
    (hClose : ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V → ∀ phase,
      lifted {x | ∀ w ∈ V, close phase x w} ≤ pTest ^ V.card)
    (hShortage : ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L R ζ V →
      lifted {x | ∀ w ∈ V, shortage x w} ≤ pTest ^ V.card)
    (hPass : ∀ᵐ p ∂lifted, ∀ site : Child m,
      goodSiteNeighborhoodPass visitor irregular close shortage p (fun k ↦ (site k).val) →
      (D).SitePass (canonicalSubperiodFreezeSample b p) (torusMeshCenter b.side site) ∧
      a * radius ^ 3 / 2 ≤
        ((canonicalSubperiodShortTerminalMarks b D (torusTrimmedMeshCell b.side site (1 / 4)) p).card : ℝ)) :
    let pSelection := ENNReal.ofReal (3 * (⌈a * radius ^ 3 / 2⌉₊ : ℕ) * 2 * q)
    pSelection ≤ 1 →
    ν[q,hm] {p | ∀ w ∈ S, canonicalSubperiodTerminalFineBad b hm a radius p w} ≤
      goodSiteJointFailureBase (4 + Fintype.card Φ) (max pTest pSelection) ^ S.card := by
  intro pSelection hSelBase
  obtain ⟨P, hProb, hPath, hSelected, _, hBranch⟩ := exists_canonicalSubperiodPathSelectionLaw_supported
    b v T l hr radius regularity clearance anchorCap visitorCap baseline fill hl ht hZ hRadius₀ hRange
      hε hq hq₁ hScale hqSmall hSplit
  let quota := a * radius ^ 3 / 2
  let pass (p : Paths) (w : GoodSiteWitness.Position) :=
    goodSiteNeighborhoodPass visitor irregular close shortage (path p) w
  let bad (p : Paths) (w : GoodSiteWitness.Position) :=
    ∃ hw : ∀ k, w k < m, ((canonicalSubperiodPathHitLabels b hm (fun k ↦ ⟨w k, hw k⟩) univ p).card : ℝ) < quota
  have hPassP := hPath.quasiMeasurePreserving.ae hPass
  apply measure_canonicalSubperiodTerminalFineBad_le_of_pathTests b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl q hm P hPath hSelected a S hS visitor irregular close shortage
    hVisitorMeas hIrregularMeas hCloseMeas hShortageMeas hTestBase hSelBase hVisitor hIrregular hClose hShortage
  intro V _
  change P {p | ∀ w ∈ V, pass p w ∧ bad p w} ≤ pSelection ^ V.card
  by_cases hValid : ∀ w ∈ V, ∀ k, w k < m
  · let emb : V ↪ Child m := ⟨fun w k ↦ ⟨w.val k, hValid w.val w.property k⟩,
      fun w w' h ↦ Subtype.ext (funext (fun k ↦ congrArg (fun x : Child m ↦ (x k).val) h))⟩
    let sites := (Finset.univ : Finset V).map emb
    have hCard : sites.card = V.card := by simp [sites]
    let E : Set Selected := {z | ∀ site ∈ sites, quota ≤ before site z ∧ after site z < quota}
    have hE : MeasurableSet E := by
      simp only [E, Set.ofPred_forall]
      exact MeasurableSet.iInter fun site ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_le measurable_const (measurable_canonicalSubperiodSelectedEndpointShortCount b site)).inter
        (measurableSet_lt (measurable_canonicalSubperiodSelectedRetainedSiteCount b v hr radius regularity
          clearance anchorCap visitorCap baseline fill site) measurable_const)
    have hEnough : ∀ᵐ p ∂P, ∀ w : V,
        (D).SitePass (canonicalSubperiodFreezeSample b p.2.1) (torusMeshCenter b.side (emb w)) →
        ((canonicalSubperiodShortTerminalMarks b D
          (torusTrimmedMeshCell b.side (emb w) (1 / 4)) p.2.1).card : ℝ) ≤ before (emb w) (selected p) :=
      ae_all_iff.2 (fun w ↦ canonicalSubperiodSelectedEndpointShortCount_ge_path_ae b v l hr radius regularity
        clearance anchorCap visitorCap baseline fill hm (emb w) hRadius hClearance P hBranch)
    have hSub : ∀ᵐ p ∂P, p ∈ {p | ∀ w ∈ V, pass p w ∧ bad p w} → selected p ∈ E := by
      filter_upwards [hPassP, hEnough] with p hp hq h pSite hSite
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hSite
      obtain ⟨hPassed, ⟨_, hBad⟩⟩ := h w.val w.property
      obtain ⟨hPhysPass, hQuota⟩ := hp (emb w) hPassed
      exact ⟨hQuota.trans (hq w hPhysPass),
        (canonicalSubperiodSelectedRetainedSiteCount_pathSelection b v hr radius regularity clearance
          anchorCap visitorCap baseline fill hm (emb w) p).trans_lt hBad⟩
    calc
      _ ≤ P (selected ⁻¹' E) := measure_mono_ae hSub
      _ = _ := hSelected.measure_preimage hE.nullMeasurableSet
      _ ≤ ENNReal.ofReal ((3 * (⌈quota⌉₊ : ℕ) * 2 * q) ^ sites.card) :=
        measure_canonicalSubperiodSelectedEndpointShortage_le b v T l hr radius regularity clearance anchorCap
          visitorCap baseline fill hl ht hZ hRadius₀ hRange hε hq hq₁ hScale hqSmall
          (fun τ σ F ↦ canonicalSubperiodClosedDeficitAt_ae_of_split b v l hr τ σ F radius regularity clearance
            anchorCap visitorCap baseline fill hl ε (hSplit τ σ F)) hm sites quota
      _ = _ := by rw [hCard, ENNReal.ofReal_pow (by positivity)]
  · have hEmpty : {p | ∀ w ∈ V, pass p w ∧ bad p w} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ hValid ?_
      exact fun w hw ↦ ((hp w hw).2).choose
    rw [hEmpty, measure_empty]
    exact zero_le

end
end BoseEinstein


