import BoseEinstein.WarmTransportCanonicalCandidateReadout

/-! The actual warm site tests on canonical half paths. -/

namespace BoseEinstein

open MeasureTheory Filter Set MarkedSegment
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped Classical ENNReal

open private canonicalLoopHalfPath_eq_occupationBranch from BoseEinstein.WarmTransportCanonicalCandidateReadout

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)

local notation "I" => Fin b.particles
local notation "X" => Torus b.side
local notation "Ω" => CanonicalLoopSample b
local notation "half" => canonicalLoopHalfPath b T
local notation "read" => fixedTwoCutChronologicalPaths b (wholePeriodCanonicalHalfTime T) 1

/-- Points in the open neighborhood used for anchor and separation tests. -/
def warmTransportOpenSiteBall (r : ℝ) (x : X) : Set X :=
  {y | torusDistance b.side x y < 200 * r}

/-- The anchor test fails when the canonical midpoint population exceeds
the available cap. -/
def WarmTransportHalfAnchorFail (r : ℝ) (cap : ℕ) (x : X) (p : Ω) : Prop :=
  cap < (canonicalHalfTestedLabels b {ω | ω 0 0 ∈ warmTransportOpenSiteBall b r x} (half false p)).card

/-- Both canonical half branches contribute to the physical visitor cap. -/
def WarmTransportHalfVisitorFail (r : ℝ) (visitors : ℕ) (x : X) (p : Ω) : Prop :=
  visitors < (canonicalHalfTestedLabels b {ω | pathVisitsBall b.side (200 * r) x 0 ω}
      (half false p)).card +
    (canonicalHalfTestedLabels b {ω | pathVisitsBall b.side (200 * r) x 0 ω} (half true p)).card

/-- A projected irregular path in either canonical half fails the site. -/
def WarmTransportHalfRegularFail (r reg : ℝ) (x : X) (p : Ω) : Prop :=
  ∃ j : Bool, ∃ i : I,
    pathVisitsBall b.side (200 * r) x 0 (singleSegment (half j p) i) ∧
      singleSegment (half j p) i ∈ goodSiteExactProjectedIrregular b.side (T.val⁻¹ / 2) reg

/-- The midpoint and phase-zero proximity tests are the two endpoint
proximity tests of the first canonical half path. -/
def WarmTransportHalfSeparationFail (r clearance : ℝ) (x : X) (p : Ω) : Prop :=
  canonicalPhaseClosePair b 0 (warmTransportOpenSiteBall b r x) clearance (half false p) ∨
    canonicalPhaseClosePair b 1 (warmTransportOpenSiteBall b r x) clearance (half false p)

private theorem warmTransport_canonicalChronologicalPath (p : Ω) (j : Bool) (i : I) :
    (read p.1 p.2).2 (j, i) =
      if j then reverseConfigurationPath 1 b.side (singleSegment (half false p) i)
      else singleSegment (half true p) i := by
  apply ContinuousMap.ext
  intro u
  funext a
  have h := fixedTwoCutChronologicalPaths_refl_slot b (wholePeriodCanonicalHalfTime T) p.1 p.2 j i u a
  rw [show (1 : Equiv.Perm I) = Equiv.refl I from rfl]
  rw [h]
  cases j
  · rw [ite_eq_right (by decide : ¬ false = true), ite_eq_right (by decide : ¬ false = true),
      canonicalLoopHalfPath_eq_occupationBranch]
    rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, reverseConfigurationPath_apply, canonicalLoopHalfPath_eq_occupationBranch]
    rfl

private theorem goodSiteExactProjectedIrregular_reverse (L : SideLength) (t reg : ℝ)
    (ω : ConfigurationPath 1 L) :
    reverseConfigurationPath 1 L ω ∈ goodSiteExactProjectedIrregular L t reg ↔
      ω ∈ goodSiteExactProjectedIrregular L t reg := by
  have hGap (a b : Time) : |(reverseTime b : ℝ) - (reverseTime a : ℝ)| = |(a : ℝ) - (b : ℝ)| := by
    change |1 - (b : ℝ) - (1 - (a : ℝ))| = _
    congr 1
    ring
  simp only [goodSiteExactProjectedIrregular, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨j, a, b, h, hd⟩
    exact ⟨j, reverseTime b, reverseTime a, by rwa [hGap], by rwa [intervalDiameter_reverse] at hd⟩
  · rintro ⟨j, a, b, h, hd⟩
    exact ⟨j, reverseTime b, reverseTime a, by rwa [hGap],
      by rwa [intervalDiameter_reverse, reverseTime_reverse, reverseTime_reverse]⟩

private theorem warmTransport_canonicalSiteVisits (r : ℝ) (x : X) (p : Ω) (j : Bool) (i : I) :
    pathVisitsBall b.side (200 * r) x 0 ((read p.1 p.2).2 (j, i)) ↔
      pathVisitsBall b.side (200 * r) x 0 (singleSegment (half (!j) p) i) := by
  rw [warmTransport_canonicalChronologicalPath]
  cases j <;> simp

private theorem warmTransport_canonicalSiteIrregular (reg : ℝ) (p : Ω) (j : Bool) (i : I) :
    (read p.1 p.2).2 (j, i) ∈ goodSiteExactProjectedIrregular b.side (T.val⁻¹ / 2) reg ↔
      singleSegment (half (!j) p) i ∈ goodSiteExactProjectedIrregular b.side (T.val⁻¹ / 2) reg := by
  rw [warmTransport_canonicalChronologicalPath]
  cases j <;> simp [goodSiteExactProjectedIrregular_reverse]

set_option maxHeartbeats 2300000 in
/-- The four original site failure events are exactly the canonical
half-path tests. The equality holds under the actual closed path law. -/
theorem ae_warmTransportCanonicalLoopSiteFailure_iff_halfPaths
    (r reg clearance : ℝ) (cap visitors : ℕ) (x : X) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T,
      ¬WarmTransportCanonicalLoopSitePass b T k r reg clearance cap visitors x p ↔
        WarmTransportHalfAnchorFail b T r cap x p ∨ WarmTransportHalfVisitorFail b T r visitors x p ∨
          WarmTransportHalfRegularFail b T r reg x p ∨ WarmTransportHalfSeparationFail b T r clearance x p := by
  filter_upwards [canonicalLoopHalfPath_endpoints_ae b v T false] with p hP
  let vert (q : Bool × I) := wholePeriodVertexPosition b 1 (read p.1 p.2).1 q
  let path (q : Bool × I) := (read p.1 p.2).2 q
  let near (q : Bool × I) := torusDistance b.side x (vert q) < 200 * r
  let visits (q : Bool × I) := pathVisitsBall b.side (200 * r) x 0 (path q)
  let irregular (q : Bool × I) := path q ∈ goodSiteExactProjectedIrregular b.side (T.val⁻¹ / 2) reg
  have hVertex (j : Bool) (i : I) : vert (j, i) = half false p (if j then 1 else 0) i := by
    cases j
    · exact (congrArg (fun e : LabelledEndpoints b ↦ e.1 i) hP).symm
    · have h := (congrArg (fun e : LabelledEndpoints b ↦ e.2 i) hP).symm
      have he : vert (true, i) = p.2.1.2 i := by
        change relabelConfiguration b 1 p.2.1.2 i = _
        simp
      exact he.trans h
  have hAnchor : ((Finset.univ : Finset (Bool × I)).filter (fun a ↦ a.1 = false ∧ near a)).card =
      (canonicalHalfTestedLabels b {ω | ω 0 0 ∈ warmTransportOpenSiteBall b r x} (half false p)).card := by
    rw [canonicalHalfTestedLabels, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have hNear (i : I) : near (false, i) ↔
        singleSegment (half false p) i 0 0 ∈ warmTransportOpenSiteBall b r x := by
      unfold near
      rw [hVertex]
      rfl
    simp only [Bool.true_eq_false, false_and, ite_false, Finset.sum_const_zero, zero_add, true_and, mem_ofPred_eq, hNear]
  have hVisits : ((Finset.univ : Finset (Bool × I)).filter visits).card =
      (canonicalHalfTestedLabels b {ω | pathVisitsBall b.side (200 * r) x 0 ω} (half false p)).card +
      (canonicalHalfTestedLabels b {ω | pathVisitsBall b.side (200 * r) x 0 ω} (half true p)).card := by
    rw [canonicalHalfTestedLabels, canonicalHalfTestedLabels, Finset.card_filter, Finset.card_filter,
      Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have hV (j : Bool) (i : I) : visits (j, i) ↔
        pathVisitsBall b.side (200 * r) x 0 (singleSegment (half (!j) p) i) :=
      warmTransport_canonicalSiteVisits b T r x p j i
    change ((∑ i, if visits (true, i) then 1 else 0) + ∑ i, if visits (false, i) then 1 else 0) = _
    simp only [hV, Bool.not_true, Bool.not_false, mem_ofPred_eq]
  have hIrregular : (∃ q : Bool × I, visits q ∧ irregular q) ↔
      WarmTransportHalfRegularFail b T r reg x p := by
    constructor
    · rintro ⟨⟨j, i⟩, hv, hI⟩
      exact ⟨!j, i, (warmTransport_canonicalSiteVisits b T r x p j i).mp hv,
        (warmTransport_canonicalSiteIrregular b T reg p j i).mp hI⟩
    · rintro ⟨j, i, hv, hI⟩
      refine ⟨(!j, i), (warmTransport_canonicalSiteVisits b T r x p (!j) i).mpr ?_,
        (warmTransport_canonicalSiteIrregular b T reg p (!j) i).mpr ?_⟩
      · simpa only [Bool.not_not] using hv
      · simpa only [Bool.not_not] using hI
  have hSep : (∃ q s : Bool × I, q ≠ s ∧ q.1 = s.1 ∧ near q ∧ near s ∧
      torusDistance b.side (vert q) (vert s) ≤ clearance) ↔ WarmTransportHalfSeparationFail b T r clearance x p := by
    have hN (j : Bool) (i : I) : near (j, i) ↔
        half false p (if j then 1 else 0) i ∈ warmTransportOpenSiteBall b r x := by unfold near; rw [hVertex]; rfl
    have hPhase (j : Bool) : (∃ i l : I, (j, i) ≠ (j, l) ∧ near (j, i) ∧ near (j, l) ∧
        torusDistance b.side (vert (j, i)) (vert (j, l)) ≤ clearance) ↔
        canonicalPhaseClosePair b (if j then 1 else 0) (warmTransportOpenSiteBall b r x) clearance (half false p) := by
      have hNe (i l : I) : (j, i) ≠ (j, l) ↔ i ≠ l :=
        ⟨fun h hi ↦ h (congrArg (Prod.mk j) hi), fun h hi ↦ h (congrArg Prod.snd hi)⟩
      simp only [hNe, hN, hVertex, canonicalPhaseClosePair]
    constructor
    · rintro ⟨⟨j, i⟩, ⟨l, z⟩, hne, hEq, hi, hz, hdist⟩
      change j = l at hEq
      subst l
      cases j
      · exact Or.inl ((hPhase false).mp ⟨i, z, hne, hi, hz, hdist⟩)
      · exact Or.inr ((hPhase true).mp ⟨i, z, hne, hi, hz, hdist⟩)
    · intro h
      rcases h with h₀ | h₁
      · obtain ⟨i, j, hne, hi, hj, hd⟩ := (hPhase false).mpr h₀
        exact ⟨(false, i), (false, j), hne, rfl, hi, hj, hd⟩
      · obtain ⟨i, j, hne, hi, hj, hd⟩ := (hPhase true).mpr h₁
        exact ⟨(true, i), (true, j), hne, rfl, hi, hj, hd⟩
  change ¬ (((Finset.univ : Finset (Bool × I)).filter (fun a ↦ a.1 = false ∧ near a)).card ≤ cap ∧
    ((Finset.univ : Finset (Bool × I)).filter visits).card ≤ visitors ∧
    (∀ q, visits q → ¬irregular q) ∧
    (∀ q s, q ≠ s → q.1 = s.1 → near q → near s → clearance < torusDistance b.side (vert q) (vert s))) ↔ _
  simp only [not_and_or, not_le, hAnchor, hVisits]
  push Not
  rw [hIrregular, hSep]
  rfl

end
end BoseEinstein
