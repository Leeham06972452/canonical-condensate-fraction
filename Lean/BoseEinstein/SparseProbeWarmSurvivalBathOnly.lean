import BoseEinstein.SparseProbeWarmSelfContactScale

/-! The warm replant survival comparison with its self-contact term discharged. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private theorem measurableSet_sparseWholePeriodSelfBad (r : ℝ) :
    MeasurableSet (s.sparseWholePeriodSelfBad r) := by
  classical
  let Z := Bool × Fin b.particles
  let A (q w : Z) : Set s.PriorSample :=
    if q.1 = w.1 ∧ q ≠ w ∧ q ∉ s.Exterior ∧ w ∉ s.Exterior then
      (fun p ↦ ((s.reconstruct p).2 q, (s.reconstruct p).2 w)) ⁻¹'
        openArmCanonicalContact b.side (fun _ ↦ {p | p.1 = p.2}) r
    else ∅
  have hA (q w : Z) : MeasurableSet (A q w) := by
    unfold A
    split
    · exact (((measurable_pi_apply q).comp s.measurable_reconstruct.snd).prodMk
      ((measurable_pi_apply w).comp s.measurable_reconstruct.snd))
        (measurableSet_openArmCanonicalContact b.side (fun _ ↦ isClosed_eq continuous_fst continuous_snd) r)
    · exact MeasurableSet.empty
  have hEq : s.sparseWholePeriodSelfBad r = ⋃ q, ⋃ w, A q w := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨q, w, hPhase, hDiff, hq, hw, t, ht⟩
      refine ⟨q, w, ?_⟩
      have h : q.1 = w.1 ∧ q ≠ w ∧ q ∉ s.Exterior ∧ w ∉ s.Exterior := ⟨hPhase, hDiff, hq, hw⟩
      have hA' : A q w = _ := ite_eq_left h
      rw [hA']
      exact ⟨0, (t, t), rfl, ht⟩
    · rintro ⟨q, w, hHit⟩
      by_cases h : q.1 = w.1 ∧ q ≠ w ∧ q ∉ s.Exterior ∧ w ∉ s.Exterior
      · have hA' : A q w = _ := ite_eq_left h
        rw [hA'] at hHit
        obtain ⟨_, ⟨u, t⟩, hTime, hDist⟩ := hHit
        change u = t at hTime
        subst t
        exact ⟨q, w, h.1, h.2.1, h.2.2.1, h.2.2.2, u, hDist⟩
      · have hA' : A q w = ∅ := ite_eq_right h
        rw [hA'] at hHit
        exact (Set.notMem_empty p hHit).elim
  rw [hEq]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion (hA q)

/-- A pointwise self-contact bound integrates to probe volume times that
bound under the actual uniform-root, independent-bridge proposal law. -/
theorem sparseWholePeriodDirect_rejected_le_volume_self_add_bath [Subsingleton s.Active] (root : s.Active)
    (r : ℝ) (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) {D : Set (Torus b.side)}
    (hD : MeasurableSet D) {y : Fin 2 → Torus b.side → Point} (hy : ∀ d, Measurable (y d))
    {S : ℝ≥0∞} (hS : ∀ x ∈ D, (Bridge.law.prod Bridge.law)
      {β | s.sparseWholePeriodDirectSample root z ξ (fun _ ↦ y 0 x) (fun _ ↦ y 1 x) (x, β) ∈
        s.sparseWholePeriodSelfBad r} ≤ S) :
    let μ := staticProbeRootDirectProposal b D
    let P := s.sparseWholePeriodDirectSample root z ξ (y 0) (y 1)
    let clear := (fun p ↦ (s.reconstruct (P p)).2) ⁻¹' s.sparseWholePeriodLiveClear r
    μ clearᶜ ≤ (volume : Measure (Torus b.side)) D * S + μ (P ⁻¹' s.sparseWholePeriodBathBad r) := by
  intro μ P clear
  have hEq : clearᶜ = (P ⁻¹' s.sparseWholePeriodSelfBad r) ∪ (P ⁻¹' s.sparseWholePeriodBathBad r) :=
    Set.ext fun p ↦ s.not_mem_sparseWholePeriodLiveClear_iff r (P p)
  have hP : Measurable P := s.measurable_sparseWholePeriodDirectSample root z ξ (hy 0) (hy 1)
  have hSelf : MeasurableSet (P ⁻¹' s.sparseWholePeriodSelfBad r) :=
    hP (s.measurableSet_sparseWholePeriodSelfBad r)
  have hInt : μ (P ⁻¹' s.sparseWholePeriodSelfBad r) ≤ (volume : Measure (Torus b.side)) D * S := by
    change (((volume : Measure (Torus b.side)).restrict D).prod (Bridge.law.prod Bridge.law))
      (P ⁻¹' s.sparseWholePeriodSelfBad r) ≤ _
    rw [Measure.prod_apply hSelf]
    refine (setLIntegral_mono' hD fun x hx ↦ hS x hx).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  rw [hEq]
  exact (measure_union_le _ _).trans (add_le_add hInt le_rfl)

set_option maxHeartbeats 1200000 in
/-- For the centered warm proposal, only the integrated bath-contact
mass remains in the physical rejection estimate. -/
theorem exists_sparseWholePeriodDirect_rejected_le_dilute_self_add_bath
    {c₀ A H : ℝ} (hc₀ : 0 < c₀) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Subsingleton s.Active]
        (root : s.Active) (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
        {D : Set (Torus b.side)}, MeasurableSet D →
      c₀ ≤ s.halfTime.val →
      (∀ x ∈ D, ∀ d, torusDistance b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2) x ≤
        (H / 2) * Real.sqrt (2 * s.armDuration.val)) →
      ∀ {u r : ℝ}, 0 < u → 0 ≤ r → r ≤ A * u → 4 * u ^ 2 ≤ s.halfTime.val →
      let m := sparseWarmPhysicalMeshSize u s.halfTime.val
      let μ := staticProbeRootDirectProposal b D
      let y := s.sparseWholePeriodCenteredEnd root z
      let P := s.sparseWholePeriodDirectSample root z ξ (y 0) (y 1)
      let clear := (fun p ↦ (s.reconstruct (P p)).2) ⁻¹' s.sparseWholePeriodLiveClear r
      let S := ENNReal.ofReal (C * u * s.armDuration.val) +
        ((m * (Fintype.card (SparseWarmPiece s)) ^ 2 : ℕ) : ℝ≥0∞) *
          sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * s.armDuration.val)) H
      μ clearᶜ ≤ (volume : Measure (Torus b.side)) D * S + μ (P ⁻¹' s.sparseWholePeriodBathBad r) := by
  obtain ⟨C, hC, hSelf⟩ := exists_sparseWholePeriodDirectSelfBad_dilute_le hc₀ hA hH
  refine ⟨C, hC, ?_⟩
  intro b k s _ root z ξ D hD ht hPins u r hu hr hR hSmall m μ y P clear S
  exact s.sparseWholePeriodDirect_rejected_le_volume_self_add_bath root r z ξ hD
    (fun d ↦ s.measurable_sparseWholePeriodCenteredEnd root z d)
    (fun x hx ↦ hSelf s root z ξ x ht (hPins x hx) hu hr hR hSmall)

end
end BoseEinstein.OpenArmWholePeriodStitch
