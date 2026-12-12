import BoseEinstein.WarmTransportCloseCutReadout
import BoseEinstein.WarmTransportCloseUniformCompact
import BoseEinstein.SparseFieldTorusGrowthMesh

/-! Uniform close-pair tails at warm sites from the physical Gibbs energy cap. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

open private finite_cutNeumannCell finite_cutNeumannInside finite_cutNeumannOutside
  from BoseEinstein.CanonicalTerminalNeumannColumns
open private sparseField_torusDistance_add_right from BoseEinstein.SparseFieldTorusGrowthMesh
open private measurableSet_warmTransportOpenSiteBall from BoseEinstein.WarmTransportCanonicalSiteProbability

noncomputable section

private abbrev Coordinate := Fin 3 → ℝ

private theorem measure_canonicalCutLaw_warmTransportClose_translate (b : Box) (v : Interaction)
    (T : Temperature) (r s : ℝ) (x z : Torus b.side) :
    canonicalCutLaw b v T {p | subperiodConfigurationClosePair b (warmTransportOpenSiteBall b r (x + z)) s p} =
      canonicalCutLaw b v T {p | subperiodConfigurationClosePair b (warmTransportOpenSiteBall b r x) s p} := by
  let E (y : Torus b.side) : Set (Configuration b) :=
    {p | subperiodConfigurationClosePair b (warmTransportOpenSiteBall b r y) s p}
  have hE (y : Torus b.side) : MeasurableSet (E y) := measurableSet_subperiodConfigurationClosePair b
    (measurableSet_warmTransportOpenSiteBall b r y) s
  let τ := translateCanonicalLoopSample b z
  let ν := canonicalLoopMeasure b v T
  let f := canonicalCutConfiguration b
  have hτ := translateCanonicalLoopSample_preserving b v T z
  have hf := measurable_canonicalCutConfiguration b
  have hSet : τ ⁻¹' (f ⁻¹' E (x + z)) = f ⁻¹' E x := by
    ext p
    change subperiodConfigurationClosePair b (warmTransportOpenSiteBall b r (x + z)) s (f (τ p)) ↔
      subperiodConfigurationClosePair b (warmTransportOpenSiteBall b r x) s (f p)
    have hPos (i : Fin b.particles) : f (τ p) i = f p i + z := rfl
    simp only [subperiodConfigurationClosePair, warmTransportOpenSiteBall, mem_ofPred_eq,
      hPos, sparseField_torusDistance_add_right]
  change ν.map f (E (x + z)) = ν.map f (E x)
  rw [Measure.map_apply hf (hE _), Measure.map_apply hf (hE _), ← hSet,
    ← Measure.map_apply hτ.measurable (hf (hE _)), hτ.map_eq]

private theorem warmTransport_centeredChart {L : SideLength} {R : ℝ} (hR : 0 < R)
    (hL : 800 * R ≤ L.val) (y : Torus L) :
    let a : Coordinate := fun _ ↦ 400 * R
    let z := localTorusPositionProject L a
    torusDistance L z y ≤ 200 * R →
      localTorusPositionLift L y = a + WithLp.ofLp (torusLocalPosition L z y) ∧
      localTorusPositionLift L y ∈ localHalfOpenCube 0 (800 * R) := by
  intro a z hy
  let p := torusLocalPosition L z y
  let Y := a + WithLp.ofLp p
  have hY : Y ∈ localHalfOpenCube 0 (800 * R) := by
    intro j hj
    have hp := abs_le.mp ((abs_position_apply_le_norm p j).trans ((norm_torusLocalPosition L z y).trans_le hy))
    simp only [mem_Ico, Pi.zero_apply, zero_add]
    change 0 ≤ 400 * R + p j ∧ 400 * R + p j < 800 * R
    exact ⟨by linarith only [hp.1, hR], by linarith only [hp.2, hR]⟩
  have hProj : localTorusPositionProject L Y = y := by
    rw [show Y = a + WithLp.ofLp p from rfl, localTorusPositionProject_add, add_comm]
    exact torusProjectLocalPosition_torusLocalPosition L z y
  have hLift := localTorusPositionLift_project_of_mem L Y (localHalfOpenCube_subset_of_le hL hY)
  rw [hProj] at hLift
  exact ⟨hLift, hLift.symm ▸ hY⟩

private theorem warmTransportCloseEvent_subset_chart (b : Box) {R : ℝ} (hR : 0 < R)
    (hL : 800 * R ≤ b.side.val) {r s s₀ : ℝ} (hr : r ≤ R) (hs : s ≤ s₀) :
    {x | subperiodConfigurationClosePair b
      (warmTransportOpenSiteBall b r (localTorusPositionProject b.side (fun _ ↦ 400 * R))) s x} ⊆
      warmTransportCartesianCloseInCut b (localHalfOpenCube 0 (800 * R)) s₀ := by
  let a : Coordinate := fun _ ↦ 400 * R
  let z := localTorusPositionProject b.side a
  intro X hX
  obtain ⟨i, j, hn, hi, hj, hD⟩ := hX
  have hi' : torusDistance b.side z (X i) ≤ 200 * R :=
    (show torusDistance b.side z (X i) < 200 * r from hi).le.trans (by linarith only [hr])
  have hj' : torusDistance b.side z (X j) ≤ 200 * R :=
    (show torusDistance b.side z (X j) < 200 * r from hj).le.trans (by linarith only [hr])
  obtain ⟨hiL, hiM⟩ := warmTransport_centeredChart hR hL (X i) hi'
  obtain ⟨hjL, hjM⟩ := warmTransport_centeredChart hR hL (X j) hj'
  refine ⟨i, j, hn, hiM, hjM, ?_⟩
  rw [hiL, hjL, dist_eq_norm, add_sub_add_left_eq_sub]
  let p := torusLocalPosition b.side z (X i) - torusLocalPosition b.side z (X j)
  have hNorm : ‖p‖ = torusDistance b.side (X i) (X j) :=
    (torusDistance_eq_norm_torusLocalPosition_sub b.side z (X i) (X j)
      (by linarith only [hL] : 2 * (200 * R) ≤ b.side.val / 2) hi' hj').symm
  change ‖WithLp.ofLp p‖ ≤ s₀
  refine ((pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun d ↦ PiLp.norm_apply_le p d).trans ?_
  exact hNorm.le.trans (hD.trans hs)

set_option maxHeartbeats 1400000 in
/-- At fixed maximum site radius, the exact two-phase close-pair failure
is uniformly small under the native density and two-temperature energy caps. -/
theorem exists_warmTransportHalfSeparationFail_le_of_bulkCaps {R C D ε : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ s₀ > (0 : ℝ), ∀ (b : Box) (v : Interaction) (T : Temperature),
      800 * R ≤ b.side.val → b.density ≤ D → 0 < interactionPartitionFunction b v T →
      (2 * canonicalFreeEnergy b v T - canonicalFreeEnergy b v (doubleTemperature T)) / b.volume ≤ C →
      ∀ {r s : ℝ}, r ≤ R → s ≤ s₀ → ∀ x : Torus b.side,
      (canonicalLoopMeasure b v T).real {p | WarmTransportHalfSeparationFail b T r s x p} ≤ ε := by
  let l := 800 * R
  let Q := localHalfOpenCube 0 l
  have hl : 0 < l := by dsimp only [l]; positivity
  let U := {x : Box × Interaction × Temperature | l ≤ x.1.side.val ∧ x.1.density ≤ D ∧
    0 < interactionPartitionFunction x.1 x.2.1 x.2.2 ∧
    (2 * canonicalFreeEnergy x.1 x.2.1 x.2.2 -
      canonicalFreeEnergy x.1 x.2.1 (doubleTemperature x.2.2)) / x.1.volume ≤ C}
  let box (x : U) := x.val.1
  let int (x : U) := x.val.2.1
  let temp (x : U) := x.val.2.2
  let hSub (x : U) : Q ⊆ localHalfOpenCube 0 (box x).side.val := localHalfOpenCube_subset_of_le x.property.1
  let hZ (x : U) : 0 < interactionPartitionFunction (box x) (int x) (temp x) := x.property.2.2.1
  have hBasis (x : U) (S : Finset (Fin (box x).particles)) :
      ∃ W : Set (Lp ℂ 2 (cutOutsideMeasure (box x) S Q)),
        ∃ _ : HilbertBasis W ℂ (Lp ℂ 2 (cutOutsideMeasure (box x) S Q)), True := by
    obtain ⟨W, basis, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (cutOutsideMeasure (box x) S Q))
    exact ⟨W, basis, trivial⟩
  choose J B _ using hBasis
  let A (x : U) (S : Finset (Fin (box x).particles)) := physicalCutNeumannBasis (box x) S 0 hl
  let F (x : U) := canonicalCartesianCutExpectation (box x) (measurableSet_localHalfOpenCube 0 l)
    (hSub x) (B x) (int x) (temp x)
  let K := closure (range F)
  have hK : IsCompact K := isCompact_closure_range_canonicalCartesianCutExpectation_of_bulkCaps
    0 hl box int temp hSub B hZ hC (fun x ↦ x.property.2.1) (fun x ↦ x.property.2.2.2)
  have hNormal : K ⊆ (↑(localTraceClassSubspace (H := CartesianCutFock Q)) : Set _) := by
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨x, rfl⟩
    exact cartesianSymmetricNormalExpectations_le_traceClassSubspace Q
      (canonicalCartesianCutExpectation_mem_symmetricNormal (box x) (measurableSet_localHalfOpenCube 0 l)
        (hSub x) (A x) (B x) (int x) (temp x) (hZ x))
  obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_uniform_cartesianCloseEffect_of_compact Q hK hNormal (half_pos hε))
  let s₀ := warmTransportCloseThreshold m
  refine ⟨s₀, warmTransportCloseThreshold_pos m, ?_⟩
  intro b v T hb hD hbZ hBC r s hr hs x
  let i : U := ⟨(b, v, T), hb, hD, hbZ, hBC⟩
  let z := localTorusPositionProject b.side (fun _ ↦ 400 * R)
  let μ := canonicalCutLaw b v T
  let E := warmTransportCartesianCloseInCut b Q s₀
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hbZ
  let _ : IsFiniteMeasure μ := by dsimp only [μ, canonicalCutLaw]; infer_instance
  have hEt : μ.real E ≤ ε / 2 := by
    have hMass := canonicalCartesianCutExpectation_closeEffect (box i) (measurableSet_localHalfOpenCube 0 l)
      (hSub i) (A i) (B i) (int i) (temp i) (hZ i) s₀
    change (F i (warmTransportCartesianCloseEffect Q s₀)).re = (canonicalHalfPositionMeasure b v T).real E at hMass
    change (canonicalCutLaw b v T).real E ≤ _
    rw [warmTransport_canonicalCutLaw_eq_halfPosition b v T hbZ, ← hMass]
    exact (Complex.re_le_norm _).trans (hm m le_rfl (F i) (subset_closure (mem_range_self i))).le
  have hShift := congrArg ENNReal.toReal
    (measure_canonicalCutLaw_warmTransportClose_translate b v T r s x (z - x))
  rw [show x + (z - x) = z by abel] at hShift
  refine (canonicalLoopMeasure_real_warmTransportHalfSeparationFail_le_cutLaw b v T hbZ r s x).trans ?_
  have hBound : μ.real {p | subperiodConfigurationClosePair b (warmTransportOpenSiteBall b r x) s p} ≤ ε / 2 := by
    change (μ {p | subperiodConfigurationClosePair b (warmTransportOpenSiteBall b r x) s p}).toReal ≤ _
    rw [← hShift]
    exact (measureReal_mono (μ := μ) (warmTransportCloseEvent_subset_chart b hR hb hr hs)
      (measure_ne_top μ E)).trans hEt
  linarith only [hBound]

end
end BoseEinstein
