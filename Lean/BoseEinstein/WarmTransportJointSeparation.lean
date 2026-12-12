import BoseEinstein.WarmTransportCanonicalSeparationCut
import BoseEinstein.ColdNativeCloseProbes

/-! Joint close-pair failures at the two physical warm cuts. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal Topology

open private measurableSet_warmTransportOpenSiteBall from BoseEinstein.WarmTransportCanonicalSiteProbability
open private sparseMeshCenter_mem from BoseEinstein.SparseFieldTorusSmoothingMesh

noncomputable section

/-- At any common phase of the warm half path the joint close-pair event
has exactly the stationary physical cut probability, including the independent marks. -/
theorem measure_warmTransportAllPhaseClosePairs_eq_cutLaw
    (b : Box) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    (hZ : 0 < interactionPartitionFunction b v T) {ι : Type*} [Fintype ι]
    (S : Finset ι) (center : ι → Torus b.side) (r clearance : ℝ) (phase : Time) :
    canonicalMarkedLoopMeasure b v T α {p | ∀ i ∈ S,
      canonicalPhaseClosePair b phase (warmTransportOpenSiteBall b r (center i)) clearance
        (canonicalLoopHalfPath b T false p.1)} =
      canonicalCutLaw b v T {X | ∀ i ∈ S,
        subperiodConfigurationClosePair b (warmTransportOpenSiteBall b r (center i)) clearance X} := by
  let A (i : ι) := warmTransportOpenSiteBall b r (center i)
  let E : Set (Configuration b) := {X | ∀ i ∈ S, subperiodConfigurationClosePair b (A i) clearance X}
  let F (ω : ConfigurationPath b.particles b.side) := ω phase
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_subperiodConfigurationClosePair b (measurableSet_warmTransportOpenSiteBall b r (center i)) clearance
  have hF : Measurable F := (continuous_eval_const phase).measurable
  change canonicalMarkedLoopMeasure b v T α (canonicalMarkedFirstHalf b T ⁻¹' (F ⁻¹' E)) = _
  rw [← Measure.map_apply (measurable_canonicalMarkedFirstHalf b T) (hF hE),
    map_canonicalMarkedLoopMeasure_firstHalf, ← Measure.map_apply hF hE]
  exact congrArg (fun μ : Measure (Configuration b) ↦ μ E)
    (map_canonicalHalfPathMeasure_phase_eq_cutLaw b v T hZ phase)

/-- For dilute hard spheres at fixed radius and temperature, the two actual
warm cuts have a geometric close-pair upper tail on every periodic mesh list.
The maximum site width fixes the volume factor, uniformly in the volume and list size. -/
theorem exists_warmTransportHardSphereJointClosePairs_le_pow
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ} (hD : 0 < D) (R : ℝ)
    (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume → ∀ {m : ℕ}, 0 < m → torusMeshWidth b.side m ≤ R →
      ∀ (S : Finset (Child m)) {clearance : ℝ}, 0 ≤ clearance → clearance ≤ s₀ →
      ∀ (α : Icc (0 : ℝ) 1) (phase : Time),
      canonicalMarkedLoopMeasure b (.hardSphere a) T α {z | ∀ i ∈ S,
        canonicalPhaseClosePair b phase
          (warmTransportOpenSiteBall b (torusMeshWidth b.side m) (torusMeshCenter b.side i)) clearance
          (canonicalLoopHalfPath b T false z.1)} ≤ p ^ S.card := by
  obtain ⟨C, _, hBall⟩ := exists_uniform_canonicalMarkedHardSphere_meshBallClosePairs_le a T hD hDilute
  let d := ((2 * 401 + 1) ^ 3 : ℕ)
  let A := (ENNReal.ofReal C) ^ 2 * ENNReal.ofReal (4 * Real.pi * (200 * R) ^ 3)
  let f (s : ℝ) := A * ENNReal.ofReal (4 * Real.pi * s ^ 3)
  have hA : A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hf : ContinuousAt f 0 := ((ENNReal.continuous_const_mul hA).comp
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 3)))).continuousAt
  have hf₀ : f 0 = 0 := by simp [f]
  have hSmall : ∀ᶠ s : ℝ in 𝓝 0, f s < p ^ d := by
    have h := hf.tendsto
    rw [hf₀] at h
    exact h.eventually (gt_mem_nhds (ENNReal.pow_pos hp _))
  obtain ⟨ε, hε, hThreshold⟩ := Metric.eventually_nhds_iff.mp hSmall
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro b hSide hL hN m hm hWidth S clearance hs hs₀ α phase
  let r := torusMeshWidth b.side m
  let c := (ENNReal.ofReal C) ^ 2 * ENNReal.ofReal (4 * Real.pi * (200 * r) ^ 3) *
    ENNReal.ofReal (4 * Real.pi * clearance ^ 3)
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hc : c ≤ p ^ d := by
    have hRad : 4 * Real.pi * (200 * r) ^ 3 ≤ 4 * Real.pi * (200 * R) ^ 3 := by
      dsimp only [r] at hr ⊢
      gcongr
    have hNear : dist clearance 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs]
      linarith
    exact (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hRad)) le_rfl).trans
      (hThreshold hNear).le
  have hc₁ : c ≤ 1 := hc.trans (pow_le_one₀ zero_le hp₁)
  have hGeom : 2 * (200 * r) < (401 : ℕ) * torusMeshWidth b.side m := by
    change 2 * (200 * r) < 401 * r
    linarith
  have hCount : S.card ≤ d * (S.card ⌈/⌉ d) :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < d)).mp le_rfl
  calc
    _ ≤ canonicalMarkedLoopMeasure b (.hardSphere a) T α {z | ∀ i ∈ S,
      canonicalPhaseClosePair b phase (deletionTorusExclusionBall b.side (torusMeshCenter b.side i) (200 * r))
        clearance (canonicalMarkedFirstHalf b T z)} := by
      apply measure_mono
      intro z hz i hi
      obtain ⟨j, k, hjk, hj, hk, hd⟩ := hz i hi
      exact ⟨j, k, hjk, (show _ < 200 * r from hj).le, (show _ < 200 * r from hk).le, hd⟩
    _ ≤ c ^ (S.card ⌈/⌉ d) := hBall b hSide hL hN α phase hm S _
      (fun i _ ↦ sparseMeshCenter_mem b.side hm i) 401 (by positivity) hs hGeom hc₁
    _ ≤ p ^ S.card := by
      refine (pow_le_pow_left' hc _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right_of_le_one' hp₁ hCount

/-- The phase bound in witness coordinates uses the same centers as the
warm joint tests. Every balanced witness gives an injective list of cells. -/
theorem measure_warmTransportWitnessPhaseClosePairs_le_of_mesh
    (b : Box) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1)
    {n N : ℕ} {period ζ clearance : ℝ} (V : Finset GoodSiteWitness.Position) (hV : BalancedPeriodicSites n N period ζ V)
    (center : GoodSiteWitness.Position → Torus b.side)
    (hCenter : ∀ w (hw : w ∈ V), center w = torusMeshCenter b.side (fun j ↦ ⟨w j, hV.2.1 w hw j⟩))
    (phase : Time) (p : ℝ≥0∞)
    (hMesh : let S := subperiodWitnessSites V hV.2.1
      canonicalMarkedLoopMeasure b v T α {z | ∀ i ∈ S, canonicalPhaseClosePair b phase
        (warmTransportOpenSiteBall b (torusMeshWidth b.side (n * N)) (torusMeshCenter b.side i)) clearance
        (canonicalLoopHalfPath b T false z.1)} ≤ p ^ S.card) :
    canonicalMarkedLoopMeasure b v T α {z | ∀ w ∈ V, canonicalPhaseClosePair b phase
      (warmTransportOpenSiteBall b (torusMeshWidth b.side (n * N)) (center w)) clearance
      (canonicalLoopHalfPath b T false z.1)} ≤ p ^ V.card := by
  let S := subperiodWitnessSites V hV.2.1
  have hCard : S.card = V.card := card_subperiodWitnessSites V hV.2.1
  rw [← hCard]
  refine (measure_mono ?_).trans hMesh
  intro z hz i hi
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hi
  exact hCenter w.val w.property ▸ hz w.val w.property

end
end BoseEinstein
