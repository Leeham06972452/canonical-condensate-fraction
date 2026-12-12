import BoseEinstein.CanonicalSubperiodActivePhaseLaw
import BoseEinstein.SparseFieldTorusSmoothingMesh

/-! # Joint endpoint separation for the actual subperiod site tests -/

namespace BoseEinstein

open MeasureTheory Set Filter GoodSiteRouting GoodSiteWitness OpenArmSubperiodFreezeData
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical Topology

open private sparseMeshCenter_mem from BoseEinstein.SparseFieldTorusSmoothingMesh

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

noncomputable section

private def subperiodActivePhaseVertex (b : Box) (phase : Fin 3) (i : Fin b.particles) :
    OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles) :=
  if phase = 0 then .inl (i, 0) else if phase = 1 then .inr (i, 0) else .inl (i, 1)

variable (b : Box) (r radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "Vertex" => OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles)
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "close" => canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap

private theorem subperiodActivePhaseVertex_injective (phase : Fin 3) :
    Function.Injective (subperiodActivePhaseVertex b phase) := by
  intro i j h
  fin_cases phase <;> simpa [subperiodActivePhaseVertex] using h

private theorem activeVertex_has_phaseLabel_iff (phase : Fin 3) (j : Vertex) :
    (D).ActiveVertex j ∧ (D).layout.vertexPhase j = phase ↔
      ∃ i : Fin b.particles, j = subperiodActivePhaseVertex b phase i := by
  fin_cases phase
  · rcases j with ⟨i, s⟩ | ⟨i, s⟩
    · fin_cases s <;> simp [subperiodActivePhaseVertex, canonicalSubperiodAnchorVertex_phase,
        OpenArmSubperiodFreezeData.ActiveVertex]
    · simp [subperiodActivePhaseVertex, canonicalSubperiodMarkVertex_phase]
  · change ((D).ActiveVertex j ∧ (D).layout.vertexPhase j = (1 : Fin 3)) ↔
      ∃ i : Fin b.particles, j = .inr (i, 0)
    exact canonicalSubperiodActiveMiddleVertex_iff b r radius regularity clearance anchorCap visitorCap j
  · rcases j with ⟨i, s⟩ | ⟨i, s⟩
    · fin_cases s <;> simp [subperiodActivePhaseVertex, canonicalSubperiodAnchorVertex_phase,
        OpenArmSubperiodFreezeData.ActiveVertex]
    · simp [subperiodActivePhaseVertex, canonicalSubperiodMarkVertex_phase]

private theorem sampledVertex_subperiodActivePhaseVertex (phase : Fin 3) (p : Lift) (i : Fin b.particles) :
    (D).sampledLayout.vertex (canonicalSubperiodFreezeSample b p) (subperiodActivePhaseVertex b phase i) =
      canonicalSubperiodPhaseConfiguration b phase p i := by
  fin_cases phase <;> rfl

/-- Close-pair event on one actual configuration at a cut phase. -/
def subperiodConfigurationClosePair (A : Set (Torus b.side)) (s : ℝ) (x : Configuration b) : Prop :=
  ∃ i j : Fin b.particles, i ≠ j ∧ x i ∈ A ∧ x j ∈ A ∧ torusDistance b.side (x i) (x j) ≤ s

theorem measurableSet_subperiodConfigurationClosePair {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (s : ℝ) : MeasurableSet {p | subperiodConfigurationClosePair b A s p} := by
  have hConst : Measurable (ContinuousMap.const Time : Configuration b → ConfigurationPath b.particles b.side) :=
    ContinuousMap.continuous_const'.measurable
  exact hConst (measurableSet_canonicalPhaseClosePair b 0 hA s)

theorem subperiodConfigurationClosePair_relabel (A : Set (Torus b.side)) (s : ℝ)
    (π : Equiv.Perm (Fin b.particles)) (x : Configuration b) :
    subperiodConfigurationClosePair b A s (relabelConfiguration b π x) ↔ subperiodConfigurationClosePair b A s x := by
  constructor
  · rintro ⟨i, j, hn, hi, hj, h⟩
    exact ⟨π i, π j, fun he ↦ hn (π.injective he),
      by simpa only [relabelConfiguration_apply] using hi,
      by simpa only [relabelConfiguration_apply] using hj,
      by simpa only [relabelConfiguration_apply] using h⟩
  · rintro ⟨i, j, hn, hi, hj, h⟩
    refine ⟨π.symm i, π.symm j, fun he ↦ hn (π.symm.injective he), ?_, ?_, ?_⟩
    · simpa only [relabelConfiguration_apply, Equiv.apply_symm_apply] using hi
    · simpa only [relabelConfiguration_apply, Equiv.apply_symm_apply] using hj
    · simpa only [relabelConfiguration_apply, Equiv.apply_symm_apply] using h

/-- The physical freezer test is exactly the open-ball close-pair event
in the labelled configuration at its chosen active cut. -/
theorem canonicalSubperiodSiteCloseFailure_iff {m : ℕ} (phase : Fin 3) (site : Child m) (p : Lift) :
    close phase site p ↔ subperiodConfigurationClosePair b
      {x | torusDistance b.side (torusMeshCenter b.side site) x < 200 * radius} clearance
      (canonicalSubperiodPhaseConfiguration b phase p) := by
  let position := (D).sampledLayout.vertex (canonicalSubperiodFreezeSample b p)
  let V := subperiodActivePhaseVertex b phase
  have hpos (i : Fin b.particles) : position (V i) = canonicalSubperiodPhaseConfiguration b phase p i :=
    sampledVertex_subperiodActivePhaseVertex b r radius regularity clearance anchorCap visitorCap phase p i
  constructor
  · rintro ⟨i, j, hai, haj, hn, hpi, hpj, hi, hj, h⟩
    obtain ⟨i', rfl⟩ := (activeVertex_has_phaseLabel_iff b r radius regularity clearance anchorCap visitorCap phase i).1 ⟨hai, hpi⟩
    obtain ⟨j', rfl⟩ := (activeVertex_has_phaseLabel_iff b r radius regularity clearance anchorCap visitorCap phase j).1 ⟨haj, hpj⟩
    refine ⟨i', j', fun he ↦ hn (congrArg V he), ?_, ?_, ?_⟩
    · exact (hpos i') ▸ hi
    · exact (hpos j') ▸ hj
    · simpa only [← hpos] using h
  · rintro ⟨i, j, hn, hi, hj, h⟩
    obtain ⟨hai, hpi⟩ := (activeVertex_has_phaseLabel_iff b r radius regularity clearance anchorCap visitorCap phase (V i)).2 ⟨i, rfl⟩
    obtain ⟨haj, hpj⟩ := (activeVertex_has_phaseLabel_iff b r radius regularity clearance anchorCap visitorCap phase (V j)).2 ⟨j, rfl⟩
    refine ⟨V i, V j, hai, haj, fun he ↦ hn (subperiodActivePhaseVertex_injective b phase he), hpi, hpj, ?_, ?_, ?_⟩
    · change torusDistance b.side (torusMeshCenter b.side site) (position (V i)) < 200 * radius
      rw [hpos]
      exact hi
    · change torusDistance b.side (torusMeshCenter b.side site) (position (V j)) < 200 * radius
      rw [hpos]
      exact hj
    · change torusDistance b.side (position (V i)) (position (V j)) ≤ clearance
      rw [hpos, hpos]
      exact h

/-- On any finite mesh list the joint physical close event is bounded by
the same closed-ball event on the canonical half-path law. -/
theorem measure_canonicalSubperiodLiftedMeasure_closeFailure_le_halfPath
    (v : Interaction) (T : Temperature) {l : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ht : l + r = T.val⁻¹ / 2) {m : ℕ} (S : Finset (Child m)) (phase : Fin 3) :
    canonicalSubperiodLiftedMeasure b v T l hr {p | ∀ i ∈ S, close phase i p} ≤
      canonicalHalfPathMeasure b v T {ω | ∀ i ∈ S, canonicalPhaseClosePair b (canonicalSubperiodPhaseTime hl hr phase)
        (deletionTorusExclusionBall b.side (torusMeshCenter b.side i) (200 * radius)) clearance ω} := by
  let A (i : Child m) := deletionTorusExclusionBall b.side (torusMeshCenter b.side i) (200 * radius)
  let U : Set (Configuration b) := {x | ∀ i ∈ S, subperiodConfigurationClosePair b (A i) clearance x}
  have hU : MeasurableSet U := by
    simp only [U, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurableSet_subperiodConfigurationClosePair b
      (measurableSet_deletionTorusExclusionBall b.side (torusMeshCenter b.side i) (200 * radius)) clearance
  have hRel (π : Equiv.Perm (Fin b.particles)) (x : Configuration b) :
      relabelConfiguration b π x ∈ U ↔ x ∈ U := by
    simp only [U, mem_ofPred_eq, subperiodConfigurationClosePair_relabel]
  refine (measure_mono ?_).trans_eq
    (measure_canonicalSubperiodLiftedMeasure_phaseConfiguration b v T hl hr ht phase U hU hRel)
  intro p hp i hi
  obtain ⟨j, k, hn, hj, hk, hd⟩ :=
    (canonicalSubperiodSiteCloseFailure_iff b r radius regularity clearance anchorCap visitorCap phase i p).1 (hp i hi)
  exact ⟨j, k, hn, (show _ < 200 * radius from hj).le, (show _ < 200 * radius from hk).le, hd⟩

/-- A bound uniform over the volume and the list of simultaneous physical
close failures in the dilute hard-sphere model, at the chosen temperature. -/
theorem exists_uniform_canonicalSubperiodHardSphere_closeFailure_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D₀ : ℝ} (hD : 0 < D₀)
    (hDilute : 8 * D₀ * (20 * a.val) ^ 3 ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D₀ * b.volume → ∀ {l r : ℝ} (_hl : 0 < l) (hr : 0 < r),
      l + r = T.val⁻¹ / 2 → ∀ (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ) {m : ℕ},
      0 < m → ∀ (S : Finset (Child m)) (q : ℕ), 0 ≤ radius → 0 ≤ clearance →
      400 * radius < (q : ℝ) * torusMeshWidth b.side m →
      let c := (ENNReal.ofReal C) ^ 2 * ENNReal.ofReal (4 * Real.pi * (200 * radius) ^ 3) *
        ENNReal.ofReal (4 * Real.pi * clearance ^ 3)
      c ≤ 1 → ∀ phase,
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
        {p | ∀ i ∈ S, canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap
          phase i p} ≤ c ^ (S.card ⌈/⌉ (2 * q + 1) ^ 3) := by
  obtain ⟨C, hC, hClose⟩ := exists_uniform_canonicalMarkedHardSphere_meshBallClosePairs_le a T hD hDilute
  refine ⟨C, hC, ?_⟩
  intro b hSide hL hN l r hl hr ht radius regularity clearance anchorCap visitorCap m hm S q hR hs hRadius c hc phase
  let v := Interaction.hardSphere a
  let α : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  let u := canonicalSubperiodPhaseTime hl hr phase
  let A (i : Child m) := deletionTorusExclusionBall b.side (torusMeshCenter b.side i) (200 * radius)
  let E : Set (ConfigurationPath b.particles b.side) := {ω | ∀ i ∈ S, canonicalPhaseClosePair b u (A i) clearance ω}
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurableSet_canonicalPhaseClosePair b u
      (measurableSet_deletionTorusExclusionBall b.side (torusMeshCenter b.side i) _) clearance
  have hHome (i : Child m) : torusMeshCenter b.side i ∈ torusMeshCell b.side i :=
    sparseMeshCenter_mem b.side hm i
  refine (measure_canonicalSubperiodLiftedMeasure_closeFailure_le_halfPath b r radius regularity clearance anchorCap
    visitorCap v T hl hr ht S phase).trans ?_
  change canonicalHalfPathMeasure b v T E ≤ _
  rw [← map_canonicalMarkedLoopMeasure_firstHalf b v T α, Measure.map_apply (measurable_canonicalMarkedFirstHalf b T) hE]
  exact hClose b hSide hL hN α u hm S (torusMeshCenter b.side) (fun i _ ↦ hHome i) q
    (show 0 ≤ 200 * radius from by positivity) hs (by linarith only [hRadius]) hc

local notation "packing" => (((2 * 401 + 1) ^ 3 : ℕ))

/-- Express the joint close-test bound in the natural witness coordinates
used by the route. It applies to any fine-site list, so also to the balanced
lists. The clearance threshold is uniform over the mesh, its depth and the
list as long as the fine radius has a fixed bound. -/
theorem exists_canonicalSubperiodHardSphere_closeFailure_le_pow
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D₀ : ℝ} (hD : 0 < D₀)
    (hDilute : 8 * D₀ * (20 * a.val) ^ 3 ≤ 1) (R : ℝ)
    {p : ℝ≥0∞} (hp₀ : 0 < p) (hp : p ≤ 1) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D₀ * b.volume → ∀ {l r : ℝ} (_hl : 0 < l) (hr : 0 < r),
      l + r = T.val⁻¹ / 2 → ∀ {m : ℕ}, 0 < m → ∀ (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ),
      radius = torusMeshWidth b.side m → radius ≤ R → 0 ≤ clearance → clearance ≤ s₀ →
      ∀ (V : Finset GoodSiteWitness.Position) (phase : Fin 3),
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr {x | ∀ w ∈ V,
        subperiodFineSiteTest (m := m) (canonicalSubperiodSiteCloseFailure b r radius regularity clearance
          anchorCap visitorCap phase) x w} ≤ p ^ V.card := by
  obtain ⟨C, _, hMesh⟩ := exists_uniform_canonicalSubperiodHardSphere_closeFailure_le a T hD hDilute
  let B := (ENNReal.ofReal C) ^ 2 * ENNReal.ofReal (4 * Real.pi * (200 * R) ^ 3)
  let f (s : ℝ) := B * ENNReal.ofReal (4 * Real.pi * s ^ 3)
  have hB : B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hf : ContinuousAt f 0 := ((ENNReal.continuous_const_mul hB).comp
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 3)))).continuousAt
  have hf₀ : f 0 = 0 := by simp [f]
  have hP : 0 < p ^ packing := ENNReal.pow_pos hp₀ _
  have hSmall : ∀ᶠ s : ℝ in 𝓝 0, f s < p ^ packing := by
    have h₀ := hf.tendsto
    rw [hf₀] at h₀
    exact h₀.eventually (gt_mem_nhds hP)
  obtain ⟨ε, hε, hδ⟩ := Metric.eventually_nhds_iff.mp hSmall
  refine ⟨ε / 2, by positivity, ?_⟩
  intro b haSide hL hN l r hl hr ht m hm radius regularity clearance anchorCap visitorCap hMeshWidth hRR hs hs₀ V phase
  let c := (ENNReal.ofReal C) ^ 2 * ENNReal.ofReal (4 * Real.pi * (200 * radius) ^ 3) *
    ENNReal.ofReal (4 * Real.pi * clearance ^ 3)
  have hWidth : 0 < torusMeshWidth b.side m := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hRadius : 0 ≤ radius := by rw [hMeshWidth]; exact hWidth.le
  have hc : c ≤ p ^ packing := by
    have hRad : 4 * Real.pi * (200 * radius) ^ 3 ≤ 4 * Real.pi * (200 * R) ^ 3 := by
      gcongr
    have hsmall : f clearance < p ^ packing := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs]
      linarith)
    exact (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hRad)) le_rfl).trans hsmall.le
  have hc₁ : c ≤ 1 := hc.trans (pow_le_one₀ zero_le hp)
  let test := canonicalSubperiodSiteCloseFailure b r radius regularity clearance anchorCap visitorCap (m := m) phase
  by_cases hValid : ∀ w ∈ V, ∀ j, w j < m
  · let emb : V ↪ Child m := ⟨fun w j ↦ ⟨w.val j, hValid w.val w.property j⟩,
      fun w w' h ↦ Subtype.ext (funext (fun j ↦ congrArg (fun x : Child m ↦ (x j).val) h))⟩
    let S := (Finset.univ : Finset V).map emb
    have hCard : S.card = V.card := by simp [S]
    have hGeom : 400 * radius < (401 : ℝ) * torusMeshWidth b.side m := by
      rw [hMeshWidth]
      exact mul_lt_mul_of_pos_right (by norm_num) hWidth
    have hSub : {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) test x w} ⊆ {x | ∀ i ∈ S, test i x} := by
      intro x hx i hi
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hi
      exact (subperiodFineSiteTest_of_site test x (emb w)).mp (hx w.val w.property)
    have hExponent : V.card ≤ packing * (V.card ⌈/⌉ packing) :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < packing)).mp le_rfl
    calc
      _ ≤ canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr {x | ∀ i ∈ S, test i x} := measure_mono hSub
      _ ≤ c ^ (S.card ⌈/⌉ packing) := hMesh b haSide hL hN hl hr ht radius regularity clearance
        anchorCap visitorCap hm S 401 hRadius hs hGeom hc₁ phase
      _ ≤ p ^ V.card := by
        rw [hCard]
        refine (pow_le_pow_left' hc _).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_right_of_le_one' hp hExponent
  · have hEmpty : {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) test x w} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hValid ?_
      exact fun w hw ↦ (hx w hw).choose
    rw [hEmpty, measure_empty]
    exact zero_le

end
end BoseEinstein
