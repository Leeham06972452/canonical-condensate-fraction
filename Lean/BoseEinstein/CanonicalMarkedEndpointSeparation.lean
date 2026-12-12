import BoseEinstein.CanonicalClosedTwoCutLaw
import BoseEinstein.CanonicalCloseChainMesh
import BoseEinstein.DeletionTransportTorusExclusions
import BoseEinstein.HardSphereFactorialDomination
import BoseEinstein.PinnedBridgeProduct

/-! # Joint separation failures of actual marked canonical paths -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private uncurryPi_preserving from BoseEinstein.PinnedBridgeProduct

noncomputable section

/-- The first canonical half path, read from the physical loop and its
independent marking variables. -/
def canonicalMarkedFirstHalf (b : Box) (T : Temperature) (p : CanonicalLoopSample b × (Fin b.particles → Bool)) :
    ConfigurationPath b.particles b.side :=
  bridgeTrajectory b (T.val⁻¹ / 2) (branchToBridgeSample b (firstBranch b p.1))

theorem measurable_canonicalMarkedFirstHalf (b : Box) (T : Temperature) :
    Measurable (canonicalMarkedFirstHalf b T) :=
  (continuous_bridgeTrajectory b _).measurable.comp
    ((measurable_branchToBridgeSample b).comp ((measurable_firstBranch b).comp measurable_fst))

/-- The independent marks do not change the physical half-path marginal. -/
theorem map_canonicalMarkedLoopMeasure_firstHalf (b : Box) (v : Interaction) (T : Temperature)
    (α : Icc (0 : ℝ) 1) :
    (canonicalMarkedLoopMeasure b v T α).map (canonicalMarkedFirstHalf b T) = canonicalHalfPathMeasure b v T := by
  let g := branchToBridgeSample b ∘ firstBranch b
  let h := bridgeTrajectory b (T.val⁻¹ / 2)
  have hg : Measurable g := (measurable_branchToBridgeSample b).comp (measurable_firstBranch b)
  have hh : Measurable h := (continuous_bridgeTrajectory b _).measurable
  have : IsProbabilityMeasure (MarkedSegment.markLaw α : Measure (Fin b.particles → Bool)) := by
    unfold MarkedSegment.markLaw
    infer_instance
  change ((canonicalLoopMeasure b v T).prod (MarkedSegment.markLaw α)).map (h ∘ g ∘ Prod.fst) =
    ((canonicalLoopMeasure b v T).map g).map h
  rw [← Measure.map_map hh (hg.comp measurable_fst), ← Measure.map_map hg measurable_fst, Measure.map_fst_prod]
  rw [measure_univ, one_smul]

/-- The separation test fails at this phase when two distinct labels in
the test region have distance at most the stated clearance. -/
def canonicalPhaseClosePair (b : Box) (u : Time) (A : Set (Torus b.side)) (s : ℝ)
    (ω : ConfigurationPath b.particles b.side) : Prop :=
  ∃ i j : Fin b.particles, i ≠ j ∧ ω u i ∈ A ∧ ω u j ∈ A ∧ torusDistance b.side (ω u i) (ω u j) ≤ s

private theorem measurableSet_phasePairProd (L : SideLength) {A : Set (Torus L)} (hA : MeasurableSet A)
    (s : ℝ) : MeasurableSet {p : Torus L × Torus L | p.1 ∈ A ∧ torusDistance L p.1 p.2 ≤ s} := by
  simp only [Set.ofPred_and]
  exact (measurable_fst hA).inter (measurableSet_le (continuous_torusDistance L).measurable measurable_const)

theorem measurableSet_canonicalPhaseClosePair (b : Box) (u : Time) {A : Set (Torus b.side)}
    (hA : MeasurableSet A) (s : ℝ) : MeasurableSet {ω | canonicalPhaseClosePair b u A s ω} := by
  have hPos (i : Fin b.particles) : Measurable (fun ω : ConfigurationPath b.particles b.side ↦ ω u i) :=
    (measurable_pi_apply i).comp (continuous_eval_const u).measurable
  have hEvent (i j : Fin b.particles) : MeasurableSet {ω : ConfigurationPath b.particles b.side |
      i ≠ j ∧ ω u i ∈ A ∧ ω u j ∈ A ∧ torusDistance b.side (ω u i) (ω u j) ≤ s} := by
    let E : Set (Torus b.side × Torus b.side) :=
      {p | (p.1 ∈ A ∧ torusDistance b.side p.1 p.2 ≤ s) ∧ p.2 ∈ A}
    have hE : MeasurableSet E := (measurableSet_phasePairProd b.side hA s).inter (measurable_snd hA)
    let f := fun ω : ConfigurationPath b.particles b.side ↦ (ω u i, ω u j)
    have hF : Measurable f := (hPos i).prodMk (hPos j)
    have hPull : {ω : ConfigurationPath b.particles b.side |
        i ≠ j ∧ ω u i ∈ A ∧ ω u j ∈ A ∧ torusDistance b.side (ω u i) (ω u j) ≤ s} =
        {ω | i ≠ j} ∩ f ⁻¹' E := by
      ext ω
      exact ⟨fun h ↦ ⟨h.1, ⟨h.2.1, h.2.2.2⟩, h.2.2.1⟩,
        fun h ↦ ⟨h.1, h.2.1.1, h.2.2, h.2.1.2⟩⟩
    rw [hPull]
    exact (MeasurableSet.const _).inter (hF hE)
  simp only [canonicalPhaseClosePair, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ hEvent i j

private def phasePairRegion (L : SideLength) (A : Set (Torus L)) (s : ℝ) : Set (Fin 2 → Torus L) :=
  {p | p 0 ∈ A ∧ torusDistance L (p 0) (p 1) ≤ s}

private theorem measurableSet_phasePairRegion (L : SideLength) {A : Set (Torus L)} (hA : MeasurableSet A) (s : ℝ) :
    MeasurableSet (phasePairRegion L A s) := by
  have h₀ : Measurable (fun p : Fin 2 → Torus L ↦ p 0) := measurable_pi_apply 0
  have h₁ : Measurable (fun p : Fin 2 → Torus L ↦ p 1) := measurable_pi_apply 1
  exact (h₀.prodMk h₁) (measurableSet_phasePairProd L hA s)

set_option maxHeartbeats 1200000 in
private theorem volume_phasePairRegion_le (L : SideLength) {A : Set (Torus L)} (hA : MeasurableSet A)
    {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin 2 ↦ (volume : Measure (Torus L))) (phasePairRegion L A s) ≤
      (volume : Measure (Torus L)) A * ENNReal.ofReal (4 * Real.pi * s ^ 3) := by
  let μ := (volume : Measure (Torus L))
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (1 + 1) ↦ Torus L) 0
  let e₁ := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ Torus L)
  have h₀ : MeasurePreserving e₀ (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (1 + 1) ↦ μ) 0
  have h₁ : MeasurePreserving e₁ (Measure.pi fun _ : Fin 1 ↦ μ) μ :=
    measurePreserving_piUnique (fun _ : Fin 1 ↦ μ)
  let e := fun p ↦ ((e₀ p).1, e₁ (e₀ p).2)
  have hMap : MeasurePreserving e (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod μ) :=
    ((MeasurePreserving.id μ).prod h₁).comp h₀
  let E : Set (Torus L × Torus L) := {p | p.1 ∈ A ∧ torusDistance L p.1 p.2 ≤ s}
  have hE : MeasurableSet E := measurableSet_phasePairProd L hA s
  have hPre : e ⁻¹' E = phasePairRegion L A s := rfl
  rw [← hPre, hMap.measure_preimage hE.nullMeasurableSet, Measure.prod_apply hE]
  let C := ENNReal.ofReal (4 * Real.pi * s ^ 3)
  have hSection (x : Torus L) : μ (Prod.mk x ⁻¹' E) ≤ A.indicator (fun _ ↦ C) x := by
    by_cases hx : x ∈ A
    · have hEq : Prod.mk x ⁻¹' E = deletionTorusExclusionBall L x s := by
        ext p
        simp [E, hx, deletionTorusExclusionBall]
      rw [hEq, indicator_of_mem hx]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (volume_deletionTorusExclusionBall_le L x hs)
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' E = ∅ from by ext p; simp [E, hx], measure_empty]
  refine (lintegral_mono hSection).trans_eq ?_
  rw [lintegral_indicator_const hA, mul_comm]

private def phasePairIndex (I : Type*) [Fintype I] : I × Fin 2 ≃ Fin (Fintype.card I * 2) :=
  ((Fintype.equivFin I).prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

private def readPhasePairs (L : SideLength) (I : Type*) [Fintype I]
    (p : Configuration ⟨Fintype.card I * 2, L⟩) : I → Fin 2 → Torus L :=
  fun i d ↦ p (phasePairIndex I (i, d))

private theorem measurePreserving_readPhasePairs (L : SideLength) (I : Type*) [Fintype I] :
    MeasurePreserving (readPhasePairs L I) volume
      (Measure.pi fun _ : I ↦ Measure.pi fun _ : Fin 2 ↦ (volume : Measure (Torus L))) := by
  let μ := (volume : Measure (Torus L))
  let c := MeasurableEquiv.curry I (Fin 2) (Torus L)
  have h := (uncurryPi_preserving (I := I) (J := Fin 2) μ).symm c.symm
  have hMap := h.comp (measurePreserving_piCongrLeft (fun _ : I × Fin 2 ↦ μ) (phasePairIndex I).symm)
  convert hMap using 1
  funext p i d
  simp only [readPhasePairs, MeasurableEquiv.symm_symm, Function.comp_apply, c,
    MeasurableEquiv.coe_curry, Function.curry]
  simpa only [Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ Torus L) (phasePairIndex I).symm p
      (phasePairIndex I (i, d))).symm

/-- A pair must be chosen for each disjoint failed region. The choices
are jointly distinct labels, so a single factorial estimate applies. -/
theorem canonicalHalfPath_allPhaseClosePairs_le_of_factorial (b : Box) (v : Interaction) (T : Temperature)
    {I : Type*} [Fintype I] (A : I → Set (Torus b.side)) (hA : ∀ i, MeasurableSet (A i))
    (hDisjoint : Pairwise (fun i j ↦ Disjoint (A i) (A j))) (u : Time) {s : ℝ} (hs : 0 ≤ s) (C : ℝ≥0∞)
    (hFactor : canonicalHalfFactorialPathMeasure b v T (Fintype.card I * 2) ≤
      C ^ (Fintype.card I * 2) • freePathLaw (Fintype.card I * 2) b.side (T.val⁻¹ / 2)) :
    canonicalHalfPathMeasure b v T {ω | ∀ i, canonicalPhaseClosePair b u (A i) s ω} ≤
      ∏ i, C ^ 2 * (volume : Measure (Torus b.side)) (A i) * ENNReal.ofReal (4 * Real.pi * s ^ 3) := by
  let k := Fintype.card I * 2
  let E := (univ : Set I).pi (fun i ↦ phasePairRegion b.side (A i) s)
  let R (η : ConfigurationPath k b.side) := readPhasePairs b.side I (η u)
  let B := R ⁻¹' E
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun i ↦ measurableSet_phasePairRegion b.side (hA i) s
  have hR : MeasurePreserving R (freePathLaw k b.side (T.val⁻¹ / 2))
      (Measure.pi fun _ : I ↦ Measure.pi fun _ : Fin 2 ↦ (volume : Measure (Torus b.side))) :=
    (measurePreserving_readPhasePairs b.side I).comp (freePathLaw_marginal k b.side (T.val⁻¹ / 2) u)
  have hB : MeasurableSet B := hR.measurable hE
  have hSub : {ω | ∀ i, canonicalPhaseClosePair b u (A i) s ω} ⊆
      ⋃ e : Fin k ↪ Fin b.particles, restrictConfigurationPath b e ⁻¹' B := by
    intro ω hω
    change ∀ i, ∃ j j' : Fin b.particles, j ≠ j' ∧ ω u j ∈ A i ∧ ω u j' ∈ A i ∧
      torusDistance b.side (ω u j) (ω u j') ≤ s at hω
    choose left right hDiff hLeft hRight hDist using hω
    let f (p : I × Fin 2) := if p.2 = 0 then left p.1 else right p.1
    have hMem (p : I × Fin 2) : ω u (f p) ∈ A p.1 := by
      by_cases hd : p.2 = 0
      · simpa only [f, hd, ite_true] using hLeft p.1
      · simpa only [f, hd, ite_false] using hRight p.1
    have hInj : Function.Injective f := by
      rintro ⟨i, d⟩ ⟨j, d'⟩ he
      have hij : i = j := by
        by_contra hn
        exact Set.disjoint_left.mp (hDisjoint hn) (hMem (i, d)) (he.symm ▸ hMem (j, d'))
      subst j
      congr 1
      fin_cases d <;> fin_cases d' <;> simp_all [f]
      exact (hDiff i) he.symm
    let e : Fin k ↪ Fin b.particles := ⟨f ∘ (phasePairIndex I).symm, hInj.comp (phasePairIndex I).symm.injective⟩
    refine mem_iUnion.mpr ⟨e, ?_⟩
    apply mem_univ_pi.mpr
    intro i
    have hRead (d : Fin 2) : R (restrictConfigurationPath b e ω) i d = ω u (f (i, d)) := by
      change ((restrictConfigurationPath b e ω) u) (phasePairIndex I (i, d)) = _
      simp [restrictConfigurationPath_apply, restrictConfiguration, e]
    change (R (restrictConfigurationPath b e ω) i 0 ∈ A i) ∧ _
    rw [hRead, hRead]
    exact ⟨hLeft i, hDist i⟩
  calc
    _ ≤ canonicalHalfPathMeasure b v T (⋃ e : Fin k ↪ Fin b.particles, restrictConfigurationPath b e ⁻¹' B) :=
      measure_mono hSub
    _ ≤ canonicalHalfFactorialPathMeasure b v T k B := measure_canonicalHalfPath_orderedEvent_le b v T k hB
    _ ≤ (C ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) B := hFactor _
    _ = C ^ k * ∏ i, (Measure.pi fun _ : Fin 2 ↦ (volume : Measure (Torus b.side))) (phasePairRegion b.side (A i) s) := by
      rw [Measure.smul_apply, smul_eq_mul, show B = R ⁻¹' E from rfl,
        hR.measure_preimage hE.nullMeasurableSet, Measure.pi_pi]
    _ ≤ _ := by
      rw [show k = 2 * Fintype.card I by simp [k, mul_comm], pow_mul, ← Finset.card_univ,
        ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun i _ ↦ by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (volume_phasePairRegion_le b.side (hA i) hs)

/-- Joint failure at one physical phase, under the full marked loop law. -/
theorem canonicalMarkedLoop_allPhaseClosePairs_le_of_factorial (b : Box) (v : Interaction)
    (T : Temperature) (α : Icc (0 : ℝ) 1) {I : Type*} [Fintype I]
    (A : I → Set (Torus b.side)) (hA : ∀ i, MeasurableSet (A i))
    (hDisjoint : Pairwise (fun i j ↦ Disjoint (A i) (A j))) (u : Time) {s : ℝ} (hs : 0 ≤ s) (C : ℝ≥0∞)
    (hFactor : canonicalHalfFactorialPathMeasure b v T (Fintype.card I * 2) ≤
      C ^ (Fintype.card I * 2) • freePathLaw (Fintype.card I * 2) b.side (T.val⁻¹ / 2)) :
    canonicalMarkedLoopMeasure b v T α
      {p | ∀ i, canonicalPhaseClosePair b u (A i) s (canonicalMarkedFirstHalf b T p)} ≤
      ∏ i, C ^ 2 * (volume : Measure (Torus b.side)) (A i) * ENNReal.ofReal (4 * Real.pi * s ^ 3) := by
  let E : Set (ConfigurationPath b.particles b.side) := {ω | ∀ i, canonicalPhaseClosePair b u (A i) s ω}
  have hE : MeasurableSet E := by
    unfold E
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i ↦ measurableSet_canonicalPhaseClosePair b u (hA i) s)
  change canonicalMarkedLoopMeasure b v T α ((canonicalMarkedFirstHalf b T) ⁻¹' E) ≤ _
  rw [← Measure.map_apply (measurable_canonicalMarkedFirstHalf b T) hE, map_canonicalMarkedLoopMeasure_firstHalf]
  exact canonicalHalfPath_allPhaseClosePairs_le_of_factorial b v T A hA hDisjoint u hs C hFactor

/-- At fixed temperature and below the dilute density bound, the probability
that every disjoint test ball contains a close pair is bounded by a product
of cubic clearance factors, uniformly in the volume and mark parameter. -/
theorem exists_uniform_canonicalMarkedHardSphere_ballClosePairs_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D : ℝ}
    (hD : 0 < D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box), 20 * a.val ≤ b.side.val → 1 ≤ b.side.val →
      (b.particles : ℝ) ≤ D * b.volume → ∀ (α : Icc (0 : ℝ) 1) (u : Time)
      {I : Type} [Fintype I] (center : I → Torus b.side) {R s : ℝ}, 0 ≤ R → 0 ≤ s →
      Pairwise (fun i j ↦ 2 * R < torusDistance b.side (center i) (center j)) →
      canonicalMarkedLoopMeasure b (.hardSphere a) T α
        {p | ∀ i, canonicalPhaseClosePair b u (deletionTorusExclusionBall b.side (center i) R) s
          (canonicalMarkedFirstHalf b T p)} ≤
        ((ENNReal.ofReal C) ^ 2 * ENNReal.ofReal (4 * Real.pi * R ^ 3) *
          ENNReal.ofReal (4 * Real.pi * s ^ 3)) ^ Fintype.card I := by
  obtain ⟨C, hC, hFactor⟩ := exists_uniform_hardSphereHalfFactorialDomination a T hD hDilute
  refine ⟨C, hC, fun b hSide hL hN α u I _ center R s hR hs hCenter ↦ ?_⟩
  let A := fun i ↦ deletionTorusExclusionBall b.side (center i) R
  have hA (i : I) : MeasurableSet (A i) := measurableSet_deletionTorusExclusionBall b.side (center i) R
  have hDisjoint : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    have hx' : torusDistance b.side (center i) x ≤ R := hx
    have hy' : torusDistance b.side x (center j) ≤ R := by
      rw [torusDistance_comm]
      exact hy
    have hTri := torusDistance_triangle b.side (center i) x (center j)
    exact (hCenter hij).not_ge (by linarith)
  refine (canonicalMarkedLoop_allPhaseClosePairs_le_of_factorial b (.hardSphere a) T α A hA hDisjoint u hs
    (ENNReal.ofReal C) (hFactor b hSide hL hN _)).trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod fun i _ ↦ mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (volume_deletionTorusExclusionBall_le b.side (center i) hR)

end
end BoseEinstein
