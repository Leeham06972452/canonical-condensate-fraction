import BoseEinstein.ExchangeFillingTiltedShortCycles
import BoseEinstein.CanonicalTerminalShortCycleAcceptance
import BoseEinstein.CanonicalLongOccupationTerminalCount

/-! Local finite-length cycle insertion in the actual repulsively tilted bath. -/

namespace BoseEinstein

open Classical MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private restrict_loopBranchPath_bath from BoseEinstein.LongProbePartitionRatioProbeField
open private splitLoopPathSample_root_inr sum_ite_subtype from BoseEinstein.CanonicalTerminalDistinctCycleKernels
open private lintegral_exchangeFilling_staticFieldLoopMeasure_indicator ofReal_terminalCount_rootedCycleLength
  from BoseEinstein.ExchangeFillingTiltedShortCycles

noncomputable section

private theorem branchProbeOccupation_add_removed_le (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    (ω : ConfigurationPath b.particles b.side) :
    (∑ i, branchProbeOccupation b D ω i) ≤
      (∑ i, branchProbeOccupation (b.withParticles m) D
        (restrictConfigurationPath b (bathLabelEmbedding e) ω) i) + k := by
  let F := branchProbeOccupation b D ω
  change (∑ i, F i) ≤ (∑ i : Fin m, F (e (.inl i))) + k
  rw [← e.sum_comp F, Fintype.sum_sum_type]
  refine add_le_add le_rfl ?_
  exact (Finset.sum_le_sum (fun (i : Fin k) _ ↦ branchProbeOccupation_le_one b hD ω (e (.inr i)))).trans_eq
    (by simp)

/-- The field action of an inserted block costs at most its full duration.
The bath contribution retains the same field and inherited closing permutation. -/
theorem warmQuarter_pathFieldWeight_ge_bath_mul (b : Box) {t strength : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ strength) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i)))
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (p : LoopPathSample b) :
    ENNReal.ofReal (Real.exp (-strength * (2 * t * k))) *
      longProbe_pathFieldWeight (b.withParticles m) t strength τ D (splitLoopPathSample b e p).1 ≤
        longProbe_pathFieldWeight b t strength σ D p := by
  let a := bathLabelEmbedding e
  let B := b.withParticles m
  let E := splitLoopPathSample b e
  let P : LabelledEndpoints b := (p.1.1, relabelConfiguration b σ p.1.2)
  have hFirst : restrictConfigurationPath b a (firstOccupationBranch b t p) =
      firstOccupationBranch B t (E p).1 := restrict_loopBranchPath_bath b t e p.1 p.2.1
  have hEndpoints : (splitLoopEndpoints b e P).1 = ((E p).1.1.1, relabelConfiguration B τ (E p).1.1.2) := by
    change (splitLoopEndpoints b e P).1 =
      ((splitLoopEndpoints b e p.1).1.1, relabelConfiguration B τ (splitLoopEndpoints b e p.1).1.2)
    simp only [splitLoopEndpoints_fst, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b (fun i ↦ e (.inl i)) σ τ hb]
  have hSecond : restrictConfigurationPath b a (secondOccupationBranch b t σ p) =
      secondOccupationBranch B t τ (E p).1 := by
    change restrictConfigurationPath b a (loopBranchPath b t P p.2.2) =
      loopBranchPath B t ((E p).1.1.1, relabelConfiguration B τ (E p).1.1.2) (splitLoopBranch b e p.2.2).1
    rw [← hEndpoints]
    exact restrict_loopBranchPath_bath b t e P p.2.2
  have hOccupation : shortCycleOccupationTime b t σ D p ≤
      shortCycleOccupationTime B t τ D (E p).1 + 2 * t * k := by
    unfold shortCycleOccupationTime
    have h₁ := branchProbeOccupation_add_removed_le b e hD (firstOccupationBranch b t p)
    have h₂ := branchProbeOccupation_add_removed_le b e hD (secondOccupationBranch b t σ p)
    rw [hFirst] at h₁
    rw [hSecond] at h₂
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) ht]
  unfold longProbe_pathFieldWeight
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonpos_left hOccupation (neg_nonpos.mpr hs)
  linarith only [h]

private theorem prod_fieldWeight_apply (b : Box) (v : Interaction) (t strength : ℝ)
    (τ : Equiv.Perm (Fin b.particles)) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    {U : Set (LoopPathSample b × Ω)} (hU : MeasurableSet U) :
    (((fixedPermutationLoopMeasure b v t τ).withDensity (longProbe_pathFieldWeight b t strength τ D)).prod ν) U =
      ∫⁻ q in U, longProbe_pathFieldWeight b t strength τ D q.1
        ∂((fixedPermutationLoopMeasure b v t τ).prod ν) := by
  let P := fixedPermutationLoopMeasure b v t τ
  let W := longProbe_pathFieldWeight b t strength τ D
  have hW : Measurable W := measurable_longProbe_pathFieldWeight b t strength τ hD
  let _ := sfinite_loopPathReference b
  let _ : SFinite P := by unfold P fixedPermutationLoopMeasure; infer_instance
  have hProd : (P.withDensity W).prod ν = (P.prod ν).withDensity (W ∘ Prod.fst) := by
    have h := prod_withDensity (μ := P) (ν := ν) hW (measurable_const : Measurable (fun _ : Ω ↦ (1 : ℝ≥0∞)))
    simpa only [show (fun _ : Ω ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one, mul_one, Function.comp_def] using h
  rw [hProd, withDensity_apply _ hU]
  rfl

set_option maxHeartbeats 850000 in
private theorem warmQuarter_fixedPermutationInsertion_le (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {strength : ℝ} (hs : 0 ≤ strength)
    {m n : ℕ} (e : Fin m ⊕ Fin (n + 1) ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i)))
    (hc : ∀ i, σ (e (.inr i)) = e (.inr (finRotate (n + 1) i)))
    {D A : Set (Torus b.side)} (hD : MeasurableSet D)
    (d : ℝ≥0∞) (ν : Measure (LoopPathSample (b.withParticles (n + 1)))) [SFinite ν]
    (hν : d • ν ≤ freePermutationLoopMeasure (b.withParticles (n + 1)) t (finRotate (n + 1)))
    {U : Set (LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles (n + 1)))}
    (hU : MeasurableSet U)
    (hSep : ∀ q ∈ U, (splitLoopPathSample b e).symm q ∈ separatedLoopInsertion b v t σ (bathLabelEmbedding e))
    (hRoot : ∀ q ∈ U, closedCycleRootPosition (b.withParticles (n + 1)) 0 q.2 ∈ A) :
    ENNReal.ofReal (Real.exp (-strength * (2 * t * (n + 1 : ℕ)))) *
      (d * (((fixedPermutationLoopMeasure (b.withParticles m) v t τ).withDensity
        (longProbe_pathFieldWeight (b.withParticles m) t strength τ D)).prod ν) U) ≤
      ∫⁻ p, longProbe_pathFieldWeight b t strength σ D p *
        closedTerminalRootWeight b A (e (.inr 0)) p ∂fixedPermutationLoopMeasure b v t σ := by
  let B := b.withParticles m
  let C := b.withParticles (n + 1)
  let E := splitLoopPathSample b e
  let P := fixedPermutationLoopMeasure B v t τ
  let Q := freePermutationLoopMeasure C t (finRotate (n + 1))
  let M := fixedPermutationLoopMeasure b v t σ
  let W := longProbe_pathFieldWeight B t strength τ D
  let X := ENNReal.ofReal (Real.exp (-strength * (2 * t * (n + 1 : ℕ))))
  have hW : Measurable W := measurable_longProbe_pathFieldWeight B t strength τ hD
  let _ := sfinite_loopPathReference B
  let _ := sfinite_loopPathReference C
  let _ : SFinite P := by unfold P fixedPermutationLoopMeasure; infer_instance
  let _ : SFinite Q := by unfold Q freePermutationLoopMeasure; infer_instance
  have hEq : (P.prod Q).restrict U = (M.map E).restrict U := by
    ext s hs'
    rw [Measure.restrict_apply hs', Measure.restrict_apply hs', Measure.map_apply E.measurable (hs'.inter hU)]
    have hBack : E.symm ⁻¹' (E ⁻¹' (s ∩ U)) = s ∩ U := by simp
    have h := prod_freePermutationLoopMeasure_apply_eq_of_separated b v t e σ τ (finRotate (n + 1))
      hb hc (E.measurable (hs'.inter hU)) (S := E ⁻¹' (s ∩ U)) (fun p hp ↦ by
        have h := hSep (E p) hp.2
        change E.symm (E p) ∈ _ at h
        simpa only [E.symm_apply_apply] using h)
    rwa [hBack] at h
  change X * (d * ((P.withDensity W).prod ν) U) ≤ _
  calc
    _ = X * ((P.withDensity W).prod (d • ν)) U := by
      rw [Measure.prod_smul_right, Measure.smul_apply, smul_eq_mul]
    _ ≤ X * ((P.withDensity W).prod Q) U :=
      mul_le_mul' le_rfl (Measure.prod_mono le_rfl hν U)
    _ = X * ∫⁻ q in U, W q.1 ∂(M.map E) := by
      rw [prod_fieldWeight_apply B v t strength τ hD Q hU, hEq]
    _ = ∫⁻ p, (E ⁻¹' U).indicator (fun p ↦ X * W (E p).1) p ∂M := by
      have hWp : Measurable (fun q : LoopPathSample B × LoopPathSample C ↦ W q.1) := hW.comp measurable_fst
      rw [← lintegral_const_mul X hWp, ← lintegral_indicator hU,
        lintegral_map ((hWp.const_mul X).indicator hU) E.measurable]
      rfl
    _ ≤ _ := by
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ E ⁻¹' U
      · have hR : closedTerminalRootWeight b A (e (.inr 0)) p = 1 := by
          rw [← splitLoopPathSample_root_inr b e A 0 p, closedTerminalRootWeight]
          exact Set.indicator_of_mem (show (E p).2 ∈ closedCycleRootPosition C 0 ⁻¹' A from hRoot (E p) hp) _
        rw [Set.indicator_of_mem hp]
        change X * W (E p).1 ≤ longProbe_pathFieldWeight b t strength σ D p * closedTerminalRootWeight b A (e (.inr 0)) p
        rw [hR, mul_one]
        exact warmQuarter_pathFieldWeight_ge_bath_mul b ht hs e σ τ hb hD p
      · rw [Set.indicator_of_notMem hp]
        exact zero_le

/-- A proposed cycle has its root in the local observation region and
avoids all contacts involving an inserted leg. -/
def warmQuarterCycleInsertionEvent (b : Box) (v : Interaction) (T : Temperature)
    (A : Set (Torus b.side)) (n : ℕ) :
    Set (CanonicalLoopSample (b.withParticles (b.particles - (n + 1))) ×
      LoopPathSample (b.withParticles (n + 1))) :=
  separatedBathAndCycle b v (T.val⁻¹ / 2) (b.particles - (n + 1)) (n + 1) ∩
    (fun p ↦ closedCycleRootPosition (b.withParticles (n + 1)) 0 p.2) ⁻¹' A

theorem measurableSet_warmQuarterCycleInsertionEvent (b : Box) (v : Interaction) (T : Temperature)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (warmQuarterCycleInsertionEvent b v T A n) :=
  (measurableSet_separatedBathAndCycle b v (T.val⁻¹ / 2) (b.particles - (n + 1)) (n + 1)).inter
    (measurable_snd (measurable_closedCycleRootPosition (b.withParticles (n + 1)) 0 hA))

private theorem sum_rootedCycle_ge_bathFunctional {N : ℕ} (root : Fin N) (n : ℕ)
    (F : Equiv.Perm (Fin N) → ℝ≥0∞) (G : Equiv.Perm (Fin (N - (n + 1))) → ℝ≥0∞)
    (hF : ∀ (l : RootedTail root (n + 1)) (π : Equiv.Perm {i : Fin N // i ∉ root :: l.val}),
      G ((rootedTailBathIndexEquiv l).symm.permCongr π) ≤ F (rootedCycleCombine ⟨l.val, l.property.1, π⟩)) :
    ((N - 1).descFactorial n : ℝ≥0∞) * (∑ τ, G τ) ≤
      ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ root = n + 1}, F σ.val := by
  let L := RootedTail root (n + 1)
  let P (l : L) := Equiv.Perm {i : Fin N // i ∉ root :: l.val}
  let e := rootedPermutationTailEquiv root (Nat.zero_lt_succ n)
  calc
    _ = ∑ _l : L, ∑ τ, G τ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_rootedTail, Nat.add_sub_cancel]
    _ = ∑ l : L, ∑ π : P l, G ((rootedTailBathIndexEquiv l).symm.permCongr π) :=
      Finset.sum_congr rfl fun l _ ↦ (((rootedTailBathIndexEquiv l).symm.permCongr).sum_comp G).symm
    _ ≤ ∑ l : L, ∑ π : P l, F (rootedCycleCombine ⟨l.val, l.property.1, π⟩) :=
      Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun π _ ↦ hF l π
    _ = ∑ p : Sigma P, F (rootedCycleCombine ⟨p.1.val, p.1.property.1, p.2⟩) :=
      (Fintype.sum_sigma' (fun (l : L) (π : P l) ↦ F (rootedCycleCombine ⟨l.val, l.property.1, π⟩))).symm
    _ = _ := by
      refine ((e.symm.sum_comp (fun σ ↦ F σ.val)).symm.trans ?_).symm
      apply Finset.sum_congr rfl
      rintro ⟨l, π⟩ _
      exact congrArg F (rootedPermutationTailEquiv_symm_val root (Nat.zero_lt_succ n) l π)

private theorem sum_warmQuarter_bathProduct (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (strength : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    {S : Set (CanonicalLoopSample b × Ω)} (hS : MeasurableSet S) :
    let t := T.val⁻¹ / 2
    (∑ τ : Equiv.Perm (Fin b.particles), (((fixedPermutationLoopMeasure b v t τ).withDensity
      (longProbe_pathFieldWeight b t strength τ D)).prod ν) ((fun p ↦ ((τ, p.1), p.2)) ⁻¹' S)) =
      (b.particles.factorial : ℝ≥0∞) *
        ((canonicalStaticFieldLoopMeasure b v T (D.indicator 1) (-strength)).prod ν) S := by
  intro t
  let L (p : CanonicalLoopSample b) := ∫⁻ q, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, q) ∂ν
  have hL : Measurable L := (measurable_const.indicator hS).lintegral_prod_right'
  have hLS (p : CanonicalLoopSample b) : L p = ν (Prod.mk p ⁻¹' S) := by
    have hSection : MeasurableSet (Prod.mk p ⁻¹' S) := measurable_prodMk_left hS
    rw [← lintegral_indicator_one hSection]
    rfl
  have hTerm (τ : Equiv.Perm (Fin b.particles)) :
      (((fixedPermutationLoopMeasure b v t τ).withDensity (longProbe_pathFieldWeight b t strength τ D)).prod ν)
          ((fun p ↦ ((τ, p.1), p.2)) ⁻¹' S) =
        ∫⁻ p, longProbe_pathFieldWeight b t strength τ D p * L (τ, p)
          ∂fixedPermutationLoopMeasure b v t τ := by
    have hMap : Measurable (fun p : LoopPathSample b × Ω ↦ ((τ, p.1), p.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have hW := measurable_longProbe_pathFieldWeight b t strength τ hD
    rw [Measure.prod_apply (hMap hS)]
    change (∫⁻ p, ν (Prod.mk (τ, p) ⁻¹' S) ∂
      (fixedPermutationLoopMeasure b v t τ).withDensity (longProbe_pathFieldWeight b t strength τ D)) = _
    simp_rw [← hLS]
    exact lintegral_withDensity_eq_lintegral_mul _ hW (hL.comp (measurable_const.prodMk measurable_id))
  let M := canonicalStaticFieldLoopMeasure b v T (D.indicator 1) (-strength)
  have hM : M.prod ν S = ∫⁻ p, L p ∂M := by
    rw [Measure.prod_apply hS]
    simp only [hLS]
  simp_rw [hTerm]
  rw [show ((canonicalStaticFieldLoopMeasure b v T (D.indicator 1) (-strength)).prod ν) S = _ from hM,
    show (∫⁻ p, L p ∂M) = _ from lintegral_exchangeFilling_staticFieldLoopMeasure_indicator b v T hD strength hL,
    ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

set_option maxHeartbeats 1550000 in
/-- A local cycle insertion counts in the physical tilted terminal law.
Its lower mass is the tilted bath partition, the zero-winding return
weight, and the separated proposal mass with the root in the tested set. -/
theorem warmQuarter_lintegral_tiltedTerminalCount_length_ge
    (b : Box) (v : Interaction) (T : Temperature) {D A : Set (Torus b.side)}
    (hD : MeasurableSet D) (hA : MeasurableSet A) {strength : ℝ} (hs : 0 ≤ strength)
    (n : ℕ) (hn : n + 1 ≤ b.particles) :
    let k := n + 1
    let t := T.val⁻¹ / 2
    let B := b.withParticles (b.particles - k)
    let M := canonicalStaticFieldLoopMeasure B v T (D.indicator 1) (-strength)
    let ν := zeroWindingCycleLaw b t (Nat.succ_pos n)
    ENNReal.ofReal (Real.exp (-strength * (k * T.val⁻¹))) *
      ENNReal.ofReal (euclideanCycleReturnWeight b T k) *
      (M.prod ν) (warmQuarterCycleInsertionEvent b v T A n) ≤
      ∫⁻ p, ENNReal.ofReal (canonicalTerminalCount b A (fun i ↦ {σ | rootedCycleLength σ i = k}) p)
        ∂canonicalStaticFieldLoopMeasure b v T (D.indicator 1) (-strength) := by
  intro k t B M ν
  let N := b.particles
  let S := warmQuarterCycleInsertionEvent b v T A n
  let d := ENNReal.ofReal (euclideanCycleReturnWeight b T k)
  let X := ENNReal.ofReal (Real.exp (-strength * (2 * t * k)))
  let W (τ : Equiv.Perm (Fin (N - k))) :=
    ((fixedPermutationLoopMeasure B v t τ).withDensity (longProbe_pathFieldWeight B t strength τ D)).prod ν
      ((fun p ↦ ((τ, p.1), p.2)) ⁻¹' S)
  let F (σ : Equiv.Perm (Fin N)) (i : Fin N) :=
    ∫⁻ p, longProbe_pathFieldWeight b t strength σ D p * closedTerminalRootWeight b A i p
      ∂fixedPermutationLoopMeasure b v t σ
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hν : d • ν ≤ freePermutationLoopMeasure (b.withParticles k) t (finRotate k) :=
    zeroWindingCycleLaw_le_freePermutationLoopMeasure b ht (Nat.succ_pos n)
  have hS : MeasurableSet S := measurableSet_warmQuarterCycleInsertionEvent b v T hA n
  have hW : (∑ τ, W τ) = ((N - k).factorial : ℝ≥0∞) * M.prod ν S :=
    sum_warmQuarter_bathProduct B v T hD strength ν hS
  have hOne (i : Fin N) :
      (N.pred.factorial : ℝ≥0∞) * (X * d * M.prod ν S) ≤
        ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ i = k}, F σ.val i := by
    have h := sum_rootedCycle_ge_bathFunctional i n (fun σ ↦ F σ i) (fun τ ↦ X * (d * W τ)) ?_
    · rw [← Finset.mul_sum, ← Finset.mul_sum, hW] at h
      have hFac : ((N - 1).descFactorial n : ℝ≥0∞) * ((N - k).factorial : ℝ≥0∞) =
          (N.pred.factorial : ℝ≥0∞) := by
        exact_mod_cast show (N - 1).descFactorial n * (N - k).factorial = N.pred.factorial from by
          rw [show N - k = N - 1 - n by dsimp only [k]; omega, show N.pred = N - 1 from rfl, mul_comm]
          exact Nat.factorial_mul_descFactorial (by omega)
      calc
        _ = ((N - 1).descFactorial n : ℝ≥0∞) * (X * (d * (((N - k).factorial : ℝ≥0∞) * M.prod ν S))) := by
          rw [← hFac]
          ac_rfl
        _ ≤ _ := h
    · intro l π
      let σ := rootedCycleCombine ⟨l.val, l.property.1, π⟩
      let τ := (rootedTailBathIndexEquiv l).symm.permCongr π
      let e := rootedTailLabelEquiv l
      let U := (fun p : LoopPathSample B × LoopPathSample (b.withParticles k) ↦ ((τ, p.1), p.2)) ⁻¹' S
      have hU : MeasurableSet U := ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hS
      have hb := rootedTailLabelEquiv_bath_apply l π
      have hc := rootedTailLabelEquiv_cycle_apply l π
      have hSep (q : LoopPathSample B × LoopPathSample (b.withParticles k)) (hq : q ∈ U) :
          (splitLoopPathSample b e).symm q ∈ separatedLoopInsertion b v t σ (bathLabelEmbedding e) :=
        (mem_separatedBathAndCycle_iff_separatedLoopInsertion b v t e σ τ hb hc q.1 q.2).mp hq.1
      have h := warmQuarter_fixedPermutationInsertion_le b v ht.le hs e σ τ hb hc hD d ν hν hU hSep
        (fun q hq ↦ hq.2)
      change X * (d * W τ) ≤ F σ (e (.inr 0)) at h
      rwa [show e (.inr 0) = i from rootedTailLabelEquiv_root l] at h
  have hTime : (k : ℝ) * T.val⁻¹ = 2 * t * k := by dsimp only [t]; ring
  rw [hTime]
  have hCount : Measurable (fun p : CanonicalLoopSample b ↦ closedTerminalLengthWeight b p.1 A k p.2) :=
    measurable_from_prod_countable_right fun σ ↦ measurable_closedTerminalLengthWeight b σ hA k
  have hRead : (fun p ↦ ENNReal.ofReal (canonicalTerminalCount b A (fun i ↦ {σ | rootedCycleLength σ i = k}) p)) =
      (fun p : CanonicalLoopSample b ↦ closedTerminalLengthWeight b p.1 A k p.2) :=
    funext (ofReal_terminalCount_rootedCycleLength b A n)
  rw [hRead]
  rw [lintegral_exchangeFilling_staticFieldLoopMeasure_indicator b v T hD strength hCount]
  have hFact : (N : ℝ≥0∞) * (N.pred.factorial : ℝ≥0∞) = (N.factorial : ℝ≥0∞) := by
    have hEq : N.pred + 1 = N := Nat.succ_pred_eq_of_pos (by omega)
    exact_mod_cast (show N.factorial = N * N.pred.factorial from hEq ▸ Nat.factorial_succ N.pred).symm
  have hSum :
      (∑ σ : Equiv.Perm (Fin N), ∫⁻ p, longProbe_pathFieldWeight b t strength σ D p *
        closedTerminalLengthWeight b σ A k p ∂fixedPermutationLoopMeasure b v t σ) =
        ∑ i : Fin N, ∑ σ : {σ : Equiv.Perm (Fin N) // rootedCycleLength σ i = k}, F σ.val i := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ i : Fin N, if rootedCycleLength σ i = k then F σ i else 0 := by
        apply Finset.sum_congr rfl
        intro σ _
        simp only [closedTerminalLengthWeight, Finset.mul_sum]
        rw [lintegral_finsetSum]
        · apply Finset.sum_congr rfl
          intro i _
          by_cases hi : rootedCycleLength σ i = k <;> simp [hi, F]
        · intro i _
          apply (measurable_longProbe_pathFieldWeight b t strength σ hD).mul
          by_cases hi : rootedCycleLength σ i = k
          · simpa only [ite_eq_left hi] using measurable_closedTerminalRootWeight b hA i
          · simp only [ite_eq_right hi, measurable_const]
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ sum_ite_subtype _ _
  rw [hSum]
  have hBound := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hOne i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hFact] at hBound
  have h := mul_le_mul_of_nonneg_left hBound (show 0 ≤ (N.factorial : ℝ≥0∞)⁻¹ from zero_le)
  change X * d * M.prod ν S ≤ _
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by positivity : (N.factorial : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _), one_mul] using h

end
end BoseEinstein
