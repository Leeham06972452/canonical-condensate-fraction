import BoseEinstein.ZeroWindingCyclePath
import BoseEinstein.UnfoldedWindingChain
import OAI.Analysis.HardSphere.Bridges.WienerStart

/-!
# Unfolding a closed `k`-cycle loop sample into its step chain

A closed-loop sample for the cyclic permutation `finRotate k` is equivalent
(measure-preservingly) to a root position, `2k - 1` unfolded Euclidean step
displacements, `2k` independent pinned bridges, and one closing winding offset.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal NNReal BigOperators

noncomputable section

abbrev ChainOmega (L : SideLength) (M : ℕ) :=
  Torus L × ((Fin M → Fin 3 → ℝ) × (Fin (M + 1) → Fin 3 → C(Time, ℝ)))

abbrev chainOmegaRef (L : SideLength) (M : ℕ) : Measure (ChainOmega L M) :=
  (volume : Measure (Torus L)).prod
    ((volume : Measure (Fin M → Fin 3 → ℝ)).prod
      (Measure.pi (fun _ : Fin (M + 1) ↦ Measure.pi (fun _ : Fin 3 ↦ bridgeLaw))))

def chainStepSum {M : ℕ} (z : Fin M → Fin 3 → ℝ) (m : Fin (M + 1)) (a : Fin 3) : ℝ :=
  ∑ r : Fin M, if r.val < m.val then z r a else 0

def chainStepValue {M : ℕ} (z : Fin M → Fin 3 → ℝ) (m : Fin (M + 1)) (a : Fin 3) : ℝ :=
  if h : m.val < M then z ⟨m.val, h⟩ a else -∑ r : Fin M, z r a

theorem chainStepSum_diff {M : ℕ} (z : Fin M → Fin 3 → ℝ) (r : Fin M) (a : Fin 3) :
    chainStepSum z r.succ a - chainStepSum z r.castSucc a = z r a := by
  unfold chainStepSum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    have hne : s.val ≠ r.val := fun h ↦ hs (Fin.ext h)
    by_cases hlt : s.val < r.val
    · have hlt' : s.val < r.val + 1 := by omega
      simp [hlt, hlt']
    · have hgt : ¬ s.val < r.val + 1 := by omega
      simp [hlt, hgt]
  · intro hnot; exact (hnot (Finset.mem_univ r)).elim

theorem chainStepSum_zero {M : ℕ} (z : Fin M → Fin 3 → ℝ) (a : Fin 3) :
    chainStepSum z 0 a = 0 := by
  simp [chainStepSum]

theorem chainStepSum_last {M : ℕ} (z : Fin M → Fin 3 → ℝ) (a : Fin 3) :
    chainStepSum z (Fin.last M) a = ∑ r : Fin M, z r a := by
  unfold chainStepSum
  apply Finset.sum_congr rfl
  intro r _
  simp [r.isLt]

/-- Reconstruct a zero-winding `k`-cycle loop sample from its root, step displacements, and noises. -/
def chainToLoopSample (b : Box) {k : ℕ} (_hk : 0 < k)
    (ω : ChainOmega b.side (2 * k - 1)) : LoopPathSample (b.withParticles k) :=
  let B := b.withParticles k
  let eIdx (i : Fin k) : Fin (2 * k - 1 + 1) := ⟨2 * i.val, by omega⟩
  let oIdx (i : Fin k) : Fin (2 * k - 1 + 1) := ⟨2 * i.val + 1, by omega⟩
  let Y : Configuration B := fun i a ↦ ω.1 a + (chainStepSum ω.2.1 (eIdx i) a : AddCircle b.side.val)
  let X : Configuration B := fun i a ↦ ω.1 a + (chainStepSum ω.2.1 (oIdx i) a : AddCircle b.side.val)
  let n₁ : Direction B → ℤ := fun q ↦
    windingOfDisp b.side (X q.1 q.2) (Y q.1 q.2) (-chainStepValue ω.2.1 (eIdx q.1) q.2)
  let n₂ : Direction B → ℤ := fun q ↦
    windingOfDisp b.side (X q.1 q.2) (Y (finRotate k q.1) q.2) (chainStepValue ω.2.1 (oIdx q.1) q.2)
  let η₁ : CoordinatePaths k := fun q ↦ (ω.2.2 (eIdx q.1) q.2).comp reverseTime
  let η₂ : CoordinatePaths k := fun q ↦ ω.2.2 (oIdx q.1) q.2
  ((X, Y), ((n₁, η₁), (n₂, η₂)))

/-- Unfold an arbitrary `k`-cycle loop sample into its step chain and closing winding offset. -/
def loopSampleToChain (b : Box) {k : ℕ} (hk : 0 < k)
    (p : LoopPathSample (b.withParticles k)) :
    ChainOmega b.side (2 * k - 1) × (Fin 3 → ℤ) :=
  let B := b.withParticles k
  let x₀ : Torus b.side := p.1.2 ⟨0, hk⟩
  let z : Fin (2 * k - 1) → Fin 3 → ℝ := fun r a ↦
    if h : r.val % 2 = 0 then
      -windingDisplacement B p.1 p.2.1.1 ((⟨r.val / 2, by omega⟩ : Fin k), a)
    else
      windingDisplacement B (p.1.1, relabelConfiguration B (finRotate k) p.1.2) p.2.2.1
        ((⟨r.val / 2, by omega⟩ : Fin k), a)
  let η : Fin (2 * k - 1 + 1) → Fin 3 → C(Time, ℝ) := fun m a ↦
    if h : m.val % 2 = 0 then
      (p.2.1.2 ((⟨m.val / 2, by omega⟩ : Fin k), a)).comp reverseTime
    else
      p.2.2.2 ((⟨m.val / 2, by omega⟩ : Fin k), a)
  let last : Fin k := ⟨k - 1, by omega⟩
  let δ : Fin 3 → ℤ := fun a ↦
    p.2.2.1 (last, a) - windingOfDisp b.side (p.1.1 last a) (x₀ a) (-∑ r, z r a)
  ((x₀, (z, η)), δ)

set_option maxHeartbeats 600000 in
theorem measurable_chainToLoopSample (b : Box) {k : ℕ} (hk : 0 < k) :
    Measurable (chainToLoopSample b hk) := by
  let B := b.withParticles k
  let eIdx (i : Fin k) : Fin (2 * k - 1 + 1) := ⟨2 * i.val, by omega⟩
  let oIdx (i : Fin k) : Fin (2 * k - 1 + 1) := ⟨2 * i.val + 1, by omega⟩
  have hSum (m : Fin (2 * k - 1 + 1)) (a : Fin 3) :
      Measurable (fun ω : ChainOmega b.side (2 * k - 1) ↦ chainStepSum ω.2.1 m a) := by
    unfold chainStepSum
    refine Finset.measurable_fun_sum _ fun r _ ↦ ?_
    by_cases h : r.val < m.val
    · simp only [ite_eq_left h]
      exact (measurable_pi_apply a).comp ((measurable_pi_apply r).comp measurable_snd.fst)
    · simp only [ite_eq_right h]; exact measurable_const
  have hVal (m : Fin (2 * k - 1 + 1)) (a : Fin 3) :
      Measurable (fun ω : ChainOmega b.side (2 * k - 1) ↦ chainStepValue ω.2.1 m a) := by
    unfold chainStepValue
    by_cases h : m.val < 2 * k - 1
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply a).comp
        ((measurable_pi_apply (⟨m.val, h⟩ : Fin (2 * k - 1))).comp measurable_snd.fst)
    · simp only [dite_eq_right h]
      exact (Finset.measurable_fun_sum _ fun r _ ↦
        (measurable_pi_apply a).comp ((measurable_pi_apply r).comp measurable_snd.fst)).neg
  have hPos (m : Fin (2 * k - 1 + 1)) :
      Measurable (fun ω : ChainOmega b.side (2 * k - 1) ↦ fun a : Fin 3 ↦
        ω.1 a + (chainStepSum ω.2.1 m a : AddCircle b.side.val)) :=
    measurable_pi_iff.mpr fun a ↦ ((measurable_pi_apply a).comp measurable_fst).add
      (AddCircle.measurable_mk'.comp (hSum m a))
  have hX : Measurable (fun ω : ChainOmega b.side (2 * k - 1) ↦ fun i : Fin k ↦ fun a : Fin 3 ↦
      ω.1 a + (chainStepSum ω.2.1 (oIdx i) a : AddCircle b.side.val)) :=
    measurable_pi_iff.mpr fun i ↦ hPos (oIdx i)
  have hY : Measurable (fun ω : ChainOmega b.side (2 * k - 1) ↦ fun i : Fin k ↦ fun a : Fin 3 ↦
      ω.1 a + (chainStepSum ω.2.1 (eIdx i) a : AddCircle b.side.val)) :=
    measurable_pi_iff.mpr fun i ↦ hPos (eIdx i)
  have hRev : Continuous (fun w : C(Time, ℝ) ↦ w.comp reverseTime) :=
    (ContinuousMap.compCLM ℝ ℝ reverseTime).continuous
  have hn₁ : Measurable (fun ω : ChainOmega b.side (2 * k - 1) ↦ fun q : Direction B ↦
      windingOfDisp b.side
        (ω.1 q.2 + (chainStepSum ω.2.1 (oIdx q.1) q.2 : AddCircle b.side.val))
        (ω.1 q.2 + (chainStepSum ω.2.1 (eIdx q.1) q.2 : AddCircle b.side.val))
        (-chainStepValue ω.2.1 (eIdx q.1) q.2)) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_windingOfDisp b.side).comp
      ((((measurable_pi_apply q.2).comp (hPos (oIdx q.1))).prodMk
        ((measurable_pi_apply q.2).comp (hPos (eIdx q.1)))).prodMk (hVal (eIdx q.1) q.2).neg)
  have hn₂ : Measurable (fun ω : ChainOmega b.side (2 * k - 1) ↦ fun q : Direction B ↦
      windingOfDisp b.side
        (ω.1 q.2 + (chainStepSum ω.2.1 (oIdx q.1) q.2 : AddCircle b.side.val))
        (ω.1 q.2 + (chainStepSum ω.2.1 (eIdx (finRotate k q.1)) q.2 : AddCircle b.side.val))
        (chainStepValue ω.2.1 (oIdx q.1) q.2)) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_windingOfDisp b.side).comp
      ((((measurable_pi_apply q.2).comp (hPos (oIdx q.1))).prodMk
        ((measurable_pi_apply q.2).comp (hPos (eIdx (finRotate k q.1))))).prodMk (hVal (oIdx q.1) q.2))
  have hη₁ : Measurable (fun ω : ChainOmega b.side (2 * k - 1) ↦ fun q : Direction B ↦
      (ω.2.2 (eIdx q.1) q.2).comp reverseTime) :=
    measurable_pi_iff.mpr fun q ↦ hRev.measurable.comp
      ((measurable_pi_apply q.2).comp ((measurable_pi_apply (eIdx q.1)).comp measurable_snd.snd))
  have hη₂ : Measurable (fun ω : ChainOmega b.side (2 * k - 1) ↦ fun q : Direction B ↦
      ω.2.2 (oIdx q.1) q.2) :=
    measurable_pi_iff.mpr fun q ↦
      (measurable_pi_apply q.2).comp ((measurable_pi_apply (oIdx q.1)).comp measurable_snd.snd)
  exact (hX.prodMk hY).prodMk ((hn₁.prodMk hη₁).prodMk (hn₂.prodMk hη₂))

theorem windingDisplacement_chainToLoopSample_first (b : Box) {k : ℕ} (hk : 0 < k)
    (ω : ChainOmega b.side (2 * k - 1)) (i : Fin k) (a : Fin 3) :
    windingDisplacement (b.withParticles k) (chainToLoopSample b hk ω).1
      (chainToLoopSample b hk ω).2.1.1 (i, a) =
        -chainStepValue ω.2.1 ⟨2 * i.val, by omega⟩ a := by
  let B := b.withParticles k
  let eIdx (i : Fin k) : Fin (2 * k - 1 + 1) := ⟨2 * i.val, by omega⟩
  let oIdx (i : Fin k) : Fin (2 * k - 1 + 1) := ⟨2 * i.val + 1, by omega⟩
  have hEnd : (chainToLoopSample b hk ω).1.1 i a +
      ((-chainStepValue ω.2.1 (eIdx i) a : ℝ) : AddCircle b.side.val) =
      (chainToLoopSample b hk ω).1.2 i a := by
    have hlt : (eIdx i).val < 2 * k - 1 := by simp only [eIdx]; omega
    have hval : chainStepValue ω.2.1 (eIdx i) a = ω.2.1 ⟨(eIdx i).val, hlt⟩ a := by
      simp [chainStepValue, hlt]
    have hdiff := chainStepSum_diff ω.2.1 ⟨(eIdx i).val, hlt⟩ a
    have hs : (⟨(eIdx i).val, hlt⟩ : Fin (2 * k - 1)).succ = oIdx i := Fin.ext rfl
    have hc : (⟨(eIdx i).val, hlt⟩ : Fin (2 * k - 1)).castSucc = eIdx i := Fin.ext rfl
    rw [hs, hc] at hdiff
    change (ω.1 a + (chainStepSum ω.2.1 (oIdx i) a : AddCircle b.side.val)) + _ =
      ω.1 a + (chainStepSum ω.2.1 (eIdx i) a : AddCircle b.side.val)
    rw [hval, add_assoc, ← AddCircle.coe_add]
    congr 2; linarith
  exact windingOfDisp_spec b.side _ _ _ hEnd


theorem windingDisplacement_chainToLoopSample_second (b : Box) {k : ℕ} (hk : 0 < k)
    (ω : ChainOmega b.side (2 * k - 1)) (i : Fin k) (a : Fin 3) :
    windingDisplacement (b.withParticles k) ((chainToLoopSample b hk ω).1.1,
        relabelConfiguration (b.withParticles k) (finRotate k) (chainToLoopSample b hk ω).1.2)
      (chainToLoopSample b hk ω).2.2.1 (i, a) =
        chainStepValue ω.2.1 ⟨2 * i.val + 1, by omega⟩ a := by
  let B := b.withParticles k
  let eIdx (i : Fin k) : Fin (2 * k - 1 + 1) := ⟨2 * i.val, by omega⟩
  let oIdx (i : Fin k) : Fin (2 * k - 1 + 1) := ⟨2 * i.val + 1, by omega⟩
  have hEnd : (chainToLoopSample b hk ω).1.1 i a +
      ((chainStepValue ω.2.1 (oIdx i) a : ℝ) : AddCircle b.side.val) =
      (chainToLoopSample b hk ω).1.2 (finRotate k i) a := by
    by_cases hlt : i.val + 1 < k
    · have hlt' : (oIdx i).val < 2 * k - 1 := by simp only [oIdx]; omega
      have hval : chainStepValue ω.2.1 (oIdx i) a = ω.2.1 ⟨(oIdx i).val, hlt'⟩ a := by
        simp [chainStepValue, hlt']
      have hrot := finRotate_val_of_lt i hlt
      have hdiff := chainStepSum_diff ω.2.1 ⟨(oIdx i).val, hlt'⟩ a
      have hs : (⟨(oIdx i).val, hlt'⟩ : Fin (2 * k - 1)).succ = eIdx (finRotate k i) := by
        apply Fin.ext
        change (oIdx i).val + 1 = 2 * (finRotate k i).val
        rw [hrot]
        simp only [oIdx]
        omega
      have hc : (⟨(oIdx i).val, hlt'⟩ : Fin (2 * k - 1)).castSucc = oIdx i := Fin.ext rfl
      rw [hs, hc] at hdiff
      change (ω.1 a + (chainStepSum ω.2.1 (oIdx i) a : AddCircle b.side.val)) + _ =
        ω.1 a + (chainStepSum ω.2.1 (eIdx (finRotate k i)) a : AddCircle b.side.val)
      rw [hval, add_assoc, ← AddCircle.coe_add]
      congr 2; linarith
    · have heq : i.val + 1 = k := by omega
      have hlast : oIdx i = Fin.last (2 * k - 1) := by apply Fin.ext; simp [oIdx]; omega
      have hrot := finRotate_eq_zero_of_last hk i heq
      have hval : chainStepValue ω.2.1 (oIdx i) a = -∑ r : Fin (2 * k - 1), ω.2.1 r a := by
        rw [hlast]; simp [chainStepValue]
      change (ω.1 a + (chainStepSum ω.2.1 (oIdx i) a : AddCircle b.side.val)) + _ =
        ω.1 a + (chainStepSum ω.2.1 (eIdx (finRotate k i)) a : AddCircle b.side.val)
      rw [hval, hrot, show eIdx ⟨0, hk⟩ = 0 from Fin.ext rfl, chainStepSum_zero, hlast, chainStepSum_last,
        add_assoc, ← AddCircle.coe_add, add_neg_cancel]
  have hspec := windingOfDisp_spec b.side _ _ _ hEnd
  have hrel : relabelConfiguration B (finRotate k) (chainToLoopSample b hk ω).1.2 i a =
      (chainToLoopSample b hk ω).1.2 (finRotate k i) a :=
    congrFun (relabelConfiguration_apply B (finRotate k) _ i) a
  change liftedCoordinate b.side (relabelConfiguration B (finRotate k) (chainToLoopSample b hk ω).1.2 i a -
      (chainToLoopSample b hk ω).1.1 i a) +
    (windingOfDisp b.side ((chainToLoopSample b hk ω).1.1 i a)
      ((chainToLoopSample b hk ω).1.2 (finRotate k i) a) (chainStepValue ω.2.1 (oIdx i) a) : ℝ) * b.side.val =
    chainStepValue ω.2.1 (oIdx i) a
  rw [hrel]
  exact hspec


theorem loopSampleToChain_comp_chainToLoopSample (b : Box) {k : ℕ} (hk : 0 < k)
    (ω : ChainOmega b.side (2 * k - 1)) :
    loopSampleToChain b hk (chainToLoopSample b hk ω) = (ω, 0) := by
  let B := b.withParticles k
  let eIdx (i : Fin k) : Fin (2 * k - 1 + 1) := ⟨2 * i.val, by omega⟩
  let oIdx (i : Fin k) : Fin (2 * k - 1 + 1) := ⟨2 * i.val + 1, by omega⟩
  have hY0 : (chainToLoopSample b hk ω).1.2 ⟨0, hk⟩ = ω.1 := by
    funext a
    have h0 : eIdx ⟨0, hk⟩ = 0 := Fin.ext rfl
    change ω.1 a + (chainStepSum ω.2.1 (eIdx ⟨0, hk⟩) a : AddCircle b.side.val) = ω.1 a
    rw [h0, chainStepSum_zero, AddCircle.coe_zero, add_zero]
  have hEvenStep := windingDisplacement_chainToLoopSample_first b hk ω
  have hOddStep := windingDisplacement_chainToLoopSample_second b hk ω
  have hz : (loopSampleToChain b hk (chainToLoopSample b hk ω)).1.2.1 = ω.2.1 := by
    funext r a
    simp only [loopSampleToChain]
    by_cases he : r.val % 2 = 0
    · rw [dite_eq_left he, hEvenStep, neg_neg]
      have h1 : eIdx ⟨r.val / 2, by omega⟩ = r.castSucc := by apply Fin.ext; simp [eIdx]; omega
      change chainStepValue ω.2.1 (eIdx ⟨r.val / 2, by omega⟩) a = ω.2.1 r a
      rw [h1]
      simp [chainStepValue, r.isLt]
    · rw [dite_eq_right he, hOddStep]
      have h1 : oIdx ⟨r.val / 2, by omega⟩ = r.castSucc := by apply Fin.ext; simp [oIdx]; omega
      change chainStepValue ω.2.1 (oIdx ⟨r.val / 2, by omega⟩) a = ω.2.1 r a
      rw [h1]
      simp [chainStepValue, r.isLt]
  have hη : (loopSampleToChain b hk (chainToLoopSample b hk ω)).1.2.2 = ω.2.2 := by
    funext m a
    simp only [loopSampleToChain]
    by_cases he : m.val % 2 = 0
    · rw [dite_eq_left he]
      have h1 : (⟨2 * (m.val / 2), by omega⟩ : Fin (2 * k - 1 + 1)) = m :=
        Fin.ext (by change 2 * (m.val / 2) = m.val; omega)
      ext s
      simp only [chainToLoopSample, ContinuousMap.comp_apply, reverseTime_reverse]
      rw [h1]
    · rw [dite_eq_right he]
      have h1 : (⟨2 * (m.val / 2) + 1, by omega⟩ : Fin (2 * k - 1 + 1)) = m :=
        Fin.ext (by change 2 * (m.val / 2) + 1 = m.val; omega)
      simp only [chainToLoopSample]
      rw [h1]
  have hδ : (loopSampleToChain b hk (chainToLoopSample b hk ω)).2 = 0 := by
    funext a
    simp only [loopSampleToChain, Pi.zero_apply]
    have hSum := congrArg (fun z : Fin (2 * k - 1) → Fin 3 → ℝ ↦ ∑ r, z r a) hz
    dsimp only [loopSampleToChain] at hSum
    rw [hSum]
    have hrot := finRotate_eq_zero_of_last hk ⟨k - 1, by omega⟩ (by change k - 1 + 1 = k; omega)
    have hlast : oIdx ⟨k - 1, by omega⟩ = Fin.last (2 * k - 1) := by
      apply Fin.ext; simp [oIdx]; omega
    have hval : chainStepValue ω.2.1 (oIdx ⟨k - 1, by omega⟩) a = -∑ r : Fin (2 * k - 1), ω.2.1 r a := by
      rw [hlast]; simp [chainStepValue]
    change windingOfDisp b.side _ ((chainToLoopSample b hk ω).1.2 (finRotate k ⟨k - 1, by omega⟩) a)
        (chainStepValue ω.2.1 (oIdx ⟨k - 1, by omega⟩) a) -
      windingOfDisp b.side _ ((chainToLoopSample b hk ω).1.2 ⟨0, hk⟩ a) (-∑ r, ω.2.1 r a) = 0
    rw [hrot, hval]
    exact sub_self _
  exact Prod.ext (Prod.ext hY0 (Prod.ext hz hη)) hδ

theorem chainToLoopSample_comp_loopSampleToChain_of_zero (b : Box) {k : ℕ} (hk : 0 < k)
    (p : LoopPathSample (b.withParticles k)) (hδ : (loopSampleToChain b hk p).2 = 0) :
    chainToLoopSample b hk (loopSampleToChain b hk p).1 = p := by
  let B := b.withParticles k
  let L := b.side
  let M := 2 * k - 1
  let ω := (loopSampleToChain b hk p).1
  have hPosStep : ∀ (m : ℕ) (hm : m < M + 1) (a : Fin 3),
      ω.1 a + (chainStepSum ω.2.1 ⟨m, hm⟩ a : AddCircle L.val) =
        if h : m % 2 = 0 then p.1.2 (⟨m / 2, by omega⟩ : Fin k) a else p.1.1 (⟨m / 2, by omega⟩ : Fin k) a := by
    intro m
    induction m with
    | zero =>
      intro hm a
      change p.1.2 ⟨0, hk⟩ a + (chainStepSum ω.2.1 0 a : AddCircle L.val) = _
      rw [chainStepSum_zero, AddCircle.coe_zero, add_zero]
      simp
    | succ m ih =>
      intro hm a
      have hm' : m < M := by omega
      have hdiff := chainStepSum_diff ω.2.1 ⟨m, hm'⟩ a
      have hPrev := ih (by omega) a
      have hEqSum : chainStepSum ω.2.1 ⟨m + 1, hm⟩ a =
          chainStepSum ω.2.1 ⟨m, by omega⟩ a + ω.2.1 ⟨m, hm'⟩ a := by
        have h1 : (⟨m, hm'⟩ : Fin M).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
        have h2 : (⟨m, hm'⟩ : Fin M).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
        rw [h1, h2] at hdiff
        linarith
      rw [hEqSum, AddCircle.coe_add, ← add_assoc, hPrev]
      by_cases hpar : m % 2 = 0
      · have hnext : ¬(m + 1) % 2 = 0 := by omega
        simp only [dite_eq_left hpar, dite_eq_right hnext]
        have hstep : ω.2.1 ⟨m, hm'⟩ a =
            -windingDisplacement B p.1 p.2.1.1 ((⟨m / 2, by omega⟩ : Fin k), a) := by
          change (if h : m % 2 = 0 then
            -windingDisplacement B p.1 p.2.1.1 ((⟨m / 2, by omega⟩ : Fin k), a)
            else _) = _
          rw [dite_eq_left hpar]
        rw [hstep, AddCircle.coe_neg]
        have hd := congrFun (congrFun (displaceConfiguration_windingDisplacement B p.1 p.2.1.1)
          (⟨m / 2, by omega⟩ : Fin k)) a
        change p.1.1 (⟨m / 2, by omega⟩ : Fin k) a + (windingDisplacement B p.1 p.2.1.1
          ((⟨m / 2, by omega⟩ : Fin k), a) : AddCircle L.val) = p.1.2 (⟨m / 2, by omega⟩ : Fin k) a at hd
        have hfin : (⟨(m + 1) / 2, by omega⟩ : Fin k) = ⟨m / 2, by omega⟩ :=
          Fin.ext (by change (m + 1) / 2 = m / 2; omega)
        rw [hfin, ← hd, add_neg_cancel_right]
      · have hnext : (m + 1) % 2 = 0 := by omega
        simp only [dite_eq_right hpar, dite_eq_left hnext]
        have hstep : ω.2.1 ⟨m, hm'⟩ a =
            windingDisplacement B (p.1.1, relabelConfiguration B (finRotate k) p.1.2)
              p.2.2.1 ((⟨m / 2, by omega⟩ : Fin k), a) := by
          change (if h : m % 2 = 0 then _ else
            windingDisplacement B (p.1.1, relabelConfiguration B (finRotate k) p.1.2)
              p.2.2.1 ((⟨m / 2, by omega⟩ : Fin k), a)) = _
          rw [dite_eq_right hpar]
        rw [hstep]
        have hd := congrFun (congrFun (displaceConfiguration_windingDisplacement B
          (p.1.1, relabelConfiguration B (finRotate k) p.1.2) p.2.2.1) (⟨m / 2, by omega⟩ : Fin k)) a
        simp only [displaceConfiguration, relabelConfiguration_apply] at hd
        rw [hd]
        have hrot : finRotate k (⟨m / 2, by omega⟩ : Fin k) = ⟨(m + 1) / 2, by omega⟩ :=
          Fin.ext ((finRotate_val_of_lt (⟨m / 2, by omega⟩ : Fin k)
            (by change m / 2 + 1 < k; omega)).trans (by change m / 2 + 1 = (m + 1) / 2; omega))
        rw [hrot]
  have hX : (chainToLoopSample b hk ω).1.1 = p.1.1 := by
    funext (i : Fin k) a
    have h := hPosStep (2 * i.val + 1) (by omega) a
    simp only [dite_eq_right (show ¬(2 * i.val + 1) % 2 = 0 by omega)] at h
    change ω.1 a + (chainStepSum ω.2.1 ⟨2 * i.val + 1, by omega⟩ a : AddCircle L.val) = p.1.1 i a
    rw [h]
    exact congrArg (fun j : Fin k ↦ p.1.1 j a) (Fin.ext (by change (2 * i.val + 1) / 2 = i.val; omega))
  have hY : (chainToLoopSample b hk ω).1.2 = p.1.2 := by
    funext (i : Fin k) a
    have h := hPosStep (2 * i.val) (by omega) a
    simp only [dite_eq_left (show (2 * i.val) % 2 = 0 by omega)] at h
    change ω.1 a + (chainStepSum ω.2.1 ⟨2 * i.val, by omega⟩ a : AddCircle L.val) = p.1.2 i a
    rw [h]
    exact congrArg (fun j : Fin k ↦ p.1.2 j a) (Fin.ext (by change 2 * i.val / 2 = i.val; omega))
  have hn₁ : (chainToLoopSample b hk ω).2.1.1 = p.2.1.1 := by
    funext q
    rcases q with ⟨(qi : Fin k), a⟩
    have hlt : 2 * qi.val < 2 * k - 1 := by omega
    have hval : -chainStepValue ω.2.1 ⟨2 * qi.val, by omega⟩ a =
        windingDisplacement B p.1 p.2.1.1 (qi, a) := by
      simp only [chainStepValue, dite_eq_left hlt, ω, loopSampleToChain,
        dite_eq_left (show (2 * qi.val) % 2 = 0 by omega), neg_neg]
      congr 2
      exact Fin.ext (by change 2 * qi.val / 2 = qi.val; omega)
    change windingOfDisp L ((chainToLoopSample b hk ω).1.1 qi a)
      ((chainToLoopSample b hk ω).1.2 qi a)
      (-chainStepValue ω.2.1 ⟨2 * qi.val, by omega⟩ a) = p.2.1.1 (qi, a)
    rw [hX, hY, hval]
    exact windingOfDisp_unique L (p.1.1 qi a) (p.1.2 qi a) (p.2.1.1 (qi, a))
  have hn₂ : (chainToLoopSample b hk ω).2.2.1 = p.2.2.1 := by
    funext q
    rcases q with ⟨(qi : Fin k), a⟩
    change windingOfDisp L ((chainToLoopSample b hk ω).1.1 qi a)
      ((chainToLoopSample b hk ω).1.2 (finRotate k qi) a)
      (chainStepValue ω.2.1 ⟨2 * qi.val + 1, by omega⟩ a) = p.2.2.1 (qi, a)
    rw [hX, hY]
    by_cases hlt : 2 * qi.val + 1 < 2 * k - 1
    · have hval : chainStepValue ω.2.1 ⟨2 * qi.val + 1, by omega⟩ a =
          windingDisplacement B (p.1.1, relabelConfiguration B (finRotate k) p.1.2) p.2.2.1 (qi, a) := by
        simp only [chainStepValue, dite_eq_left hlt, ω, loopSampleToChain,
          dite_eq_right (show ¬(2 * qi.val + 1) % 2 = 0 by omega)]
        congr 2
        exact Fin.ext (by change (2 * qi.val + 1) / 2 = qi.val; omega)
      rw [hval]
      have hrel : relabelConfiguration B (finRotate k) p.1.2 qi a = p.1.2 (finRotate k qi) a :=
        congrFun (relabelConfiguration_apply B (finRotate k) p.1.2 qi) a
      change windingOfDisp L (p.1.1 qi a) (p.1.2 (finRotate k qi) a)
        (liftedCoordinate L (relabelConfiguration B (finRotate k) p.1.2 qi a - p.1.1 qi a) +
          (p.2.2.1 (qi, a) : ℝ) * L.val) = p.2.2.1 (qi, a)
      rw [hrel]
      exact windingOfDisp_unique L (p.1.1 qi a) (p.1.2 (finRotate k qi) a) (p.2.2.1 (qi, a))
    · have hq : qi = ⟨k - 1, by omega⟩ := Fin.ext (by change qi.val = k - 1; omega)
      have hrot : finRotate k qi = ⟨0, hk⟩ := finRotate_eq_zero_of_last hk qi (by omega)
      have hval : chainStepValue ω.2.1 ⟨2 * qi.val + 1, by omega⟩ a = -∑ r : Fin M, ω.2.1 r a := by
        simp only [chainStepValue, dite_eq_right hlt, M]
      have hδa := congrFun hδ a
      simp only [loopSampleToChain, Pi.zero_apply, sub_eq_zero] at hδa
      rw [hrot, hval, hq]
      exact hδa.symm
  have hη₁ : (chainToLoopSample b hk ω).2.1.2 = p.2.1.2 := by
    funext q; rcases q with ⟨(qi : Fin k), a⟩; ext s
    simp only [chainToLoopSample, ω, loopSampleToChain, ContinuousMap.comp_apply,
      dite_eq_left (show (2 * qi.val) % 2 = 0 by omega), reverseTime_reverse]
    have hIdx : (⟨2 * qi.val / 2, by omega⟩ : Fin k) = qi :=
      Fin.ext (by change 2 * qi.val / 2 = qi.val; omega)
    exact congrArg (fun j : Fin k ↦ p.2.1.2 (j, a) s) hIdx
  have hη₂ : (chainToLoopSample b hk ω).2.2.2 = p.2.2.2 := by
    funext q; rcases q with ⟨(qi : Fin k), a⟩
    simp only [chainToLoopSample, ω, loopSampleToChain,
      dite_eq_right (show ¬(2 * qi.val + 1) % 2 = 0 by omega)]
    exact congrArg (fun j : Fin k ↦ p.2.2.2 (j, a))
      (Fin.ext (by change (2 * qi.val + 1) / 2 = qi.val; omega))
  exact Prod.ext (Prod.ext hX hY) (Prod.ext (Prod.ext hn₁ hη₁) (Prod.ext hn₂ hη₂))

private theorem reverseBridge_preserving :
    MeasurePreserving (fun w : C(Time, ℝ) ↦ w.comp reverseTime) bridgeLaw bridgeLaw := by
  have hC : Continuous (fun w : C(Time, ℝ) ↦ w.comp reverseTime) :=
    (ContinuousMap.compCLM ℝ ℝ reverseTime).continuous
  have hWiener0 : ∀ᵐ w : C(Time, ℝ) ∂wiener, w 0 = 0 := wiener_start_zero
  have hCenterPres : MeasurePreserving centerAtEndpoint wiener bridgeLaw :=
    centerAtEndpoint_preserving
  have hAe : (fun w : C(Time, ℝ) ↦ (centerAtEndpoint w).comp reverseTime) =ᵐ[wiener]
      (centerAtEndpoint ∘ reverseIncrements) := by
    have hr1 : reverseTime (1 : Time) = 0 := Subtype.ext (by simp [reverseTime])
    filter_upwards [hWiener0] with w hw
    ext s
    simp only [Function.comp_apply, ContinuousMap.comp_apply, centerAtEndpoint_apply,
      reverseIncrements_apply, hr1, hw]
    simp only [reverseTime, ContinuousMap.coe_mk]
    ring
  refine ⟨hC.measurable, ?_⟩
  conv_lhs => rw [← hCenterPres.map_eq]
  rw [Measure.map_map hC.measurable measurable_centerAtEndpoint]
  change wiener.map (fun w ↦ (centerAtEndpoint w).comp reverseTime) = _
  rw [Measure.map_congr hAe, ← Measure.map_map measurable_centerAtEndpoint
    reverseIncrements_preserving.measurable, reverseIncrements_preserving.map_eq, hCenterPres.map_eq]

private theorem torus_lift_forward_preserving (L : SideLength) (x : Torus L) :
    MeasurePreserving
      (fun q : Torus L × (Fin 3 → ℤ) ↦ fun a : Fin 3 ↦
        liftedCoordinate L (q.1 a - x a) + (q.2 a : ℝ) * L.val)
      ((volume : Measure (Torus L)).prod (Measure.count : Measure (Fin 3 → ℤ)))
      (volume : Measure (Fin 3 → ℝ)) := by
  let A : Box := ⟨1, L⟩
  let eT : Torus L ≃ᵐ Configuration A :=
    { toFun := fun y _ ↦ y
      invFun := fun X ↦ X 0
      left_inv := fun _ ↦ rfl
      right_inv := fun X ↦ funext fun i ↦ by rw [Fin.eq_zero i]
      measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_id
      measurable_invFun := measurable_pi_apply 0 }
  let eZ : (Fin 3 → ℤ) ≃ᵐ (Direction A → ℤ) :=
    { toFun := fun n q ↦ n q.2
      invFun := fun m a ↦ m (0, a)
      left_inv := fun _ ↦ rfl
      right_inv := fun m ↦ funext fun q ↦ by rcases q with ⟨i, a⟩; rw [Fin.eq_zero i]
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  let eR : ConfigurationDisplacement A ≃ᵐ (Fin 3 → ℝ) :=
    { toFun := fun z a ↦ z (0, a)
      invFun := fun v q ↦ v q.2
      left_inv := fun z ↦ funext fun q ↦ by rcases q with ⟨i, a⟩; rw [Fin.eq_zero i]
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (0, a)
      measurable_invFun := measurable_pi_iff.mpr fun q ↦ measurable_pi_apply q.2 }
  have hT : MeasurePreserving eT volume volume := by
    have hP := measurePreserving_piFinSuccAbove (fun _ : Fin 1 ↦ (volume : Measure (Torus L))) 0
    have h0 : Measure.pi (fun _ : Fin 0 ↦ (volume : Measure (Torus L))) = Measure.dirac Fin.elim0 := by
      rw [Measure.pi_of_empty]; congr 1
    have h1 : MeasurePreserving (fun y : Torus L ↦ (y, (Fin.elim0 : Fin 0 → Torus L)))
        volume ((volume : Measure (Torus L)).prod (Measure.dirac Fin.elim0)) :=
      ⟨measurable_id.prodMk measurable_const, (Measure.prod_dirac _).symm⟩
    have hcomp := (hP.symm (MeasurableEquiv.piFinSuccAbove _ 0)).comp (h0 ▸ h1)
    refine ⟨eT.measurable, ?_⟩
    rw [show (volume : Measure (Configuration A)) = Measure.pi (fun _ : Fin 1 ↦ (volume : Measure (Torus L)))
      from volume_pi]
    convert hcomp.map_eq using 2
    funext y i
    rw [Fin.eq_zero i]
    simp [eT, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hZ : MeasurePreserving eZ Measure.count Measure.count := by
    refine ⟨eZ.measurable, Measure.ext_of_singleton fun m ↦ ?_⟩
    rw [Measure.map_apply eZ.measurable (measurableSet_singleton m),
      show eZ ⁻¹' {m} = {eZ.symm m} from by ext n; exact eZ.toEquiv.eq_symm_apply.symm,
      Measure.count_singleton, Measure.count_singleton]
  have hR : MeasurePreserving eR volume volume := by
    let equiv : Direction A ≃ Fin 3 :=
      { toFun := Prod.snd
        invFun := fun a ↦ (0, a)
        left_inv := fun q ↦ Prod.ext (Fin.eq_zero q.1).symm rfl
        right_inv := fun _ ↦ rfl }
    have hP := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ (volume : Measure ℝ)) equiv
    have hEq : (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) equiv :
        ConfigurationDisplacement A → (Fin 3 → ℝ)) = eR := by
      funext z a
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, equiv, eR]
    rw [volume_pi, volume_pi, ← hEq]
    exact hP
  have hComp := hR.comp ((liftWindingEndpoint_preserving A (eT x)).comp (hT.prod hZ))
  have hEq : (eR ∘ liftWindingEndpoint A (eT x) ∘ Prod.map eT eZ) =
      (fun q : Torus L × (Fin 3 → ℤ) ↦ fun a : Fin 3 ↦
        liftedCoordinate L (q.1 a - x a) + (q.2 a : ℝ) * L.val) := by
    funext q a; rfl
  rwa [hEq] at hComp

private theorem torus_lift_backward_preserving (L : SideLength) (y : Torus L) :
    MeasurePreserving
      (fun q : Torus L × (Fin 3 → ℤ) ↦ fun a : Fin 3 ↦
        -(liftedCoordinate L (y a - q.1 a) + (q.2 a : ℝ) * L.val))
      ((volume : Measure (Torus L)).prod (Measure.count : Measure (Fin 3 → ℤ)))
      (volume : Measure (Fin 3 → ℝ)) := by
  let _ : ∀ _ : Fin 3, (volume : Measure (AddCircle L.val)).IsAddHaarMeasure :=
    fun _ ↦ circleVolume_isAddHaarMeasure L
  let _ : (volume : Measure (Torus L)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
  let _ : (volume : Measure (Torus L)).Regular := Measure.instRegularOfIsAddHaarMeasureOfCompactSpace _
  let _ : (volume : Measure (Torus L)).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular (volume : Measure (Torus L))
  have hNegT : MeasurePreserving (fun z : Torus L ↦ -z) volume volume :=
    Measure.measurePreserving_neg volume
  have hNegR : MeasurePreserving (fun z : Fin 3 → ℝ ↦ -z) volume volume :=
    Measure.measurePreserving_neg volume
  have hComp := hNegR.comp ((torus_lift_forward_preserving L (-y)).comp
    (hNegT.prod (MeasurePreserving.id Measure.count)))
  have hEq : ((fun z : Fin 3 → ℝ ↦ -z) ∘
      (fun q : Torus L × (Fin 3 → ℤ) ↦ fun a : Fin 3 ↦
        liftedCoordinate L (q.1 a - (-y) a) + (q.2 a : ℝ) * L.val) ∘
      Prod.map (fun z : Torus L ↦ -z) id) =
      (fun q : Torus L × (Fin 3 → ℤ) ↦ fun a : Fin 3 ↦
        -(liftedCoordinate L (y a - q.1 a) + (q.2 a : ℝ) * L.val)) := by
    funext q a
    dsimp only [Function.comp_apply, Prod.map, id_eq, Pi.neg_apply]
    rw [sub_neg_eq_add, neg_add_eq_sub]
  rwa [hEq] at hComp

private def stepLift (L : SideLength) : Bool → Torus L → Torus L × (Fin 3 → ℤ) → (Fin 3 → ℝ)
  | false, x, q => fun a ↦ -(liftedCoordinate L (x a - q.1 a) + (q.2 a : ℝ) * L.val)
  | true, x, q => fun a ↦ liftedCoordinate L (q.1 a - x a) + (q.2 a : ℝ) * L.val

private def unfoldAlt (L : SideLength) :
    (m : ℕ) → Bool → Torus L → (Fin m → Torus L × (Fin 3 → ℤ)) → (Fin m → Fin 3 → ℝ)
  | 0, _, _, _ => Fin.elim0
  | m + 1, par, x, q => Fin.cons (stepLift L par x (q 0))
      (unfoldAlt L m (!par) (q 0).1 (fun i ↦ q i.succ))

private theorem measurable_stepLift (L : SideLength) (par : Bool) :
    Measurable (Function.uncurry (stepLift L par)) := by
  cases par <;> apply measurable_pi_iff.mpr <;> intro a
  · exact (((measurable_liftedCoordinate L).comp
      (((measurable_pi_apply a).comp measurable_fst).sub
        ((measurable_pi_apply a).comp measurable_snd.fst))).add
      (((measurable_of_countable (fun n : ℤ ↦ (n : ℝ))).comp
        ((measurable_pi_apply a).comp measurable_snd.snd)).mul_const L.val)).neg
  · exact ((measurable_liftedCoordinate L).comp
      (((measurable_pi_apply a).comp measurable_snd.fst).sub
        ((measurable_pi_apply a).comp measurable_fst))).add
      (((measurable_of_countable (fun n : ℤ ↦ (n : ℝ))).comp
        ((measurable_pi_apply a).comp measurable_snd.snd)).mul_const L.val)

private theorem measurable_unfoldAlt (L : SideLength) :
    ∀ (m : ℕ) (par : Bool), Measurable (Function.uncurry (unfoldAlt L m par))
  | 0, _ => measurable_const
  | m + 1, par => by
    have h0 : Measurable (fun p : Torus L × (Fin (m + 1) → Torus L × (Fin 3 → ℤ)) ↦ p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have hh : Measurable (fun p : Torus L × (Fin (m + 1) → Torus L × (Fin 3 → ℤ)) ↦
        stepLift L par p.1 (p.2 0)) :=
      (measurable_stepLift L par).comp (measurable_fst.prodMk h0)
    have ht : Measurable (fun p : Torus L × (Fin (m + 1) → Torus L × (Fin 3 → ℤ)) ↦
        unfoldAlt L m (!par) (p.2 0).1 (fun i ↦ p.2 i.succ)) :=
      (measurable_unfoldAlt L m (!par)).comp ((measurable_fst.comp h0).prodMk
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd))
    refine measurable_pi_iff.mpr fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
    · exact hh
    · exact (measurable_pi_apply i).comp ht

private theorem unfoldAlt_preserving (L : SideLength) :
    ∀ (m : ℕ) (par : Bool) (x : Torus L),
      MeasurePreserving (unfoldAlt L m par x)
        (Measure.pi fun _ : Fin m ↦ (volume : Measure (Torus L)).prod Measure.count)
        (volume : Measure (Fin m → Fin 3 → ℝ))
  | 0, par, x => by
    refine ⟨measurable_const, ?_⟩
    let p₀ : Fin 0 → Torus L × (Fin 3 → ℤ) := fun i ↦ i.elim0
    rw [Measure.pi_of_empty _ p₀, Measure.map_dirac' (f := unfoldAlt L 0 par x) measurable_const, volume_pi]
    exact (Measure.pi_of_empty _ (unfoldAlt L 0 par x p₀)).symm
  | m + 1, par, x => by
    let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Torus L × (Fin 3 → ℤ)) 0
    let B' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin 3 → ℝ) 0
    let μ := (volume : Measure (Torus L)).prod (Measure.count : Measure (Fin 3 → ℤ))
    let μ₀ := Measure.pi (fun _ : Fin m ↦ μ)
    have hA := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0
    have hB : MeasurePreserving B'.symm
        ((volume : Measure (Fin 3 → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ)))
        (volume : Measure (Fin (m + 1) → Fin 3 → ℝ)) := by
      simpa only [volume_pi] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure (Fin 3 → ℝ))) 0).symm B'
    have hStep : MeasurePreserving (stepLift L par x) μ (volume : Measure (Fin 3 → ℝ)) := by
      cases par
      · exact torus_lift_backward_preserving L x
      · exact torus_lift_forward_preserving L x
    have hG : MeasurePreserving
        (fun p : (Torus L × (Fin 3 → ℤ)) × (Fin m → Torus L × (Fin 3 → ℤ)) ↦
          (stepLift L par x p.1, unfoldAlt L m (!par) p.1.1 p.2))
        (μ.prod μ₀) ((volume : Measure (Fin 3 → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))) := by
      apply hStep.skew_product (g := fun e q ↦ unfoldAlt L m (!par) e.1 q)
      · exact (measurable_unfoldAlt L m (!par)).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      · exact Filter.Eventually.of_forall fun e ↦ (unfoldAlt_preserving L m (!par) e.1).map_eq
    have hEq : unfoldAlt L (m + 1) par x = B'.symm ∘
        (fun p : (Torus L × (Fin 3 → ℤ)) × (Fin m → Torus L × (Fin 3 → ℤ)) ↦
          (stepLift L par x p.1, unfoldAlt L m (!par) p.1.1 p.2)) ∘ A := by
      funext q
      have hAq : A q = (q 0, fun j : Fin m ↦ q j.succ) := Prod.ext rfl (funext fun j ↦ by simp [A]; rfl)
      change unfoldAlt L (m + 1) par x q = B'.symm (_, _)
      rw [hAq]
      simp only [B', MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq, unfoldAlt]
    rw [hEq]
    exact (hB.comp hG).comp hA

private theorem unfoldAlt_apply (L : SideLength) :
    ∀ (m : ℕ) (par : Bool) (x : Torus L) (q : Fin m → Torus L × (Fin 3 → ℤ)) (r : Fin m),
      unfoldAlt L m par x q r =
        stepLift L (xor par (decide (r.val % 2 = 1)))
          (if _h : r.val = 0 then x else (q ⟨r.val - 1, by omega⟩).1) (q r)
  | 0, _, _, _, r => r.elim0
  | m + 1, par, x, q, r => by
    refine Fin.cases ?_ (fun i ↦ ?_) r
    · simp [unfoldAlt]
    · simp only [unfoldAlt, Fin.cons_succ]
      rw [unfoldAlt_apply L m (!par) (q 0).1 (fun j ↦ q j.succ) i]
      have hpar : xor (!par) (decide (i.val % 2 = 1)) = xor par (decide ((i.val + 1) % 2 = 1)) := by
        cases par <;> by_cases h : i.val % 2 = 0 <;>
          simp [h, show (i.val + 1) % 2 = 1 ↔ i.val % 2 = 0 by omega,
            show i.val % 2 = 1 ↔ ¬i.val % 2 = 0 by omega]
      rw [hpar]
      have hsucc : ¬i.succ.val = 0 := by simp
      rw [dite_eq_right hsucc]
      by_cases hi : i.val = 0
      · simp only [dite_eq_left hi]
        have hidx : (⟨i.succ.val - 1, by omega⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by change i.val + 1 - 1 = 0; omega)
        rw [hidx, Fin.val_succ]
      · simp only [dite_eq_right hi]
        have hidx : (⟨i.val - 1, by omega⟩ : Fin m).succ = ⟨i.succ.val - 1, by omega⟩ :=
          Fin.ext (by change (i.val - 1) + 1 = i.val + 1 - 1; omega)
        rw [hidx]
        have hp : xor par (decide ((i.val + 1) % 2 = 1)) = xor par (decide (i.succ.val % 2 = 1)) := by
          rw [Fin.val_succ]
        exact congrArg (fun par' ↦ stepLift L par' (q ⟨i.succ.val - 1, by omega⟩).1 (q i.succ)) hp

private theorem unfoldAlt_sum (L : SideLength) :
    ∀ (m : ℕ) (par : Bool) (x : Torus L) (q : Fin m → Torus L × (Fin 3 → ℤ))
      (hm : 0 < m) (a : Fin 3),
      x a + ((∑ r : Fin m, unfoldAlt L m par x q r a : ℝ) : AddCircle L.val) =
        (q ⟨m - 1, by omega⟩).1 a
  | 0, _, _, _, hm, _ => (Nat.lt_irrefl 0 hm).elim
  | m + 1, par, x, q, _, a => by
    rw [Fin.sum_univ_succ]
    simp only [unfoldAlt, Fin.cons_zero, Fin.cons_succ]
    have hStep1 : x a + ((stepLift L par x (q 0) a : ℝ) : AddCircle L.val) = (q 0).1 a := by
      have hz : (((q 0).2 a : ℝ) * L.val : AddCircle L.val) = 0 := by
        rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
      cases par
      · simp only [stepLift, AddCircle.coe_neg, AddCircle.coe_add, hz, add_zero]
        have he : ((liftedCoordinate L (x a - (q 0).1 a) : ℝ) : AddCircle L.val) = x a - (q 0).1 a :=
          (AddCircle.equivIco L.val 0).symm_apply_apply _
        rw [he]; abel
      · simp only [stepLift, AddCircle.coe_add, hz, add_zero]
        have he : ((liftedCoordinate L ((q 0).1 a - x a) : ℝ) : AddCircle L.val) = (q 0).1 a - x a :=
          (AddCircle.equivIco L.val 0).symm_apply_apply _
        rw [he]; abel
    rw [AddCircle.coe_add, ← add_assoc, hStep1]
    cases m with
    | zero => simp
    | succ m' =>
      have h := unfoldAlt_sum L (m' + 1) (!par) (q 0).1 (fun i ↦ q i.succ) (Nat.succ_pos m') a
      simpa [Fin.succ] using h

set_option maxHeartbeats 700000 in
/-- Unfolding a `k`-cycle loop sample preserves the reference measure. -/
theorem loopSampleToChain_preserving (b : Box) {k : ℕ} (hk : 0 < k) :
    MeasurePreserving (loopSampleToChain b hk) (loopPathReference (b.withParticles k))
      ((chainOmegaRef b.side (2 * k - 1)).prod (Measure.count : Measure (Fin 3 → ℤ))) := by
  let B := b.withParticles k
  let L := b.side
  let M := 2 * k - 1
  -- 1. Bridge noises rearrangement.
  let eNoise : (CoordinatePaths k × CoordinatePaths k) ≃ᵐ (Fin (M + 1) → Fin 3 → C(Time, ℝ)) :=
    { toFun := fun p m a ↦ if h : m.val % 2 = 0 then (p.1 (⟨m.val / 2, by omega⟩, a)).comp reverseTime
        else p.2 (⟨m.val / 2, by omega⟩, a)
      invFun := fun η ↦ (fun q ↦ (η ⟨2 * q.1.val, by omega⟩ q.2).comp reverseTime,
        fun q ↦ η ⟨2 * q.1.val + 1, by omega⟩ q.2)
      left_inv := fun p ↦ by
        apply Prod.ext <;> funext q <;> ext s
        · simp [show (2 * q.1.val) % 2 = 0 by omega, show (2 * q.1.val) / 2 = q.1.val by omega]
        · simp [show (2 * q.1.val + 1) / 2 = q.1.val by omega]
      right_inv := fun η ↦ by
        funext m a
        by_cases hm : m.val % 2 = 0
        · ext s
          have h1 : (⟨2 * (m.val / 2), by omega⟩ : Fin (M + 1)) = m :=
            Fin.ext (by change 2 * (m.val / 2) = m.val; omega)
          simp only [dite_eq_left hm, ContinuousMap.comp_apply, reverseTime_reverse, h1]
        · have h1 : (⟨2 * (m.val / 2) + 1, by omega⟩ : Fin (M + 1)) = m :=
            Fin.ext (by change 2 * (m.val / 2) + 1 = m.val; omega)
          simp only [dite_eq_right hm, h1]
      measurable_toFun := by
        have hRev : Continuous (fun w : C(Time, ℝ) ↦ w.comp reverseTime) :=
          (ContinuousMap.compCLM ℝ ℝ reverseTime).continuous
        refine measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun a ↦ ?_
        change Measurable (fun p : CoordinatePaths k × CoordinatePaths k ↦
          if h : m.val % 2 = 0 then (p.1 ((⟨m.val / 2, by omega⟩ : Fin k), a)).comp reverseTime
          else p.2 ((⟨m.val / 2, by omega⟩ : Fin k), a))
        by_cases hm : m.val % 2 = 0
        · simp only [dite_eq_left hm]
          exact hRev.measurable.comp ((measurable_pi_apply ((⟨m.val / 2, by omega⟩ : Fin k), a)).comp measurable_fst)
        · simp only [dite_eq_right hm]
          exact (measurable_pi_apply ((⟨m.val / 2, by omega⟩ : Fin k), a)).comp measurable_snd
      measurable_invFun := by
        have hRev : Continuous (fun w : C(Time, ℝ) ↦ w.comp reverseTime) :=
          (ContinuousMap.compCLM ℝ ℝ reverseTime).continuous
        exact (measurable_pi_iff.mpr fun q ↦ hRev.measurable.comp
          ((measurable_pi_apply q.2).comp
            (measurable_pi_apply (⟨2 * q.1.val, by omega⟩ : Fin (M + 1))))).prodMk
          (measurable_pi_iff.mpr fun q ↦
            (measurable_pi_apply q.2).comp
              (measurable_pi_apply (⟨2 * q.1.val + 1, by omega⟩ : Fin (M + 1)))) }
  have hNoise : MeasurePreserving eNoise ((coordinateBridge k).prod (coordinateBridge k))
      (Measure.pi (fun _ : Fin (M + 1) ↦ Measure.pi (fun _ : Fin 3 ↦ bridgeLaw))) := by
    let idxEquiv : Direction B ⊕ Direction B ≃ Fin (M + 1) × Fin 3 :=
      { toFun := Sum.elim (fun q ↦ (⟨2 * q.1.val, by have := q.1.isLt; change q.1.val < k at this; omega⟩, q.2))
          (fun q ↦ (⟨2 * q.1.val + 1, by have := q.1.isLt; change q.1.val < k at this; omega⟩, q.2))
        invFun := fun p ↦ if h : p.1.val % 2 = 0 then .inl ((⟨p.1.val / 2, by omega⟩ : Fin k), p.2)
          else .inr ((⟨p.1.val / 2, by omega⟩ : Fin k), p.2)
        left_inv := by
          rintro (q | q)
          · simp [show (2 * q.1.val) % 2 = 0 by omega, show (2 * q.1.val) / 2 = q.1.val by omega]
          · simp [show (2 * q.1.val + 1) / 2 = q.1.val by omega]
        right_inv := by
          intro p
          by_cases hm : p.1.val % 2 = 0
          · simp only [dite_eq_left hm, Sum.elim_inl]
            exact Prod.ext (Fin.ext (by change 2 * (p.1.val / 2) = p.1.val; omega)) rfl
          · simp only [dite_eq_right hm, Sum.elim_inr]
            exact Prod.ext (Fin.ext (by change 2 * (p.1.val / 2) + 1 = p.1.val; omega)) rfl }
    have h1 : MeasurePreserving (fun p : CoordinatePaths k × CoordinatePaths k ↦
        (fun q : Direction B ↦ (p.1 q).comp reverseTime, p.2))
        ((coordinateBridge k).prod (coordinateBridge k))
        ((coordinateBridge k).prod (coordinateBridge k)) := by
      refine (⟨measurable_pi_iff.mpr fun q ↦
        reverseBridge_preserving.measurable.comp (measurable_pi_apply q), ?_⟩ :
          MeasurePreserving (fun p : CoordinatePaths k ↦ fun q ↦ (p q).comp reverseTime)
            (coordinateBridge k) (coordinateBridge k)).prod (MeasurePreserving.id _)
      unfold coordinateBridge
      rw [Measure.pi_map_pi (fun _ ↦ reverseBridge_preserving.measurable.aemeasurable)]
      simp only [reverseBridge_preserving.map_eq]
    have h2 : MeasurePreserving (splitPi (A := C(Time, ℝ)) idxEquiv).symm
        ((coordinateBridge k).prod (coordinateBridge k))
        (Measure.pi fun _ : Fin (M + 1) × Fin 3 ↦ bridgeLaw) :=
      (measurePreserving_splitPi bridgeLaw idxEquiv).symm _
    have h4 : MeasurePreserving (fun (x : Fin (M + 1) × Fin 3 → C(Time, ℝ)) m a ↦ x (m, a))
        (Measure.pi fun _ : Fin (M + 1) × Fin 3 ↦ bridgeLaw)
        (Measure.pi fun _ : Fin (M + 1) ↦ Measure.pi fun _ : Fin 3 ↦ bridgeLaw) := by
      let eC : (Fin (M + 1) × Fin 3 → C(Time, ℝ)) ≃ᵐ (Fin (M + 1) → Fin 3 → C(Time, ℝ)) :=
        { Equiv.curry (Fin (M + 1)) (Fin 3) C(Time, ℝ) with
          measurable_toFun := measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun a ↦
            measurable_pi_apply (m, a)
          measurable_invFun := measurable_pi_iff.mpr fun p ↦
            (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
      have he : MeasurePreserving eC.symm
          (Measure.pi fun _ : Fin (M + 1) ↦ Measure.pi fun _ : Fin 3 ↦ bridgeLaw)
          (Measure.pi fun _ : Fin (M + 1) × Fin 3 ↦ bridgeLaw) := by
        refine ⟨eC.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
        rw [Measure.map_apply eC.symm.measurable (MeasurableSet.univ_pi hs)]
        have heq : eC.symm ⁻¹' univ.pi s = univ.pi fun m ↦ univ.pi fun a ↦ s (m, a) := by
          ext x; simp [eC]
        rw [heq, Measure.pi_pi]
        simp_rw [Measure.pi_pi]
        exact (Fintype.prod_prod_type fun p : Fin (M + 1) × Fin 3 ↦ bridgeLaw (s p)).symm
      exact he.symm eC.symm
    have hComp := h4.comp (h2.comp h1)
    have hEq : ((fun (x : Fin (M + 1) × Fin 3 → C(Time, ℝ)) m a ↦ x (m, a)) ∘
        (splitPi (A := C(Time, ℝ)) idxEquiv).symm ∘
        (fun p : CoordinatePaths k × CoordinatePaths k ↦
          (fun q : Direction B ↦ (p.1 q).comp reverseTime, p.2))) = eNoise := by
      funext p m a
      by_cases hm : m.val % 2 = 0 <;>
        simp [eNoise, splitPi, idxEquiv, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
          MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, hm]
    rwa [hEq] at hComp
  -- 2. Rearrange endpoints and windings into `(root, M edges, closing winding)`.
  let BaseEnd := LabelledEndpoints B × ((Direction B → ℤ) × (Direction B → ℤ))
  let baseEndRef : Measure BaseEnd :=
    (EndpointVolume B).prod ((Measure.count : Measure (Direction B → ℤ)).prod Measure.count)
  let ePos : LabelledEndpoints B ≃ᵐ (Torus L × (Fin M → Torus L)) :=
    { toFun := fun p ↦ (p.2 ⟨0, hk⟩, fun r : Fin M ↦
        if h : r.val % 2 = 0 then p.1 (⟨r.val / 2, by omega⟩ : Fin k) else p.2 (⟨r.val / 2 + 1, by omega⟩ : Fin k))
      invFun := fun q ↦ (fun i : Fin k ↦ q.2 ⟨2 * i.val, by omega⟩,
        fun i : Fin k ↦ if h : i.val = 0 then q.1 else q.2 ⟨2 * i.val - 1, by omega⟩)
      left_inv := fun p ↦ by
        apply Prod.ext
        · funext (i : Fin k)
          simp [show (2 * i.val) % 2 = 0 by omega, show (2 * i.val) / 2 = i.val by omega]
        · funext (i : Fin k)
          by_cases hi : i.val = 0
          · have hi' : i = ⟨0, hk⟩ := Fin.ext hi; subst hi'; simp
          · simp only [dite_eq_right hi, dite_eq_right (show ¬(2 * i.val - 1) % 2 = 0 by omega)]
            exact congrArg p.2 (Fin.ext (by change (2 * i.val - 1) / 2 + 1 = i.val; omega))
      right_inv := fun q ↦ by
        apply Prod.ext
        · simp
        · funext r
          by_cases hr : r.val % 2 = 0
          · simp only [dite_eq_left hr]
            exact congrArg q.2 (Fin.ext (by change 2 * (r.val / 2) = r.val; omega))
          · simp only [dite_eq_right hr, dite_eq_right (show ¬(r.val / 2 + 1 = 0) by omega)]
            exact congrArg q.2 (Fin.ext (by change 2 * (r.val / 2 + 1) - 1 = r.val; omega))
      measurable_toFun := ((measurable_pi_apply (⟨0, hk⟩ : Fin k)).comp measurable_snd).prodMk
        (measurable_pi_iff.mpr fun (r : Fin M) ↦ by
          by_cases hr : r.val % 2 = 0
          · simp only [dite_eq_left hr]
            exact (measurable_pi_apply (⟨r.val / 2, by omega⟩ : Fin k)).comp measurable_fst
          · simp only [dite_eq_right hr]
            exact (measurable_pi_apply (⟨r.val / 2 + 1, by omega⟩ : Fin k)).comp measurable_snd)
      measurable_invFun := (measurable_pi_iff.mpr fun (i : Fin k) ↦
          (measurable_pi_apply (⟨2 * i.val, by omega⟩ : Fin M)).comp measurable_snd).prodMk
        (measurable_pi_iff.mpr fun (i : Fin k) ↦ by
          by_cases hi : i.val = 0
          · simp only [dite_eq_left hi]; exact measurable_fst
          · simp only [dite_eq_right hi]
            exact (measurable_pi_apply (⟨2 * i.val - 1, by omega⟩ : Fin M)).comp measurable_snd) }
  let eInt : ((Direction B → ℤ) × (Direction B → ℤ)) ≃ᵐ ((Fin M → Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
    { toFun := fun p ↦ (fun r : Fin M ↦ fun a ↦
        if h : r.val % 2 = 0 then p.1 ((⟨r.val / 2, by omega⟩ : Fin k), a)
        else p.2 ((⟨r.val / 2, by omega⟩ : Fin k), a),
        fun a ↦ p.2 ((⟨k - 1, by omega⟩ : Fin k), a))
      invFun := fun q ↦ (fun d : Direction B ↦ q.1 ⟨2 * d.1.val, by have := d.1.isLt; change d.1.val < k at this; omega⟩ d.2,
        fun d : Direction B ↦ if h : d.1.val + 1 < k then
            q.1 ⟨2 * d.1.val + 1, by omega⟩ d.2
          else q.2 d.2)
      left_inv := fun p ↦ by
        apply Prod.ext
        · funext d; rcases d with ⟨(di : Fin k), a⟩
          simp [show (2 * di.val) % 2 = 0 by omega, show (2 * di.val) / 2 = di.val by omega]
        · funext d; rcases d with ⟨(di : Fin k), a⟩
          by_cases hd : di.val + 1 < k
          · simp [dite_eq_left hd, show (2 * di.val + 1) / 2 = di.val by omega]
          · simp only [dite_eq_right hd]
            exact congrArg (fun i : Fin k ↦ p.2 (i, a))
              (Fin.ext (by change k - 1 = di.val; omega))
      right_inv := fun q ↦ by
        apply Prod.ext
        · funext r a
          by_cases hr : r.val % 2 = 0
          · simp only [dite_eq_left hr]
            exact congrArg (fun i : Fin M ↦ q.1 i a)
              (Fin.ext (by change 2 * (r.val / 2) = r.val; omega))
          · simp only [dite_eq_right hr, dite_eq_left (show r.val / 2 + 1 < k by omega)]
            exact congrArg (fun i : Fin M ↦ q.1 i a)
              (Fin.ext (by change 2 * (r.val / 2) + 1 = r.val; omega))
        · funext a; simp [dite_eq_right (show ¬(k - 1 + 1 < k) by omega)]
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  have hPos : MeasurePreserving ePos (EndpointVolume B)
      ((volume : Measure (Torus L)).prod (Measure.pi fun _ : Fin M ↦ (volume : Measure (Torus L)))) := by
    let idxP : Fin k ⊕ Fin k ≃ Unit ⊕ Fin M :=
      { toFun := Sum.elim (fun i ↦ .inr ⟨2 * i.val, by omega⟩)
          (fun i ↦ if h : i.val = 0 then .inl () else .inr ⟨2 * i.val - 1, by omega⟩)
        invFun := Sum.elim (fun _ ↦ .inr ⟨0, hk⟩)
          (fun r ↦ if h : r.val % 2 = 0 then .inl ⟨r.val / 2, by omega⟩ else .inr ⟨r.val / 2 + 1, by omega⟩)
        left_inv := by
          rintro (i | i)
          · simp [show (2 * i.val) % 2 = 0 by omega, show (2 * i.val) / 2 = i.val by omega]
          · by_cases hi : i.val = 0
            · have hi' : i = ⟨0, hk⟩ := Fin.ext hi; subst hi'; simp
            · simp only [Sum.elim_inr, dite_eq_right hi, dite_eq_right (show ¬(2 * i.val - 1) % 2 = 0 by omega)]
              exact congrArg Sum.inr (Fin.ext (by change (2 * i.val - 1) / 2 + 1 = i.val; omega))
        right_inv := by
          rintro (u | r)
          · cases u; simp
          · by_cases hr : r.val % 2 = 0
            · simp only [Sum.elim_inr, dite_eq_left hr, Sum.elim_inl]
              exact congrArg Sum.inr (Fin.ext (by change 2 * (r.val / 2) = r.val; omega))
            · simp only [Sum.elim_inr, dite_eq_right hr, dite_eq_right (show ¬(r.val / 2 + 1 = 0) by omega)]
              exact congrArg Sum.inr (Fin.ext (by change 2 * (r.val / 2 + 1) - 1 = r.val; omega)) }
    have h1 : MeasurePreserving (splitPi (A := Torus L) idxP).symm
        (EndpointVolume B) (Measure.pi fun _ : Unit ⊕ Fin M ↦ (volume : Measure (Torus L))) := by
      simpa only [EndpointVolume, volume_pi] using
        (measurePreserving_splitPi (volume : Measure (Torus L)) idxP).symm _
    have h3 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin M ↦ Torus L))
        (Measure.pi fun _ : Unit ⊕ Fin M ↦ (volume : Measure (Torus L)))
        ((Measure.pi fun _ : Unit ↦ (volume : Measure (Torus L))).prod
          (Measure.pi fun _ : Fin M ↦ (volume : Measure (Torus L)))) :=
      measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ Fin M ↦ (volume : Measure (Torus L)))
    have h4 : MeasurePreserving (fun f : Unit → Torus L ↦ f ())
        (Measure.pi fun _ : Unit ↦ (volume : Measure (Torus L))) (volume : Measure (Torus L)) :=
      measurePreserving_funUnique (volume : Measure (Torus L)) Unit
    have hComp := (h4.prod (MeasurePreserving.id _)).comp (h3.comp h1)
    have hEq : (Prod.map (fun f : Unit → Torus L ↦ f ()) id ∘
        MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin M ↦ Torus L) ∘
        (splitPi (A := Torus L) idxP).symm) = ePos := by
      funext p
      apply Prod.ext
      · rfl
      · funext r
        by_cases hr : r.val % 2 = 0 <;>
          simp [ePos, splitPi, idxP, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
            MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, hr]
    rwa [hEq] at hComp
  have hInt : MeasurePreserving eInt
      ((Measure.count : Measure (Direction B → ℤ)).prod Measure.count)
      ((Measure.pi fun _ : Fin M ↦ (Measure.count : Measure (Fin 3 → ℤ))).prod Measure.count) := by
    have hCountProd {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
        [MeasurableSingletonClass α] [MeasurableSingletonClass β] [Countable α] [Countable β] :
        ((Measure.count : Measure α).prod (Measure.count : Measure β)) = Measure.count := by
      apply Measure.ext_of_singleton
      intro p
      rw [show ({p} : Set (α × β)) = {p.1} ×ˢ {p.2} from (singleton_prod_singleton ..).symm,
        Measure.prod_prod, singleton_prod_singleton, Measure.count_singleton,
        Measure.count_singleton, Measure.count_singleton, mul_one]
    have hCountPi : Measure.pi (fun _ : Fin M ↦ (Measure.count : Measure (Fin 3 → ℤ))) = Measure.count := by
      apply Measure.ext_of_singleton
      intro f
      rw [Measure.count_singleton]
      rw [show ({f} : Set (Fin M → Fin 3 → ℤ)) = univ.pi (fun r ↦ {f r}) from by ext g; simp [funext_iff],
        Measure.pi_pi]
      simp
    rw [hCountProd (α := Direction B → ℤ) (β := Direction B → ℤ), hCountPi,
      hCountProd (α := Fin M → Fin 3 → ℤ) (β := Fin 3 → ℤ)]
    refine ⟨eInt.measurable, Measure.ext_of_singleton fun q ↦ ?_⟩
    rw [Measure.map_apply eInt.measurable (measurableSet_singleton q),
      show eInt ⁻¹' {q} = {eInt.symm q} from by ext p; exact eInt.toEquiv.eq_symm_apply.symm,
      Measure.count_singleton, Measure.count_singleton]
  have hZip : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (Torus L) (Fin 3 → ℤ) (Fin M)).symm
      ((Measure.pi fun _ : Fin M ↦ (volume : Measure (Torus L))).prod
        (Measure.pi fun _ : Fin M ↦ (Measure.count : Measure (Fin 3 → ℤ))))
      (Measure.pi fun _ : Fin M ↦ (volume : Measure (Torus L)).prod Measure.count) :=
    (measurePreserving_arrowProdEquivProdArrow (Torus L) (Fin 3 → ℤ) (Fin M)
      (fun _ ↦ volume) (fun _ ↦ Measure.count)).symm _
  have hInter : MeasurePreserving
      (fun p : (Torus L × (Fin M → Torus L)) × ((Fin M → Fin 3 → ℤ) × (Fin 3 → ℤ)) ↦
        ((p.1.1, (p.1.2, p.2.1)), p.2.2))
      (((volume : Measure (Torus L)).prod (Measure.pi fun _ : Fin M ↦ (volume : Measure (Torus L)))).prod
        ((Measure.pi fun _ : Fin M ↦ (Measure.count : Measure (Fin 3 → ℤ))).prod Measure.count))
      (((volume : Measure (Torus L)).prod
          ((Measure.pi fun _ : Fin M ↦ (volume : Measure (Torus L))).prod
            (Measure.pi fun _ : Fin M ↦ (Measure.count : Measure (Fin 3 → ℤ))))).prod
        (Measure.count : Measure (Fin 3 → ℤ))) := by
    let ν₁ := (volume : Measure (Torus L))
    let ν₂ := Measure.pi fun _ : Fin M ↦ (volume : Measure (Torus L))
    let ν₃ := Measure.pi fun _ : Fin M ↦ (Measure.count : Measure (Fin 3 → ℤ))
    let ν₄ := (Measure.count : Measure (Fin 3 → ℤ))
    have h1 := measurePreserving_prodAssoc ν₁ ν₂ (ν₃.prod ν₄)
    have h2 := (MeasurePreserving.id ν₁).prod ((measurePreserving_prodAssoc ν₂ ν₃ ν₄).symm _)
    have h3 := (measurePreserving_prodAssoc ν₁ (ν₂.prod ν₃) ν₄).symm _
    exact h3.comp (h2.comp h1)
  let rawMap : BaseEnd → (Torus L × (Fin M → Torus L × (Fin 3 → ℤ))) × (Fin 3 → ℤ) :=
    Prod.map (Prod.map id (MeasurableEquiv.arrowProdEquivProdArrow (Torus L) (Fin 3 → ℤ) (Fin M)).symm) id ∘
      (fun p : (Torus L × (Fin M → Torus L)) × ((Fin M → Fin 3 → ℤ) × (Fin 3 → ℤ)) ↦
        ((p.1.1, (p.1.2, p.2.1)), p.2.2)) ∘ Prod.map ePos eInt
  have hRaw : MeasurePreserving rawMap baseEndRef
      (((volume : Measure (Torus L)).prod
          (Measure.pi fun _ : Fin M ↦ (volume : Measure (Torus L)).prod Measure.count)).prod
        (Measure.count : Measure (Fin 3 → ℤ))) :=
    (((MeasurePreserving.id _).prod hZip).prod (MeasurePreserving.id _)).comp
      (hInter.comp (hPos.prod hInt))
  -- 3. Unfold the `M` edges and shift the closing winding.
  have hUnfoldPair : MeasurePreserving
      (fun p : Torus L × (Fin M → Torus L × (Fin 3 → ℤ)) ↦ (p.1, unfoldAlt L M false p.1 p.2))
      ((volume : Measure (Torus L)).prod
        (Measure.pi fun _ : Fin M ↦ (volume : Measure (Torus L)).prod Measure.count))
      ((volume : Measure (Torus L)).prod (volume : Measure (Fin M → Fin 3 → ℝ))) := by
    change MeasurePreserving
      (fun p : Torus L × (Fin M → Torus L × (Fin 3 → ℤ)) ↦ (id p.1, unfoldAlt L M false p.1 p.2)) _ _
    apply (MeasurePreserving.id (volume : Measure (Torus L))).skew_product
      (g := fun x q ↦ unfoldAlt L M false x q)
    · exact measurable_unfoldAlt L M false
    · exact Filter.Eventually.of_forall fun x ↦ (unfoldAlt_preserving L M false x).map_eq
  let closingShift (p : Torus L × (Fin M → Fin 3 → ℝ)) (a : Fin 3) : ℤ :=
    windingOfDisp L (p.1 a + ((∑ r : Fin M, p.2 r a : ℝ) : AddCircle L.val)) (p.1 a) (-∑ r : Fin M, p.2 r a)
  have hShiftMeas : Measurable closingShift := by
    refine measurable_pi_iff.mpr fun a ↦ ?_
    have hS : Measurable (fun p : Torus L × (Fin M → Fin 3 → ℝ) ↦ ∑ r : Fin M, p.2 r a) :=
      Finset.measurable_fun_sum _ fun r _ ↦ (measurable_pi_apply a).comp ((measurable_pi_apply r).comp measurable_snd)
    have hX : Measurable (fun p : Torus L × (Fin M → Fin 3 → ℝ) ↦ p.1 a) :=
      (measurable_pi_apply a).comp measurable_fst
    let g (p : Torus L × (Fin M → Fin 3 → ℝ)) : (AddCircle L.val × AddCircle L.val) × ℝ :=
      ((p.1 a + ((∑ r : Fin M, p.2 r a : ℝ) : AddCircle L.val), p.1 a), -∑ r : Fin M, p.2 r a)
    have hg : Measurable g := ((hX.add (AddCircle.measurable_mk'.comp hS)).prodMk hX).prodMk hS.neg
    exact (measurable_windingOfDisp L).comp hg
  have hCountSub (c : Fin 3 → ℤ) :
      MeasurePreserving (fun n : Fin 3 → ℤ ↦ n - c) Measure.count Measure.count := by
    refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun m ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton m),
      show (fun n : Fin 3 → ℤ ↦ n - c) ⁻¹' {m} = {m + c} from by ext n; simp [sub_eq_iff_eq_add],
      Measure.count_singleton, Measure.count_singleton]
  have hShiftPres : MeasurePreserving
      (fun p : (Torus L × (Fin M → Fin 3 → ℝ)) × (Fin 3 → ℤ) ↦ (p.1, p.2 - closingShift p.1))
      (((volume : Measure (Torus L)).prod (volume : Measure (Fin M → Fin 3 → ℝ))).prod Measure.count)
      (((volume : Measure (Torus L)).prod (volume : Measure (Fin M → Fin 3 → ℝ))).prod Measure.count) := by
    change MeasurePreserving
      (fun p : (Torus L × (Fin M → Fin 3 → ℝ)) × (Fin 3 → ℤ) ↦ (id p.1, p.2 - closingShift p.1)) _ _
    apply (MeasurePreserving.id _).skew_product (g := fun u n ↦ n - closingShift u)
    · exact measurable_snd.sub (hShiftMeas.comp measurable_fst)
    · exact Filter.Eventually.of_forall fun u ↦ (hCountSub (closingShift u)).map_eq
  -- 4. Combine with `splitLoop` and `reorg`.
  let splitLoop : LoopPathSample B → BaseEnd × (CoordinatePaths k × CoordinatePaths k) :=
    fun p ↦ ((p.1, (p.2.1.1, p.2.2.1)), (p.2.1.2, p.2.2.2))
  have hSplitLoop : MeasurePreserving splitLoop (loopPathReference B)
      (baseEndRef.prod ((coordinateBridge k).prod (coordinateBridge k))) := by
    let μE := EndpointVolume B
    let μZ := (Measure.count : Measure (Direction B → ℤ))
    let μB := coordinateBridge k
    have h1 := measurePreserving_interleaveProducts μZ μB μZ μB
    have h2 := (measurePreserving_prodAssoc μE (μZ.prod μZ) (μB.prod μB)).symm _
    exact h2.comp ((MeasurePreserving.id μE).prod h1)
  let reorg : ((Torus L × (Fin M → Fin 3 → ℝ)) × (Fin 3 → ℤ)) × (Fin (M + 1) → Fin 3 → C(Time, ℝ)) →
      ChainOmega L M × (Fin 3 → ℤ) :=
    fun p ↦ ((p.1.1.1, (p.1.1.2, p.2)), p.1.2)
  have hReorg : MeasurePreserving reorg
      ((((volume : Measure (Torus L)).prod (volume : Measure (Fin M → Fin 3 → ℝ))).prod
          (Measure.count : Measure (Fin 3 → ℤ))).prod
        (Measure.pi (fun _ : Fin (M + 1) ↦ Measure.pi (fun _ : Fin 3 ↦ bridgeLaw))))
      ((chainOmegaRef L M).prod (Measure.count : Measure (Fin 3 → ℤ))) := by
    let ν₁ := (volume : Measure (Torus L))
    let ν₂ := (volume : Measure (Fin M → Fin 3 → ℝ))
    let ν₃ := (Measure.count : Measure (Fin 3 → ℤ))
    let ν₄ := Measure.pi (fun _ : Fin (M + 1) ↦ Measure.pi (fun _ : Fin 3 ↦ bridgeLaw))
    let _ : IsProbabilityMeasure ν₄ := by unfold ν₄; infer_instance
    let _ : SFinite ν₁ := by unfold ν₁; infer_instance
    let _ : SFinite ν₂ := by unfold ν₂; infer_instance
    let _ : SFinite (ν₁.prod ν₂) := inferInstance
    let _ : SFinite (ν₂.prod ν₄) := inferInstance
    have h1 := measurePreserving_prodAssoc (ν₁.prod ν₂) ν₃ ν₄
    have h2 := (MeasurePreserving.id (ν₁.prod ν₂)).prod
      (Measure.measurePreserving_swap (μ := ν₃) (ν := ν₄))
    have h3 := (measurePreserving_prodAssoc (ν₁.prod ν₂) ν₄ ν₃).symm _
    have h4 := (measurePreserving_prodAssoc ν₁ ν₂ ν₄).prod (MeasurePreserving.id ν₃)
    exact h4.comp (h3.comp (h2.comp h1))
  have hEndAll := hShiftPres.comp
    ((hUnfoldPair.prod (MeasurePreserving.id (Measure.count : Measure (Fin 3 → ℤ)))).comp hRaw)
  have hComp := hReorg.comp ((hEndAll.prod hNoise).comp hSplitLoop)
  have hEq : (reorg ∘ Prod.map ((fun p : (Torus L × (Fin M → Fin 3 → ℝ)) × (Fin 3 → ℤ) ↦
      (p.1, p.2 - closingShift p.1)) ∘ Prod.map (fun p : Torus L × (Fin M → Torus L × (Fin 3 → ℤ)) ↦
      (p.1, unfoldAlt L M false p.1 p.2)) id ∘ rawMap) eNoise ∘ splitLoop) = loopSampleToChain b hk := by
    funext p
    have hRawVal : (rawMap (splitLoop p).1).1.1 = p.1.2 ⟨0, hk⟩ ∧
        (∀ r : Fin M, (rawMap (splitLoop p).1).1.2 r =
          if h : r.val % 2 = 0 then
            (p.1.1 (⟨r.val / 2, by omega⟩ : Fin k), fun a ↦ p.2.1.1 ((⟨r.val / 2, by omega⟩ : Fin k), a))
          else
            (p.1.2 (⟨r.val / 2 + 1, by omega⟩ : Fin k), fun a ↦ p.2.2.1 ((⟨r.val / 2, by omega⟩ : Fin k), a))) ∧
        (rawMap (splitLoop p).1).2 = fun a ↦ p.2.2.1 ((⟨k - 1, by omega⟩ : Fin k), a) := by
      refine ⟨rfl, fun r ↦ ?_, rfl⟩
      change ((if h : r.val % 2 = 0 then p.1.1 (⟨r.val / 2, by omega⟩ : Fin k)
          else p.1.2 (⟨r.val / 2 + 1, by omega⟩ : Fin k)),
        fun a ↦ if h : r.val % 2 = 0 then p.2.1.1 ((⟨r.val / 2, by omega⟩ : Fin k), a)
          else p.2.2.1 ((⟨r.val / 2, by omega⟩ : Fin k), a)) = _
      by_cases hr : r.val % 2 = 0 <;> simp [hr]
    have hz : ∀ r : Fin M, unfoldAlt L M false (rawMap (splitLoop p).1).1.1
        (rawMap (splitLoop p).1).1.2 r = (loopSampleToChain b hk p).1.2.1 r := by
      intro r
      rw [unfoldAlt_apply L M false _ _ r]
      funext a
      by_cases hr : r.val % 2 = 0
      · have hpar : xor false (decide (r.val % 2 = 1)) = false := by
          simp [show ¬(r.val % 2 = 1) by omega]
        rw [hpar, hRawVal.2.1 r, dite_eq_left hr]
        by_cases hr0 : r.val = 0
        · rw [dite_eq_left hr0, hRawVal.1]
          simp only [stepLift, loopSampleToChain, dite_eq_left hr]
          change -(liftedCoordinate L (p.1.2 ⟨0, hk⟩ a - p.1.1 (⟨r.val / 2, by omega⟩ : Fin k) a) +
              (p.2.1.1 ((⟨r.val / 2, by omega⟩ : Fin k), a) : ℝ) * L.val) =
            -(liftedCoordinate L (p.1.2 (⟨r.val / 2, by omega⟩ : Fin k) a - p.1.1 (⟨r.val / 2, by omega⟩ : Fin k) a) +
              (p.2.1.1 ((⟨r.val / 2, by omega⟩ : Fin k), a) : ℝ) * L.val)
          rw [show (⟨r.val / 2, by omega⟩ : Fin k) = ⟨0, hk⟩ from
            Fin.ext (by change r.val / 2 = 0; omega)]
        · rw [dite_eq_right hr0, hRawVal.2.1 ⟨r.val - 1, by omega⟩,
            dite_eq_right (show ¬((r.val - 1) % 2 = 0) by omega)]
          simp only [stepLift, loopSampleToChain, dite_eq_left hr]
          change -(liftedCoordinate L (p.1.2 (⟨(r.val - 1) / 2 + 1, by omega⟩ : Fin k) a -
                p.1.1 (⟨r.val / 2, by omega⟩ : Fin k) a) +
              (p.2.1.1 ((⟨r.val / 2, by omega⟩ : Fin k), a) : ℝ) * L.val) =
            -(liftedCoordinate L (p.1.2 (⟨r.val / 2, by omega⟩ : Fin k) a - p.1.1 (⟨r.val / 2, by omega⟩ : Fin k) a) +
              (p.2.1.1 ((⟨r.val / 2, by omega⟩ : Fin k), a) : ℝ) * L.val)
          rw [show (⟨(r.val - 1) / 2 + 1, by omega⟩ : Fin k) = ⟨r.val / 2, by omega⟩ from
            Fin.ext (by change (r.val - 1) / 2 + 1 = r.val / 2; omega)]
      · have hpar : xor false (decide (r.val % 2 = 1)) = true := by
          simp [show r.val % 2 = 1 by omega]
        have hr0 : r.val ≠ 0 := by omega
        have hprev : (r.val - 1) % 2 = 0 := by omega
        have hrlt : r.val < 2 * k - 1 := r.isLt
        have hrot : finRotate k (⟨r.val / 2, by omega⟩ : Fin k) = ⟨r.val / 2 + 1, by omega⟩ :=
          Fin.ext (finRotate_val_of_lt (⟨r.val / 2, by omega⟩ : Fin k) (by change r.val / 2 + 1 < k; omega))
        rw [hpar, dite_eq_right hr0, hRawVal.2.1 r, dite_eq_right hr,
          hRawVal.2.1 ⟨r.val - 1, by omega⟩, dite_eq_left hprev]
        simp only [stepLift, loopSampleToChain, dite_eq_right hr]
        have hrel : relabelConfiguration B (finRotate k) p.1.2 (⟨r.val / 2, by omega⟩ : Fin k) a =
            p.1.2 (finRotate k (⟨r.val / 2, by omega⟩ : Fin k)) a :=
          congrFun (relabelConfiguration_apply B (finRotate k) p.1.2 _) a
        change liftedCoordinate L (p.1.2 (⟨r.val / 2 + 1, by omega⟩ : Fin k) a -
            p.1.1 (⟨(r.val - 1) / 2, by omega⟩ : Fin k) a) + (p.2.2.1 ((⟨r.val / 2, by omega⟩ : Fin k), a) : ℝ) * L.val =
          liftedCoordinate L (relabelConfiguration B (finRotate k) p.1.2 (⟨r.val / 2, by omega⟩ : Fin k) a -
            p.1.1 (⟨r.val / 2, by omega⟩ : Fin k) a) + (p.2.2.1 ((⟨r.val / 2, by omega⟩ : Fin k), a) : ℝ) * L.val
        rw [hrel, hrot]
        rw [show (⟨(r.val - 1) / 2, by omega⟩ : Fin k) = ⟨r.val / 2, by omega⟩ from
          Fin.ext (by change (r.val - 1) / 2 = r.val / 2; omega)]
    apply Prod.ext
    · apply Prod.ext
      · exact hRawVal.1
      · apply Prod.ext
        · exact funext hz
        · rfl
    · funext a
      have hMpos : 0 < M := by omega
      have hEndSum := unfoldAlt_sum L M false (rawMap (splitLoop p).1).1.1
        (rawMap (splitLoop p).1).1.2 hMpos a
      have hLastPos : ((rawMap (splitLoop p).1).1.2 ⟨M - 1, by omega⟩).1 = p.1.1 (⟨k - 1, by omega⟩ : Fin k) := by
        rw [hRawVal.2.1 ⟨M - 1, by omega⟩, dite_eq_left (show (M - 1) % 2 = 0 by omega)]
        exact congrArg p.1.1 (Fin.ext (by change (M - 1) / 2 = k - 1; omega))
      rw [hLastPos] at hEndSum
      change (rawMap (splitLoop p).1).2 a -
          closingShift ((rawMap (splitLoop p).1).1.1, unfoldAlt L M false (rawMap (splitLoop p).1).1.1
            (rawMap (splitLoop p).1).1.2) a =
        p.2.2.1 ((⟨k - 1, by omega⟩ : Fin k), a) -
          windingOfDisp L (p.1.1 (⟨k - 1, by omega⟩ : Fin k) a) (p.1.2 ⟨0, hk⟩ a)
            (-∑ r, (loopSampleToChain b hk p).1.2.1 r a)
      rw [hRawVal.2.2]
      congr 1
      unfold closingShift
      change windingOfDisp L ((rawMap (splitLoop p).1).1.1 a +
          ((∑ r, unfoldAlt L M false _ _ r a : ℝ) : AddCircle L.val))
          ((rawMap (splitLoop p).1).1.1 a) (-∑ r, unfoldAlt L M false _ _ r a) = _
      have hZsum : (∑ r, unfoldAlt L M false (rawMap (splitLoop p).1).1.1 (rawMap (splitLoop p).1).1.2 r a) =
          ∑ r, (loopSampleToChain b hk p).1.2.1 r a :=
        Finset.sum_congr rfl (fun r _ ↦ congrFun (hz r) a)
      rw [hEndSum, hZsum, hRawVal.1]
  rwa [hEq] at hComp

end
end BoseEinstein
