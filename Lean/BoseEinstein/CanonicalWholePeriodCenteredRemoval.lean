import BoseEinstein.CanonicalWholePeriodHalfReroot
import BoseEinstein.CanonicalWholePeriodSegmentRemoval
import BoseEinstein.CanonicalWholePeriodMarkDiameterTail

/-! Deleting selected chronological legs from the shifted canonical origin. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener MarkedSegment
open scoped ENNReal

open private wholePeriodCutVertex from BoseEinstein.MarkedSegmentWholePeriodExtraction

noncomputable section

/-- The incoming anchor label of the centered window on the shifted cut. -/
def wholePeriodCenteredStart {ι : Type*} (σ : Equiv.Perm ι) (k : ℕ) : Equiv.Perm ι :=
  σ⁻¹ ^ (k + 1)

private theorem wholeCut_centeredStart {ι : Type*} (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (n : ℕ) :
    wholeCut σ k x n = (n % 2, (σ ^ ((n + 1) / 2)) (wholePeriodCenteredStart σ k x)) := by
  unfold wholeCut wholePeriodCenteredStart
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply]
  rw [(Commute.inv_left_self σ |>.pow_pow (k + 1) ((n + 1) / 2)).eq]

/-- The phase-zero positions of the rerooted array align with the even
half-period pieces of the original centered window. -/
theorem wholePeriodPieceSlot_even_centeredStart {ι : Type*} (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (j : ℕ) :
    wholePeriodPieceSlot σ k x (2 * j) = (false, (σ ^ j) (wholePeriodCenteredStart σ k x)) := by
  rw [wholePeriodPieceSlot, wholeCut_centeredStart]
  have h₁ : (2 * j) % 2 = 0 := by omega
  have h₂ : (2 * j + 1) / 2 = j := by omega
  simp [wholePeriodCutVertex, h₁, h₂]

/-- The following odd half-period piece is the rerooted second branch
of the same selected leg. -/
theorem wholePeriodPieceSlot_odd_centeredStart {ι : Type*} (σ : Equiv.Perm ι) (k : ℕ) (x : ι) (j : ℕ) :
    wholePeriodPieceSlot σ k x (2 * j + 1) = (true, σ ((σ ^ j) (wholePeriodCenteredStart σ k x))) := by
  rw [wholePeriodPieceSlot, wholeCut_centeredStart]
  have h₁ : (2 * j + 1) % 2 = 1 := by omega
  have h₂ : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  rw [h₂, pow_succ', Equiv.Perm.mul_apply]
  simp [wholePeriodCutVertex, h₁]

/-- Inclusive disjoint centered cut addresses yield an actual
whole-period deletion collection based at the incoming anchors. -/
def wholePeriodCenteredCollection {ι : Type*} (σ : Equiv.Perm ι) (k : ℕ) (S : Finset ι)
    (hCuts : Function.Injective (fun q : S × Fin (2 * halfPieces k + 1) ↦
      wholeCut σ k q.1.val q.2.val)) : WholePeriodCollection σ (halfPieces k) where
  starts := S.map (wholePeriodCenteredStart σ k).toEmbedding
  length_pos := by unfold halfPieces; omega
  leg_injective := by
    let E := Finset.equivMap (wholePeriodCenteredStart σ k).toEmbedding S
    rintro ⟨a, j⟩ ⟨b, l⟩ h
    obtain ⟨x, rfl⟩ := E.surjective a
    obtain ⟨y, rfl⟩ := E.surjective b
    let i₁ : Fin (2 * halfPieces k + 1) := ⟨2 * j.val, by have := j.isLt; omega⟩
    let i₂ : Fin (2 * halfPieces k + 1) := ⟨2 * l.val, by have := l.isLt; omega⟩
    have hFirst (j : ℕ) : (2 * j) % 2 = 0 := by omega
    have hIndex (j : ℕ) : (2 * j + 1) / 2 = j := by omega
    have he : wholeCut σ k x.val i₁.val = wholeCut σ k y.val i₂.val := by
      rw [wholeCut_centeredStart, wholeCut_centeredStart]
      simp only [i₁, i₂, hFirst, hIndex]
      exact Prod.ext rfl h
    have hPair := @hCuts (x, i₁) (y, i₂) he
    have hx := congrArg Prod.fst hPair
    have hj : 2 * j.val = 2 * l.val := congrArg (fun q : S × Fin (2 * halfPieces k + 1) ↦ q.2.val) hPair
    have hjEq : j = l := Fin.ext (by omega)
    exact Prod.ext (congrArg E hx) hjEq

@[simp] theorem wholePeriodCenteredCollection_card {ι : Type*} (σ : Equiv.Perm ι) (k : ℕ) (S : Finset ι)
    (hCuts : Function.Injective (fun q : S × Fin (2 * halfPieces k + 1) ↦
      wholeCut σ k q.1.val q.2.val)) : (wholePeriodCenteredCollection σ k S hCuts).starts.card = S.card :=
  Finset.card_map _

private theorem fixedTwoCutLoopMeasure_refl_first (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) :
    fixedTwoCutLoopMeasure b v t (Equiv.refl _) σ = fixedPermutationLoopMeasure b v t σ := by
  have hId (x : Configuration b) : relabelConfiguration b (Equiv.refl _) x = x := by ext; simp
  unfold fixedTwoCutLoopMeasure fixedPermutationLoopMeasure loopSampleWeight
  simp only [hId, Prod.eta]

/-- The physical chronological slots use the two actual branches, with
the first branch reversed to read forward in time. -/
theorem fixedTwoCutChronologicalPaths_refl_slot (b : Box) (d : {t : ℝ // 0 < t})
    (σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b)
    (c : Bool) (i : Fin b.particles) (s : Time) (j : Fin 1) :
    (fixedTwoCutChronologicalPaths b d (Equiv.refl _) σ p).2 (c, i) s j =
      if c then loopBranchPath b d.val p.1 p.2.1 (reverseTime s) i
      else loopBranchPath b d.val (p.1.1, relabelConfiguration b σ p.1.2) p.2.2 s i := by
  have hId : relabelConfiguration b (Equiv.refl _) p.1.2 = p.1.2 := by ext; simp
  unfold fixedTwoCutChronologicalPaths fixedTwoCutChainArrays
  rw [fixedTwoCutBranchPaths_eq, hId]
  cases c <;> rfl

/-- For a centered mark the original elementary piece is read from
the exact leg and branch assigned by the shifted deletion coordinates. -/
theorem canonicalWholePeriodMarkPieces_eq_centeredRemoval_slot (b : Box) (T : Temperature)
    (σ : Equiv.Perm (Fin b.particles)) (k : ℕ) (S : Finset (Fin b.particles))
    (hCuts : Function.Injective (fun q : S × Fin (2 * halfPieces k + 1) ↦
      wholeCut σ k q.1.val q.2.val)) (x : S) (n : Fin (2 * halfPieces k)) (p : LoopPathSample b) :
    let d : {t : ℝ // 0 < t} := ⟨T.val⁻¹ / 2, div_pos (inv_pos.mpr T.property) (by norm_num)⟩
    let C := wholePeriodCenteredCollection σ k S hCuts
    let a : C.starts := Finset.equivMap (wholePeriodCenteredStart σ k).toEmbedding S x
    let j : Fin (halfPieces k) := ⟨n.val / 2, by have := n.isLt; omega⟩
    let i := C.labelSplit (.inr (C.legIndex a j))
    wholePeriodHalfRerootPaths b σ (fixedTwoCutChronologicalPaths b d (Equiv.refl _) σ p).2
        (decide (n.val % 2 = 0), i) =
      canonicalWholePeriodMarkPieces b T k x.val (σ, p) n := by
  intro d C a j i
  have hi : i = (σ ^ j.val) (wholePeriodCenteredStart σ k x.val) :=
    C.labelSplit_legIndex a j
  have hJ : 2 * j.val ≤ n.val := by dsimp [j]; omega
  apply ContinuousMap.ext
  intro s
  funext u
  rw [wholePeriodHalfRerootPaths_apply, hi]
  by_cases hn : n.val % 2 = 0
  · have hn' : n.val = 2 * j.val := by dsimp [j]; omega
    have hSlot := wholePeriodPieceSlot_even_centeredStart σ k x.val j.val
    rw [← hn'] at hSlot
    simp only [hn, decide_true]
    rw [show wholePeriodHalfStep σ (Equiv.refl _) (Equiv.refl _)
      (true, (σ ^ j.val) (wholePeriodCenteredStart σ k x.val)) =
        (false, (σ ^ j.val) (wholePeriodCenteredStart σ k x.val)) from rfl]
    rw [fixedTwoCutChronologicalPaths_refl_slot]
    change _ = canonicalWholePeriodChronologicalPiece b T k x.val (σ, p) n s
    simp only [canonicalWholePeriodChronologicalPiece, hSlot, Bool.not_false, Bool.false_eq_true, ite_false]
    rfl
  · have hn' : n.val = 2 * j.val + 1 := by dsimp [j]; omega
    have hSlot := wholePeriodPieceSlot_odd_centeredStart σ k x.val j.val
    rw [← hn'] at hSlot
    simp only [hn, decide_false]
    rw [show wholePeriodHalfStep σ (Equiv.refl _) (Equiv.refl _)
      (false, (σ ^ j.val) (wholePeriodCenteredStart σ k x.val)) =
        (true, σ ((σ ^ j.val) (wholePeriodCenteredStart σ k x.val))) from rfl]
    rw [fixedTwoCutChronologicalPaths_refl_slot]
    change _ = canonicalWholePeriodChronologicalPiece b T k x.val (σ, p) n s
    simp only [canonicalWholePeriodChronologicalPiece, hSlot, Bool.not_true, ite_true]
    rfl

/-- Removing the selected whole legs at the shifted cut bounds any
nonnegative joint test of the original chronological slots that these
legs read. The endpoint integral retains both the free deleted bridges
and the off-diagonal interacting bath kernel. -/
theorem lintegral_fixedTwoCutLoopMeasure_removeCenteredWholePeriods (b : Box) (v : Interaction)
    (d : {t : ℝ // 0 < t}) {length : ℕ} {σ : Equiv.Perm (Fin b.particles)}
    (C : WholePeriodCollection σ length)
    {f : WholePeriodPathArray (b.withParticles (C.starts.card * length)) → ℝ≥0∞} (hf : Measurable f) :
    let m := C.starts.card * length
    let B := b.withParticles m
    let a := b.particles - m
    let E := splitCycleConfiguration b C.labelSplit
    let J (j : Fin m) := C.labelSplit (.inr j)
    let P := fixedTwoCutChronologicalPaths b d (Equiv.refl _) σ
    let R := wholePeriodHalfRerootPaths b σ
    let F (w : ConfigurationPath m b.side × ConfigurationPath m b.side) :=
      f (wholePeriodChronologicalPaths B ((openArmSingletonPathEquiv B) w.1, (openArmSingletonPathEquiv B) w.2))
    (∫⁻ p, f (fun q ↦ R (P p).2 (q.1, J q.2)) ∂fixedPermutationLoopMeasure b v d.val σ) ≤
      ∫⁻ y : Configuration b, let y' := E (relabelConfiguration b σ y)
        wholePeriodBathEndpointKernel (b.withParticles a) v d.val (E y).1 y'.1 *
          ∫⁻ z, wholePeriodRemovedEndpointWeight B d.val (E y).2 y'.2 z F := by
  intro m B a E J P R F
  let test (p : LabelledEndpoints b × WholePeriodPathArray b) : ℝ≥0∞ :=
    f (fun q ↦ p.2 (q.1, J q.2))
  have hTest : Measurable test := hf.comp
    (measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply (q.1, J q.2)).comp measurable_snd)
  have hShift := lintegral_fixedTwoCutLoopMeasure_halfReroot b v d σ hTest
  simp only [fixedTwoCutLoopMeasure_refl_first] at hShift
  change (∫⁻ p, f (fun q ↦ R (P p).2 (q.1, J q.2)) ∂fixedPermutationLoopMeasure b v d.val σ) =
    ∫⁻ p, test (P p) ∂fixedPermutationLoopMeasure b v d.val σ at hShift
  rw [hShift]
  have hF : Measurable F := hf.comp ((measurable_wholePeriodChronologicalPaths B).comp
    ((openArmSingletonPathEquiv B).measurable.prodMap (openArmSingletonPathEquiv B).measurable))
  have hRead (p : LoopPathSample b) : test (P p) =
      F (restrictConfigurationPath b J (loopBranchPath b d.val p.1 p.2.1),
        restrictConfigurationPath b J (loopBranchPath b d.val (p.1.1, relabelConfiguration b σ p.1.2) p.2.2)) := by
    apply congrArg f
    funext q
    apply ContinuousMap.ext
    intro s
    funext j
    change (P p).2 (q.1, J q.2) s j = _
    rw [fixedTwoCutChronologicalPaths_refl_slot]
    rcases q with ⟨c, i⟩
    cases c <;> rfl
  simp_rw [hRead]
  exact lintegral_fixedPermutationLoopMeasure_removeWholePeriodCollection_endpoint b v d.property.le C hF

/-- The physical centered marking weight on a fixed collection has the
endpoint deletion bound, with a product of marked segment weights on
the free deleted branches as the remaining observable. -/
theorem lintegral_fixedPermutationLoopMeasure_centeredMarkWeights_le (b : Box) (v : Interaction)
    (T : Temperature) (σ : Equiv.Perm (Fin b.particles)) (k : ℕ) (S : Finset (Fin b.particles))
    (hCuts : Function.Injective (fun q : S × Fin (2 * halfPieces k + 1) ↦
      wholeCut σ k q.1.val q.2.val)) {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (R : ℝ) (α : Set.Icc (0 : ℝ) 1) :
    let d : {t : ℝ // 0 < t} := ⟨T.val⁻¹ / 2, div_pos (inv_pos.mpr T.property) (by norm_num)⟩
    let C := wholePeriodCenteredCollection σ k S hCuts
    let m := C.starts.card * halfPieces k
    let B := b.withParticles m
    let a := b.particles - m
    let E := splitCycleConfiguration b C.labelSplit
    let slot (x : S) (n : Fin (2 * halfPieces k)) : Bool × Fin m :=
      let j : Fin (halfPieces k) := ⟨n.val / 2, by have := n.isLt; omega⟩
      (decide (n.val % 2 = 0), C.legIndex (Finset.equivMap (wholePeriodCenteredStart σ k).toEmbedding S x) j)
    let F (w : ConfigurationPath m b.side × ConfigurationPath m b.side) :=
      let paths := wholePeriodChronologicalPaths B ((openArmSingletonPathEquiv B) w.1, (openArmSingletonPathEquiv B) w.2)
      ∏ x : S, wholePeriodMarkPieceWeight b.side k A R α (fun n ↦ paths (slot x n))
    (∫⁻ p, ∏ x : S, wholePeriodMarkPieceWeight b.side k A R α (canonicalWholePeriodMarkPieces b T k x.val (σ, p))
      ∂fixedPermutationLoopMeasure b v d.val σ) ≤
      ∫⁻ y : Configuration b, let y' := E (relabelConfiguration b σ y)
        wholePeriodBathEndpointKernel (b.withParticles a) v d.val (E y).1 y'.1 *
          ∫⁻ z, wholePeriodRemovedEndpointWeight B d.val (E y).2 y'.2 z F := by
  intro d C m B a E slot F
  let f (p : WholePeriodPathArray B) :=
    ∏ x : S, wholePeriodMarkPieceWeight b.side k A R α (fun n ↦ p (slot x n))
  have hf : Measurable f := Finset.measurable_fun_prod _ fun x _ ↦
    (measurable_wholePeriodMarkPieceWeight b.side k hA R α).comp
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (slot x n))
  have hBound := lintegral_fixedTwoCutLoopMeasure_removeCenteredWholePeriods b v d C hf
  refine le_trans (le_of_eq (lintegral_congr fun p ↦ ?_)) hBound
  apply Finset.prod_congr rfl
  intro x _
  apply congrArg (wholePeriodMarkPieceWeight b.side k A R α)
  funext n
  exact (canonicalWholePeriodMarkPieces_eq_centeredRemoval_slot b T σ k S hCuts x n p).symm

end
end BoseEinstein
