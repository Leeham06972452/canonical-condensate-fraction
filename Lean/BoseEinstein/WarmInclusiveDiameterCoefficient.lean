import BoseEinstein.WarmInclusiveDiameterBranchSum
import BoseEinstein.WarmInclusiveBathFubini

/-! # The canonical inclusive coefficient after simultaneous window removal -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment
open scoped Classical ENNReal

noncomputable section

/-- The canonical branch estimate uses the same deterministically ordered
bath roots and permutation as the factorial count. -/
theorem wholePeriodDiameterBranchWeight_le_rawBathSplice
    (b : Box) (v : Interaction) (T : Temperature) (σ : Equiv.Perm (Fin b.particles)) (k : ℕ)
    (S : Finset (Fin b.particles))
    (hCuts : Function.Injective (fun q : S × Fin (2 * halfPieces k + 1) ↦ wholeCut σ k q.1.val q.2.val))
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (R : ℝ) (α : Icc (0 : ℝ) 1) {n : ℕ} :
    let C := wholePeriodCenteredCollection σ k S hCuts
    let hInclusive := wholePeriodCenteredCollection_inclusive σ k S hCuts
    ∀ (a : Fin n ≃ C.starts),
      let p := C.openFamily a hInclusive
      wholePeriodDiameterBranchWeight b v T A k R α σ S ≤
        wholePeriodOpenBathSplice (b.withParticles (b.particles - n * halfPieces k)) v T p.rawRoot
          (p.rawPerm C.length_pos) (Function.uncurry (wholePeriodCenteredPinMass b.side T k A R α)) := by
  intro C hInclusive a p
  have hCard : C.starts.card = n := by simpa using (Fintype.card_congr a).symm
  subst n
  let e := C.nativeRoot a hInclusive
  let τ := C.nativePerm a hInclusive
  let K := Function.uncurry (wholePeriodCenteredPinMass b.side T k A R α)
  let B := b.withParticles (b.particles - C.starts.card * halfPieces k)
  have hHit (j : Fin B.particles) (i : Fin C.starts.card) (h : τ j = e i) :
      σ (C.labelSplit (.inl j)) = (a i).val :=
    C.closing_labelSplit_of_nativePerm_eq_root a hInclusive i j h
  have hMiss (j : Fin B.particles) (h : τ j ∉ Set.range e) :
      σ (C.labelSplit (.inl j)) = C.labelSplit (.inl (τ j)) :=
    C.closing_labelSplit_of_nativePerm_not_root a hInclusive j (fun ⟨i, hi⟩ ↦ h ⟨i, hi.symm⟩)
  have h := lintegral_fixedPermutationLoopMeasure_centeredMarkWeights_le_openBathSplice
    b v T σ k S hCuts hA R α a e τ (C.labelSplit_nativeRoot a hInclusive) hHit hMiss
  have hProd (q : LoopPathSample b) :
      (∏ x : S, wholePeriodMarkPieceWeight b.side k A R α
        (canonicalWholePeriodMarkPieces b T k x.val (σ, q))) =
      ∏ i ∈ S, wholePeriodMarkPieceWeight b.side k A R α
        (canonicalWholePeriodMarkPieces b T k i (σ, q)) := by
    exact (Finset.prod_subtype S (fun _ ↦ Iff.rfl) (fun i ↦
      wholePeriodMarkPieceWeight b.side k A R α (canonicalWholePeriodMarkPieces b T k i (σ, q)))).symm
  simp_rw [hProd] at h
  change wholePeriodDiameterBranchWeight b v T A k R α σ S ≤ wholePeriodOpenBathSplice B v T e τ K at h
  have hChange := wholePeriodOpenBathSplice_relabel B v T e τ (C.nativeToRaw a hInclusive) K
  rw [C.nativeToRaw_root a hInclusive, C.nativeToRaw_perm a hInclusive] at hChange
  exact h.trans_eq hChange.symm

end
end BoseEinstein
