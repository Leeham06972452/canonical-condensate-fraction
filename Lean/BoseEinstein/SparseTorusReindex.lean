import BoseEinstein.SparseSiteTorusEnvelope

/-! # Reindexing a finite list of sparse centers -/

namespace BoseEinstein

open scoped ENNReal

noncomputable section

theorem sparseTorusEnvelopeReal_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : SideLength) (r : ℝ) (z : ι → Torus L) (e : κ ≃ ι) :
    sparseTorusEnvelopeReal L r (z ∘ e) = sparseTorusEnvelopeReal L r z := by
  funext x
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

theorem sparseTorusGrowth_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : SideLength) (z : ι → Torus L) (e : κ ≃ ι) (r K : ℝ) (A : ℝ≥0∞) (ν : ℝ) :
    SparseTorusGrowth L (z ∘ e) r K A ν ↔ SparseTorusGrowth L z r K A ν := by
  classical
  unfold SparseTorusGrowth
  have hCard (x : Torus L) (R : ℝ) :
      (Finset.univ.filter (fun i : κ ↦ torusDistance L x ((z ∘ e) i) ≤ R)).card =
        (Finset.univ.filter (fun i : ι ↦ torusDistance L x (z i) ≤ R)).card := by
    simp only [Finset.card_filter]
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  simp only [hCard]

end
end BoseEinstein
