import BoseEinstein.WarmInclusiveSegmentCollection
import BoseEinstein.CanonicalWholePeriodDisjointCoefficient
import BoseEinstein.CanonicalWholePeriodCenteredRemoval
import BoseEinstein.MarkedSegmentCanonicalDominationCombinatorics

/-! # Counting all orders of each physical centered family -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

open private embeddingFinset card_embeddingFiber from BoseEinstein.MarkedSegmentCanonicalDominationCombinatorics
open private wholeCut_centeredStart from BoseEinstein.CanonicalWholePeriodCenteredRemoval

/-- Multiplicity of the unordered weight, including a weight supported only
on the disjoint families of interest. -/
theorem sum_unorderedFunction_eq_factorial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (w : Finset ι → ℝ≥0∞) :
    (∑ e : Fin n ↪ ι, w (Finset.univ.map e)) =
      (n.factorial : ℝ≥0∞) * ∑ S ∈ (Finset.univ : Finset ι).powersetCard n, w S := by
  let A := (Finset.univ : Finset ι).powersetCard n
  have hmap (e : Fin n ↪ ι) (_he : e ∈ Finset.univ) : embeddingFinset e ∈ A :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [embeddingFinset]⟩
  change (∑ e : Fin n ↪ ι, w (embeddingFinset e)) = (n.factorial : ℝ≥0∞) * ∑ S ∈ A, w S
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro S hS
  have hCard := (Finset.mem_powersetCard.mp hS).2
  calc
    _ = ∑ _e ∈ (Finset.univ : Finset (Fin n ↪ ι)).filter (fun e ↦ embeddingFinset e = S), w S :=
      Finset.sum_congr rfl fun e he ↦ congrArg w (Finset.mem_filter.mp he).2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, card_embeddingFiber hCard]

/-- Inclusive disjointness is still available after shifting the canonical
origin to the first cut of every centered window. -/
theorem wholePeriodCenteredCollection_inclusive {ι : Type*} (σ : Equiv.Perm ι) (k : ℕ)
    (S : Finset ι) (hCuts : Function.Injective (fun q : S × Fin (2 * halfPieces k + 1) ↦
      wholeCut σ k q.1.val q.2.val)) :
    Function.Injective (fun a : (wholePeriodCenteredCollection σ k S hCuts).starts ×
      Fin (halfPieces k + 1) ↦ (σ ^ a.2.val) a.1.val) := by
  let E := Finset.equivMap (wholePeriodCenteredStart σ k).toEmbedding S
  rintro ⟨a, j⟩ ⟨b, l⟩ h
  obtain ⟨x, rfl⟩ := E.surjective a
  obtain ⟨y, rfl⟩ := E.surjective b
  let i₁ : Fin (2 * halfPieces k + 1) := ⟨2 * j.val, by have := j.isLt; omega⟩
  let i₂ : Fin (2 * halfPieces k + 1) := ⟨2 * l.val, by have := l.isLt; omega⟩
  have hPhase (d : ℕ) : (2 * d) % 2 = 0 := by omega
  have hIndex (d : ℕ) : (2 * d + 1) / 2 = d := by omega
  have he : wholeCut σ k x.val i₁.val = wholeCut σ k y.val i₂.val := by
    rw [wholeCut_centeredStart, wholeCut_centeredStart]
    simp only [i₁, i₂, hPhase, hIndex]
    exact Prod.ext rfl h
  have hPair := @hCuts (x, i₁) (y, i₂) he
  have hx : x = y := congrArg (fun z : S × Fin (2 * halfPieces k + 1) ↦ z.1) hPair
  have hj : 2 * j.val = 2 * l.val := congrArg (fun z : S × Fin (2 * halfPieces k + 1) ↦ z.2.val) hPair
  have hjl : j = l := Fin.ext (by omega)
  exact Prod.ext (congrArg E hx) hjl

/-- An ordering of the phase-zero centers of a disjoint family. -/
abbrev CenteredInclusiveOrder (N k n : ℕ) :=
  {p : Equiv.Perm (Fin N) × (Fin n ↪ Fin N) //
    Function.Injective (fun q : Fin n × Fin (halfPieces k + 1) ↦
      (p.1 ^ q.2.val) (wholePeriodCenteredStart p.1 k (p.2 q.1)))}

namespace CenteredInclusiveOrder

variable {N k n : ℕ} (p : CenteredInclusiveOrder N k n)

/-- Rebase the windows at their first cut while retaining their original
order. The original centered labels can be recovered from the start labels. -/
def asOpenFamily : WholePeriodOpenFamily N (halfPieces k) n :=
  ⟨(p.val.1, fun j ↦ wholePeriodCenteredStart p.val.1 k (p.val.2 j)), p.property⟩

theorem asOpenFamily_injective :
    Function.Injective (asOpenFamily : CenteredInclusiveOrder N k n → _) := by
  intro p q h
  have hσ : p.val.1 = q.val.1 := congrArg (fun x : WholePeriodOpenFamily N (halfPieces k) n ↦ x.val.1) h
  have hStarts (j : Fin n) : wholePeriodCenteredStart p.val.1 k (p.val.2 j) =
      wholePeriodCenteredStart q.val.1 k (q.val.2 j) :=
    congrArg (fun x : WholePeriodOpenFamily N (halfPieces k) n ↦ x.start j) h
  refine Subtype.ext (Prod.ext hσ (Function.Embedding.ext fun j ↦ ?_))
  apply (wholePeriodCenteredStart q.val.1 k).injective
  simpa only [hσ] using hStarts j

end CenteredInclusiveOrder

/-- Ordering and then rebasing the tested families costs exactly the
unordered factorial on the canonical side. The removed labels cost the
descending factorial, with distinct surviving roots. -/
theorem factorial_mul_sum_centeredInclusive_le_bath {N k n : ℕ}
    (valid : Equiv.Perm (Fin N) → Finset (Fin N) → Prop)
    (hValid : ∀ σ S, valid σ S → Function.Injective (fun q : S × Fin (2 * halfPieces k + 1) ↦
      wholeCut σ k q.1.val q.2.val))
    (f : Equiv.Perm (Fin N) → Finset (Fin N) → ℝ≥0∞)
    (g : (Fin n ↪ Fin (N - n * halfPieces k)) → Equiv.Perm (Fin (N - n * halfPieces k)) → ℝ≥0∞)
    (h : ∀ p : CenteredInclusiveOrder N k n, valid p.val.1 (Finset.univ.map p.val.2) →
      f p.val.1 (Finset.univ.map p.val.2) ≤ g p.asOpenFamily.rawRoot
        (p.asOpenFamily.rawPerm (by unfold halfPieces; omega))) :
    (n.factorial : ℝ≥0∞) * (∑ σ : Equiv.Perm (Fin N), ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      if valid σ S then f σ S else 0) ≤
      (N.descFactorial (n * halfPieces k) : ℝ≥0∞) * ∑ e, ∑ τ, g e τ := by
  classical
  have hm : 0 < halfPieces k := by unfold halfPieces; omega
  let w (x : Equiv.Perm (Fin N) × (Fin n ↪ Fin N)) :=
    if valid x.1 (Finset.univ.map x.2) then f x.1 (Finset.univ.map x.2) else 0
  have hOrdered : (n.factorial : ℝ≥0∞) * (∑ σ : Equiv.Perm (Fin N),
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, if valid σ S then f σ S else 0) = ∑ x, w x := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ (sum_unorderedFunction_eq_factorial n
      (fun S ↦ if valid σ S then f σ S else 0)).symm
  have hSupport (x : Equiv.Perm (Fin N) × (Fin n ↪ Fin N))
      (hx : valid x.1 (Finset.univ.map x.2)) :
      Function.Injective (fun q : Fin n × Fin (halfPieces k + 1) ↦
        (x.1 ^ q.2.val) (wholePeriodCenteredStart x.1 k (x.2 q.1))) := by
    let S := Finset.univ.map x.2
    let e (i : Fin n) : S := ⟨x.2 i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hE : Function.Injective e := fun _ _ he ↦ x.2.injective (congrArg Subtype.val he)
    have hCuts := hValid x.1 S hx
    have hIncl := wholePeriodCenteredCollection_inclusive x.1 k S hCuts
    let a := Finset.equivMap (wholePeriodCenteredStart x.1 k).toEmbedding S
    intro i j hij
    have hPair : (a (e i.1), i.2) = (a (e j.1), j.2) := hIncl hij
    have hs : i.2 = j.2 := congrArg (fun z : (wholePeriodCenteredCollection x.1 k S hCuts).starts ×
      Fin (halfPieces k + 1) ↦ z.2) hPair
    exact Prod.ext (hE (a.injective (congrArg Prod.fst hPair))) hs
  rw [hOrdered]
  have hSum : (∑ x, w x) = ∑ p : CenteredInclusiveOrder N k n, w p.val := by
    let P (x : Equiv.Perm (Fin N) × (Fin n ↪ Fin N)) := Function.Injective
      (fun q : Fin n × Fin (halfPieces k + 1) ↦
        (x.1 ^ q.2.val) (wholePeriodCenteredStart x.1 k (x.2 q.1)))
    change (∑ x, w x) = ∑ x : {x // P x}, w x.val
    rw [← Finset.subtype_univ (p := P), Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : P x
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx]
      exact ite_eq_right (fun hValidX ↦ hx (hSupport x hValidX))
  rw [hSum]
  let W (p : WholePeriodOpenFamily N (halfPieces k) n) := g p.rawRoot (p.rawPerm hm)
  refine le_trans ?_ (WholePeriodOpenFamily.sum_le_bath hm W g (fun _ ↦ le_rfl))
  apply Finset.sum_le_sum_of_injOn (fun p : CenteredInclusiveOrder N k n ↦ p.asOpenFamily)
    CenteredInclusiveOrder.asOpenFamily_injective.injOn (Finset.subset_univ _)
  · intro p _
    by_cases hp : valid p.val.1 (Finset.univ.map p.val.2)
    · rw [show w p.val = f p.val.1 (Finset.univ.map p.val.2) from ite_eq_left hp]
      exact h p hp
    · rw [show w p.val = 0 from ite_eq_right hp]
      exact zero_le
  · exact fun _ _ _ ↦ zero_le

end
end BoseEinstein.MarkedSegment
