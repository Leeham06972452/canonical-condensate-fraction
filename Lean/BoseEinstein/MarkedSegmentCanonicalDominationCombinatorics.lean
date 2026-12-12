import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Ordering the marks at a canonical time cut

Each unordered collection of size `k` has exactly `k!` orderings.
Consequently dividing the factorial sum by `k!` gives the unordered
coefficient of the product of the single-particle generating functions.
-/

namespace BoseEinstein.MarkedSegment

open MeasureTheory
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def embeddingFinset {k : ℕ} (e : Fin k ↪ ι) : Finset ι :=
  Finset.univ.map e

private noncomputable def embeddingFiberEquiv {k : ℕ} (s : Finset ι) :
    {e : Fin k ↪ ι // embeddingFinset e = s} ≃ (Fin k ≃ s) where
  toFun e := Equiv.ofBijective (fun i ↦ ⟨e.val i, by
    have hi : e.val i ∈ embeddingFinset e.val := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    exact (congrArg (fun t : Finset ι ↦ e.val i ∈ t) e.property).mp hi⟩) (by
    constructor
    · intro i j h
      exact e.val.injective (congrArg Subtype.val h)
    · intro y
      have h : y.val ∈ embeddingFinset e.val := e.property.symm ▸ y.property
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact ⟨i, Subtype.ext hi⟩)
  invFun e := ⟨e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩, by
    ext x
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    rfl
  right_inv e := by
    ext i
    rfl

private theorem card_embeddingFiber {k : ℕ} {s : Finset ι} (hs : s.card = k) :
    Fintype.card {e : Fin k ↪ ι // embeddingFinset e = s} = k.factorial := by
  classical
  let e : Fin k ≃ s := Fintype.equivOfCardEq (by simp [hs])
  let E : (Fin k ≃ s) ≃ Equiv.Perm (Fin k) :=
    ⟨fun f ↦ f.trans e.symm, fun g ↦ g.trans e,
      fun f ↦ by ext i; simp, fun g ↦ by ext i; simp⟩
  rw [Fintype.card_congr ((embeddingFiberEquiv s).trans E),
    Fintype.card_perm, Fintype.card_fin]

/-- Removing the order of the selected labels divides their factorial
sum by exactly `k!`, including when `k` exceeds the available labels. -/
theorem sum_unorderedWeight_eq_factorial (w : ι → ℝ≥0∞) (k : ℕ) :
    (∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ s, w i) =
      (↑k.factorial : ℝ≥0∞)⁻¹ * ∑ e : Fin k ↪ ι, ∏ j, w (e j) := by
  classical
  let S := (Finset.univ : Finset ι).powersetCard k
  have hmap (e : Fin k ↪ ι) (he : e ∈ Finset.univ) : embeddingFinset e ∈ S := by
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [embeddingFinset]⟩
  have h (e : Fin k ↪ ι) : (∏ j, w (e j)) = ∏ i ∈ embeddingFinset e, w i := by
    rw [embeddingFinset, Finset.prod_map]
  suffices hsum : (∑ e : Fin k ↪ ι, ∏ j, w (e j)) =
      (↑k.factorial : ℝ≥0∞) * ∑ s ∈ S, ∏ i ∈ s, w i by
    rw [hsum, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero k)
      (ENNReal.natCast_ne_top _), one_mul]
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro s hs
  have hsCard := (Finset.mem_powersetCard.mp hs).2
  calc
    _ = ∑ _e ∈ (Finset.univ : Finset (Fin k ↪ ι)).filter (fun e ↦ embeddingFinset e = s),
        ∏ i ∈ s, w i := Finset.sum_congr rfl fun e he ↦
          (h e).trans (congrArg (fun t ↦ ∏ i ∈ t, w i) (Finset.mem_filter.mp he).2)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, card_embeddingFiber hsCard]

omit [DecidableEq ι] in
/-- The unrestricted sum of the unordered factorial coefficients is the
generating product over labels. -/
theorem sum_unorderedWeight_eq_prod (w : ι → ℝ≥0∞) :
    (∑ k ∈ Finset.range (Fintype.card ι + 1),
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ s, w i) = ∏ i, (1 + w i) := by
  classical
  rw [← Finset.card_univ, ← Finset.sum_disjiUnion, ← Finset.powerset_card_disjiUnion]
  · exact (Finset.prod_one_add (Finset.univ : Finset ι)).symm
  · intro j _ l _ hjl
    apply Finset.disjoint_left.mpr
    intro s hs ht
    exact hjl ((Finset.mem_powersetCard.mp hs).2.symm.trans (Finset.mem_powersetCard.mp ht).2)

omit [DecidableEq ι] in
/-- The generating product is bounded pointwise by the exponential of
the weighted count at the cut. -/
theorem prod_one_add_ofReal_le_exp_sum (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∏ i, (1 + ENNReal.ofReal (w i))) ≤ ENNReal.ofReal (Real.exp (∑ i, w i)) := by
  calc
    _ ≤ ∏ i, ENNReal.ofReal (Real.exp (w i)) := Finset.prod_le_prod fun i _ ↦ by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hw i)]
      exact ENNReal.ofReal_le_ofReal (by simpa [add_comm] using Real.add_one_le_exp (w i))
    _ = _ := by rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le), Real.exp_sum]

end BoseEinstein.MarkedSegment
