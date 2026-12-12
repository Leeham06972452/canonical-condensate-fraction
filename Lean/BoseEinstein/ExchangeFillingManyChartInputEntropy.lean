import BoseEinstein.ExchangeFillingManyChartEntropy

/-! The exact probability and entropy of finitely many independent Gibbs spectra. -/

namespace BoseEinstein

open scoped ENNReal BigOperators
noncomputable section

open private hasSum_finiteMarginalCrossEntropy from BoseEinstein.ExchangeFillingManyChartEntropy

universe u v

private theorem piWeight_splitAt {S : Type u} [Fintype S] [DecidableEq S] {I : S → Type v}
    (q : ∀ s, I s → ℝ) (s : S) (x : I s × (∀ t : {t : S // t ≠ s}, I t.val)) :
    (∏ t, q t ((Equiv.piSplitAt s I).symm x t)) = q s x.1 * ∏ t : {t : S // t ≠ s}, q t.val (x.2 t) := by
  let f (t : S) := q t ((Equiv.piSplitAt s I).symm x t)
  have h₁ : f s = q s x.1 := by simp [f]
  have h₂ (t : {t : S // t ≠ s}) : f t.val = q t.val (x.2 t) := by
    simp [f, Equiv.piSplitAt_symm_apply, t.property]
  change (∏ t, f t) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), h₁]
  congr 1
  rw [Finset.prod_subtype (p := fun t ↦ t ≠ s) (Finset.univ.erase s) (by simp) f]
  exact Finset.prod_congr rfl (fun t _ ↦ h₂ t)

set_option maxHeartbeats 1000000 in
/-- A finite product of independent normalized spectral weights is normalized. -/
theorem hasSum_exchangeFillingFiniteProductWeight {S : Type u} [Fintype S] {I : S → Type v}
    (q : ∀ s, I s → ℝ) (hq : ∀ s i, 0 ≤ q s i) (hQ : ∀ s, HasSum (q s) 1) :
    HasSum (fun x : ∀ s, I s ↦ ∏ s, q s (x s)) 1 := by
  classical
  have hInd (k : ℕ) : ∀ (A : Type u) [Fintype A] (J : A → Type v), Fintype.card A = k →
      ∀ (w : ∀ a, J a → ℝ), (∀ a i, 0 ≤ w a i) → (∀ a, HasSum (w a) 1) →
      HasSum (fun x : ∀ a, J a ↦ ∏ a, w a (x a)) 1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A _ J hCard w hw hW
      by_cases h : Nonempty A
      · let a := Classical.choice h
        let B := {b : A // b ≠ a}
        have hLt : Fintype.card B < k := by
          rw [← hCard]
          apply Fintype.card_lt_of_injective_not_surjective (f := (Subtype.val : B → A)) Subtype.val_injective
          intro hSurj
          obtain ⟨b, hb⟩ := hSurj a
          exact b.property hb
        have hRem := ih (Fintype.card B) hLt B (fun b ↦ J b.val) rfl (fun b ↦ w b.val)
          (fun b ↦ hw b.val) (fun b ↦ hW b.val)
        have hProd := localExchangeInputWeight_hasSum (hw a)
          (fun x : ∀ b : B, J b.val ↦ Finset.prod_nonneg fun b _ ↦ hw b.val (x b)) (hW a) hRem
        apply (Equiv.piSplitAt a J).symm.hasSum_iff.mp
        exact hProd.congr_fun fun x ↦ piWeight_splitAt w a x
      · have hEmpty : IsEmpty A := not_nonempty_iff.mp h
        let : Unique (∀ a, J a) := uniqueOfSubsingleton (fun a ↦ isEmptyElim a)
        convert hasSum_fintype (fun x : ∀ a, J a ↦ ∏ a, w a (x a)) using 1
        simp
  exact hInd (Fintype.card S) S I rfl q hq hQ

private def exchangeFillingPiFiberEquiv {S : Type u} [DecidableEq S] (I : S → Type v) (s : S) (i : I s) :
    (∀ t : {t : S // t ≠ s}, I t.val) ≃ {x : ∀ t, I t // x s = i} where
  toFun x := ⟨(Equiv.piSplitAt s I).symm (i, x), by simp⟩
  invFun x t := x.val t.val
  left_inv x := by funext t; simp [Equiv.piSplitAt_symm_apply, t.property]
  right_inv x := by
    apply Subtype.ext
    apply (Equiv.piSplitAt s I).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext x.property.symm rfl

set_option maxHeartbeats 1100000 in
/-- The independent input spectrum has exactly the sum of its input entropies. -/
theorem hasSum_exchangeFillingFiniteProductEntropy {S : Type u} [Fintype S] {I : S → Type v}
    (q : ∀ s, I s → ℝ) (hq : ∀ s i, 0 ≤ q s i) (hQ : ∀ s, HasSum (q s) 1)
    (hE : ∀ s, Summable (fun i ↦ Real.negMulLog (q s i))) :
    HasSum (fun x : ∀ s, I s ↦ Real.negMulLog (∏ s, q s (x s)))
      (∑ s, ∑' i, Real.negMulLog (q s i)) := by
  classical
  let p (x : ∀ s, I s) := ∏ s, q s (x s)
  have hp (x : ∀ s, I s) : 0 ≤ p x := Finset.prod_nonneg fun s _ ↦ hq s (x s)
  have hF (s : S) (i : I s) : HasSum (fun x : {x : ∀ t, I t // x s = i} ↦ p x.val) (q s i) := by
    have hRem := hasSum_exchangeFillingFiniteProductWeight (S := {t : S // t ≠ s})
      (fun t ↦ q t.val) (fun t ↦ hq t.val) (fun t ↦ hQ t.val)
    apply (exchangeFillingPiFiberEquiv I s i).hasSum_iff.mp
    have h := hRem.mul_left (q s i)
    rw [mul_one] at h
    exact h.congr_fun fun x ↦ piWeight_splitAt q s (i, x)
  have hC := hasSum_finiteMarginalCrossEntropy p hp q hq
    (fun s i ↦ le_hasSum (hQ s) i (fun j _ ↦ hq s j)) hE hF
  have h := hasSum_sum (fun s (_ : s ∈ Finset.univ) ↦ hC s)
  refine h.congr_fun (fun x ↦ ?_)
  by_cases hz : p x = 0
  · simp [hz, show (∏ s, q s (x s)) = 0 from hz]
  have hNZ (s : S) : q s (x s) ≠ 0 := fun h ↦ hz (Finset.prod_eq_zero (Finset.mem_univ s) h)
  change Real.negMulLog (p x) = ∑ s, p x * -Real.log (q s (x s))
  rw [Real.negMulLog, show p x = ∏ s, q s (x s) from rfl, Real.log_prod (fun s _ ↦ hNZ s),
    ← Finset.mul_sum, Finset.sum_neg_distrib]
  ring

end
end BoseEinstein
