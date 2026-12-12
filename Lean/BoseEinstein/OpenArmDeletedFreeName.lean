import BoseEinstein.OpenArmCanonicalAnchorPairing
import Mathlib.Logic.Equiv.Option

/-! # Uniform free names after deleting a given physical pair -/

namespace BoseEinstein

open scoped ENNReal

noncomputable section

variable {M A : Type*} [DecidableEq M] [DecidableEq A]

/-- Removing the prescribed matched elements leaves an arbitrary
bijection on their complements. -/
def openArmNameComplement (m : M) (a : A) :
    {e : M ≃ A // e.symm a = m} ≃ ({i : M // i ≠ m} ≃ {j : A // j ≠ a}) :=
  (Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.optionSubtypeNe m).symm (Equiv.refl A))
    (fun e ↦ by
      change e.symm a = m ↔ e ((Equiv.optionSubtypeNe m) none) = a
      rw [Equiv.optionSubtypeNe_none, ← e.eq_symm_apply, eq_comm])).trans (Equiv.optionSubtype a)

/-- An original free-name assignment is the name of the deleted pair
together with the assignment on the remaining pairs. -/
def openArmExposeDeletedName (a : A) :
    (M ≃ A) ≃ (Σ m : M, {i : M // i ≠ m} ≃ {j : A // j ≠ a}) :=
  (Equiv.sigmaFiberEquiv (fun e : M ≃ A ↦ e.symm a)).symm.trans
    (Equiv.sigmaCongrRight fun m ↦ openArmNameComplement m a)

@[simp] theorem openArmExposeDeletedName_fst (a : A) (e : M ≃ A) :
    (openArmExposeDeletedName a e).1 = e.symm a := rfl

@[simp] theorem openArmExposeDeletedName_snd_val (a : A) (e : M ≃ A) (i : {m : M // m ≠ e.symm a}) :
    ((openArmExposeDeletedName a e).2 i).val = e i.val := rfl

variable [Fintype M] [Fintype A]

private theorem card_openArmNameComplement (w : M ≃ A) (m : M) (a : A) :
    Fintype.card ({i : M // i ≠ m} ≃ {j : A // j ≠ a}) = (Fintype.card M - 1).factorial := by
  let e := w.trans (Equiv.swap (w m) a)
  have he : e.symm a = m := e.symm_apply_eq.mpr (by simp [e])
  have hCard : Fintype.card M = Fintype.card {i : M // i ≠ m} + 1 := by
    rw [← Fintype.card_congr (Equiv.optionSubtypeNe m), Fintype.card_option]
  rw [Fintype.card_equiv (openArmNameComplement m a ⟨e, he⟩), hCard]
  simp

/-- The original uniform assignment can be drawn by first choosing the
deleted name uniformly and then drawing the remaining bijection uniformly.
The identity applies to all tests of the two choices. -/
theorem sum_openArmExposeDeletedName_uniform (w : M ≃ A) (a : A)
    (f : (Σ m : M, {i : M // i ≠ m} ≃ {j : A // j ≠ a}) → ℝ≥0∞) :
    ((Fintype.card (M ≃ A) : ℝ≥0∞)⁻¹ * ∑ e : M ≃ A, f (openArmExposeDeletedName a e)) =
      (Fintype.card M : ℝ≥0∞)⁻¹ * ∑ m : M,
        (Fintype.card ({i : M // i ≠ m} ≃ {j : A // j ≠ a}) : ℝ≥0∞)⁻¹ *
          ∑ n : {i : M // i ≠ m} ≃ {j : A // j ≠ a}, f ⟨m, n⟩ := by
  let N := Fintype.card M
  have hN : 0 < N := by
    let _ : Nonempty M := ⟨w.symm a⟩
    exact Fintype.card_pos
  have hFact : (Fintype.card (M ≃ A) : ℝ≥0∞) = (N : ℝ≥0∞) * ((N - 1).factorial : ℝ≥0∞) := by
    rw [Fintype.card_equiv w]
    have hSub : N - 1 + 1 = N := by omega
    have h : N.factorial = N * (N - 1).factorial := by
      simpa only [hSub] using Nat.factorial_succ (N - 1)
    exact_mod_cast h
  rw [(openArmExposeDeletedName a).sum_comp f, Fintype.sum_sigma, hFact,
    ENNReal.mul_inv (by simp) (by simp), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [card_openArmNameComplement w m a]

end
end BoseEinstein
