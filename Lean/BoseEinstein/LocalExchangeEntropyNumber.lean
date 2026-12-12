import BoseEinstein.CuttingMarginals
import BoseEinstein.FockNumberEntropy

/-!
# Particle-number labels in the exchange entropy

The absolute deviation from the fixed input number has at most two
preimages. The conditional entropy of the output number given this
deviation is therefore bounded by `log 2`.
-/

namespace BoseEinstein

noncomputable section

private def exchangeNumberDeviation (j n : ℕ) : ℕ := (n - j) + (j - n)

private theorem exchangeNumberDeviation_cast (j n : ℕ) :
    (exchangeNumberDeviation j n : ℝ) = |(n : ℝ) - (j : ℝ)| := by
  unfold exchangeNumberDeviation
  rcases le_total j n with hn | hj
  · rw [Nat.sub_eq_zero_of_le hn, add_zero, Nat.cast_sub hn,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hn))]
  · rw [Nat.sub_eq_zero_of_le hj, zero_add, Nat.cast_sub hj,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hj))]
    ring

private theorem exchangeNumberDeviation_reference (j d : ℕ) :
    Summable (fun _ : {n // exchangeNumberDeviation j n = d} ↦ (2 : ℝ)⁻¹) ∧
      discreteMarginal (exchangeNumberDeviation j) (fun _ ↦ (2 : ℝ)⁻¹) d ≤ 1 := by
  classical
  let A := {n : ℕ // exchangeNumberDeviation j n = d}
  let e (n : A) : Bool := decide (n.val ≤ j)
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    have hd : exchangeNumberDeviation j x.val = exchangeNumberDeviation j y.val :=
      x.property.trans y.property.symm
    have hs : (x.val ≤ j) ↔ (y.val ≤ j) := by
      simpa only [e, decide_eq_decide] using h
    unfold exchangeNumberDeviation at hd
    by_cases hx : x.val ≤ j
    · have hy := hs.mp hx
      omega
    · have hy : ¬y.val ≤ j := fun h ↦ hx (hs.mpr h)
      omega
  let : Fintype A := Fintype.ofInjective e he
  have hCard : (Fintype.card A : ℝ) ≤ 2 := by
    exact_mod_cast (show Fintype.card A ≤ 2 by
      simpa using Fintype.card_le_of_injective e he)
  refine ⟨(hasSum_fintype (fun _ : A ↦ (2 : ℝ)⁻¹)).summable, ?_⟩
  change (∑' _ : A, (2 : ℝ)⁻¹) ≤ 1
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- The physical output number contributes logarithmic entropy in the mean
absolute deviation from the fixed physical input number. -/
theorem localExchangeNumberEntropy_le_log_deviation (j : ℕ) {p : ℕ → ℝ} {m : ℝ}
    (hp : ∀ n, 0 ≤ p n) (hP : HasSum p 1)
    (hMean : HasSum (fun n ↦ p n * |(n : ℝ) - (j : ℝ)|) m) :
    Summable (fun n ↦ Real.negMulLog (p n)) ∧
      (∑' n, Real.negMulLog (p n)) ≤ Real.log (1 + m) + (1 + 2 * Real.log 2) := by
  let key := exchangeNumberDeviation j
  have hM := hasSum_discreteMarginal_mul key hP.summable (fun d : ℕ ↦ (d : ℝ))
    (hMean.congr_fun (fun n ↦ by rw [exchangeNumberDeviation_cast j n]))
  have hDev := particleNumber_entropy_le_log_mean (discreteMarginal_nonneg key hp)
    (discreteMarginal_hasSum key hP) hM
  let q (_ : ℕ) : ℝ := (2 : ℝ)⁻¹
  have hCross : HasSum (fun n ↦ p n * -Real.log (q n)) (Real.log 2) := by
    simpa only [q, Real.log_inv, neg_neg, one_mul] using hP.mul_right (Real.log 2)
  obtain ⟨hS, hE⟩ := entropy_le_discreteMarginal_entropy_add_reference key p q hp hP
    (fun _ ↦ by positivity) (exchangeNumberDeviation_reference j) hDev.1 hCross
  have hm : 0 ≤ m := hMean.tsum_eq ▸ tsum_nonneg (fun n ↦ mul_nonneg (hp n) (abs_nonneg _))
  have hLog := Real.log_le_log (show 0 < 2 + m by positivity)
    (show 2 + m ≤ 2 * (1 + m) by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 1 + m ≠ 0)] at hLog
  exact ⟨hS, by linarith only [hE, hDev.2, hLog]⟩

/-- The number-label law is obtained by forgetting the spectral index in
each number sector of a reduced exchange state. -/
theorem localExchangeSectorLabelEntropy_le_log_deviation {I : ℕ → Type*} (j : ℕ)
    {p : (Σ n, I n) → ℝ} {m : ℝ}
    (hp : ∀ a, 0 ≤ p a) (hP : HasSum p 1)
    (hMean : HasSum (fun a ↦ p a * |(a.1 : ℝ) - (j : ℝ)|) m) :
    let q := discreteMarginal Sigma.fst p
    Summable (fun n ↦ Real.negMulLog (q n)) ∧
      (∑' n, Real.negMulLog (q n)) ≤ Real.log (1 + m) + (1 + 2 * Real.log 2) :=
  localExchangeNumberEntropy_le_log_deviation j
    (discreteMarginal_nonneg Sigma.fst hp) (discreteMarginal_hasSum Sigma.fst hP)
    (hasSum_discreteMarginal_mul Sigma.fst hP.summable (fun n : ℕ ↦ |(n : ℝ) - (j : ℝ)|) hMean)

end
end BoseEinstein
