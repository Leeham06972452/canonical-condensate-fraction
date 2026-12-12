import BoseEinstein.ExchangeFillingEntropyWave
import BoseEinstein.SectorModeMeasurement

/-! Entropy subadditivity for finitely many exchange arms. -/

namespace BoseEinstein

open scoped ENNReal BigOperators
noncomputable section

variable {S : Type*} [Fintype S] {I : S → Type*}

private theorem summable_tsum_finiteMarginalProduct_le_one
    (q : ∀ s, I s → ℝ) (hq : ∀ s i, 0 ≤ q s i) (hQ : ∀ s, HasSum (q s) 1) :
    Summable (fun x : ∀ s, I s ↦ ∏ s, q s (x s)) ∧ (∑' x : ∀ s, I s, ∏ s, q s (x s)) ≤ 1 := by
  classical
  let g (x : ∀ s, I s) := ∏ s, q s (x s)
  have h₀ (x : ∀ s, I s) : 0 ≤ g x := Finset.prod_nonneg fun s _ ↦ hq s (x s)
  have hPart (A : Finset (∀ s, I s)) : (∑ x ∈ A, g x) ≤ 1 := by
    let R (s : S) := A.image (fun x ↦ x s)
    have hSub : A ⊆ Fintype.piFinset R := by
      intro x hx
      exact Fintype.mem_piFinset.mpr fun s ↦ Finset.mem_image_of_mem _ hx
    calc
      _ ≤ ∑ x ∈ Fintype.piFinset R, g x := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun x _ _ ↦ h₀ x)
      _ = ∏ s, ∑ i ∈ R s, q s i := (Finset.prod_univ_sum R q).symm
      _ ≤ 1 := by
        apply Finset.prod_le_one₀
        · intro s _
          exact Finset.sum_nonneg fun i _ ↦ hq s i
        · intro s _
          exact sum_le_hasSum _ (fun i _ ↦ hq s i) (hQ s)
  have hS : Summable g := summable_of_sum_le (fun x ↦ h₀ x) hPart
  exact ⟨hS, hS.tsum_le_of_sum_le hPart⟩

omit [Fintype S] in
private theorem hasSum_finiteMarginalCrossEntropy (p : (∀ s, I s) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (q : ∀ s, I s → ℝ) (hq₀ : ∀ s i, 0 ≤ q s i) (hq₁ : ∀ s i, q s i ≤ 1)
    (hE : ∀ s, Summable (fun i ↦ Real.negMulLog (q s i)))
    (hFiber : ∀ s i, HasSum (fun x : {x : ∀ t, I t // x s = i} ↦ p x.val) (q s i)) (s : S) :
    HasSum (fun x ↦ p x * -Real.log (q s (x s))) (∑' i, Real.negMulLog (q s i)) := by
  let a : (∀ t, I t) → I s := fun x ↦ x s
  let e := Equiv.sigmaFiberEquiv a
  let f (x : Σ i, {x : ∀ t, I t // x s = i}) := p x.2.val * -Real.log (q s x.1)
  have hf (x : Σ i, {x : ∀ t, I t // x s = i}) : 0 ≤ f x :=
    mul_nonneg (hp _) (neg_nonneg.mpr (Real.log_nonpos (hq₀ s _) (hq₁ s _)))
  have hRows (i : I s) : HasSum (fun x : {x : ∀ t, I t // x s = i} ↦ f ⟨i, x⟩) (Real.negMulLog (q s i)) := by
    convert (hFiber s i).mul_right (-Real.log (q s i)) using 1
    unfold Real.negMulLog
    ring
  have hS : Summable f := (summable_sigma_of_nonneg hf).2
    ⟨fun i ↦ (hRows i).summable, (hE s).congr fun i ↦ (hRows i).tsum_eq.symm⟩
  have hT := (hE s).hasSum.sigma_of_hasSum hRows hS
  apply e.hasSum_iff.mp
  refine hT.congr_fun fun x ↦ ?_
  change p x.2.val * -Real.log (q s (x.2.val s)) = f x
  rw [x.2.property]

set_option maxHeartbeats 1500000 in
/-- Finite-family entropy subadditivity for the true marginal weights. -/
theorem spectralShannonEntropy_pi_le_marginals
    (p : (∀ s, I s) → ℝ) (hp : ∀ x, 0 ≤ p x) (hP : HasSum p 1)
    (q : ∀ s, I s → ℝ) (hQ : ∀ s, HasSum (q s) 1)
    (hE : ∀ s, Summable (fun i ↦ Real.negMulLog (q s i)))
    (hFiber : ∀ s i, HasSum (fun x : {x : ∀ t, I t // x s = i} ↦ p x.val) (q s i)) :
    Summable (fun x ↦ Real.negMulLog (p x)) ∧
      (∑' x, Real.negMulLog (p x)) ≤ ∑ s, ∑' i, Real.negMulLog (q s i) := by
  classical
  have hq₀ (s : S) (i : I s) : 0 ≤ q s i := (hFiber s i).tsum_eq ▸ tsum_nonneg (fun x ↦ hp x.val)
  have hq₁ (s : S) (i : I s) : q s i ≤ 1 := le_hasSum (hQ s) i (fun j _ ↦ hq₀ s j)
  have hX := hasSum_finiteMarginalCrossEntropy p hp q hq₀ hq₁ hE hFiber
  obtain ⟨hProd, hProdLe⟩ := summable_tsum_finiteMarginalProduct_le_one q hq₀ hQ
  have hCross : HasSum (fun x ↦ ∑ s, p x * -Real.log (q s (x s))) (∑ s, ∑' i, Real.negMulLog (q s i)) :=
    hasSum_sum fun s (_ : s ∈ Finset.univ) ↦ hX s
  have hBound := (hCross.add hProd.hasSum).sub hP
  have hPoint (x : ∀ s, I s) : Real.negMulLog (p x) ≤
      (∑ s, p x * -Real.log (q s (x s))) + (∏ s, q s (x s)) - p x := by
    by_cases h0 : p x = 0
    · simp only [h0, Real.negMulLog_zero, zero_mul, Finset.sum_const_zero, zero_add, sub_zero]
      exact Finset.prod_nonneg fun s _ ↦ hq₀ s (x s)
    have hPpos := lt_of_le_of_ne (hp x) (Ne.symm h0)
    have hqPos (s : S) : 0 < q s (x s) := hPpos.trans_le
      (le_hasSum (hFiber s (x s)) ⟨x, rfl⟩ (fun z _ ↦ hp z.val))
    have hProduct : 0 < ∏ s, q s (x s) := Finset.prod_pos (fun s _ ↦ hqPos s)
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hProduct hPpos)) (hp x)
    rw [Real.log_div hProduct.ne' h0, Real.log_prod (fun s _ ↦ (hqPos s).ne'),
      show p x * ((∏ s, q s (x s)) / p x - 1) = (∏ s, q s (x s)) - p x by field_simp [h0]] at h
    rw [← Finset.mul_sum, Finset.sum_neg_distrib]
    unfold Real.negMulLog
    nlinarith [h]
  have hn (x : ∀ s, I s) : 0 ≤ Real.negMulLog (p x) :=
    Real.negMulLog_nonneg (hp x) (le_hasSum hP x (fun y _ ↦ hp y))
  have hS := hBound.summable.of_nonneg_of_le hn hPoint
  refine ⟨hS, (hasSum_le hPoint hS.hasSum hBound).trans ?_⟩
  linarith only [hProdLe]

set_option maxHeartbeats 900000 in
/-- Exact spectral marginal weights of an orthonormal joint spectral
family bound its input entropy for any finite number of arms. -/
theorem spectralShannonEntropy_le_finiteBasisMarginals {J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis (∀ s, I s) ℂ H) (ψ : J → H) (hψ : Orthonormal ℂ ψ)
    (p : J → ℝ) (hp : ∀ a, 0 ≤ p a) (hP : HasSum p 1)
    (hE : Summable (fun a ↦ Real.negMulLog (p a)))
    (q : ∀ s, I s → ℝ) (hQ : ∀ s, HasSum (q s) 1)
    (hEq : ∀ s, Summable (fun i ↦ Real.negMulLog (q s i)))
    (hFiber : ∀ s i, HasSum (fun x : {x : ∀ t, I t // x s = i} ↦ spectralBasisWeights B ψ p x.val) (q s i)) :
    (∑' a, Real.negMulLog (p a)) ≤ ∑ s, ∑' i, Real.negMulLog (q s i) := by
  have hW : HasSum (spectralBasisWeights B ψ p) 1 := by
    have h := hasSum_spectralBasisWeights_observable B ψ hψ.norm_eq_one p hp hP
      (fun _ ↦ 1) (fun _ ↦ zero_le_one) (e := fun _ ↦ 1) (fun i ↦ ?_) (by simpa only [mul_one] using hP)
    · simpa only [mul_one] using h
    · have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr (ψ i))
      simpa only [one_mul, ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map, hψ.norm_eq_one i, one_pow] using h
  have hW₀ (x : ∀ s, I s) : 0 ≤ spectralBasisWeights B ψ p x := tsum_nonneg fun a ↦ mul_nonneg (hp a) (sq_nonneg _)
  obtain ⟨hWE, hB⟩ := spectralShannonEntropy_pi_le_marginals _ hW₀ hW q hQ hEq hFiber
  have h := spectralShannonEntropy_le_basisWeights B ψ hψ p hp hP hE hWE
  rw [spectralShannonEntropy, spectralShannonEntropy,
    ← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ Real.negMulLog_nonneg (hp a) (le_hasSum hP a (fun j _ ↦ hp j))) hE,
    ← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ Real.negMulLog_nonneg (hW₀ x) (le_hasSum hW x (fun y _ ↦ hW₀ y))) hWE] at h
  exact ((ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun x ↦ Real.negMulLog_nonneg
    (hW₀ x) (le_hasSum hW x (fun y _ ↦ hW₀ y)))).mp h).trans hB

end
end BoseEinstein
