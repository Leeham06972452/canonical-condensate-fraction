import BoseEinstein.FockNumberDephasing

/-!
# Subadditivity of cut-state entropy

The measured bipartite weights are compared with the product of their
marginals. Finite marginal entropies give both finiteness and the subadditivity
bound for the measured joint weights.
-/

namespace BoseEinstein

open scoped ENNReal

noncomputable section

private theorem hasSum_crossEntropy_of_hasSum_rows {I J : Type*}
    (p : I × J → ℝ) (q : I → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hRow : ∀ i, HasSum (fun j ↦ p (i, j)) (q i)) (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∀ i, q i ≤ 1)
    (hQ : Summable (fun i ↦ Real.negMulLog (q i))) :
    HasSum (fun a ↦ p a * -Real.log (q a.1)) (∑' i, Real.negMulLog (q i)) := by
  let f (a : I × J) := p a * -Real.log (q a.1)
  have hf (a : I × J) : 0 ≤ f a :=
    mul_nonneg (hp a) (neg_nonneg.mpr (Real.log_nonpos (hq₀ a.1) (hq₁ a.1)))
  have hRows (i : I) : HasSum (fun j ↦ f (i, j)) (Real.negMulLog (q i)) := by
    convert (hRow i).mul_right (-Real.log (q i)) using 1
    unfold Real.negMulLog
    ring
  have hF : Summable f := (summable_prod_of_nonneg hf).2
    ⟨fun i ↦ (hRows i).summable, by simpa only [(hRows _).tsum_eq] using hQ⟩
  have hEq : ∑' a, f a = ∑' i, Real.negMulLog (q i) := by
    rw [hF.tsum_prod' (fun i ↦ (hRows i).summable)]
    exact tsum_congr (fun i ↦ (hRows i).tsum_eq)
  exact hEq ▸ hF.hasSum

private theorem negMulLog_le_crossEntropy {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hpq : p ≤ q) (hpr : p ≤ r) :
    Real.negMulLog p ≤ p * -Real.log q + p * -Real.log r + q * r - p := by
  by_cases hpz : p = 0
  · simpa only [hpz, Real.negMulLog, neg_zero, zero_mul, zero_add, sub_zero] using mul_nonneg hq hr
  have hP : 0 < p := lt_of_le_of_ne hp (Ne.symm hpz)
  have hQ := hP.trans_le hpq
  have hR := hP.trans_le hpr
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos hQ hR) hP)) hp
  rw [Real.log_div (mul_pos hQ hR).ne' hpz, Real.log_mul hQ.ne' hR.ne',
    show p * (q * r / p - 1) = q * r - p by field_simp [hpz]] at h
  unfold Real.negMulLog
  linarith only [h]

/-- The joint Shannon entropy is summable and subadditive when both
marginal entropies are summable. -/
theorem spectralShannonEntropy_prod_le_marginals {I J : Type*}
    (p : I × J → ℝ) (q : I → ℝ) (r : J → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hQ : HasSum q 1) (hR : HasSum r 1)
    (hRow : ∀ i, HasSum (fun j ↦ p (i, j)) (q i))
    (hCol : ∀ j, HasSum (fun i ↦ p (i, j)) (r j))
    (hSq : Summable (fun i ↦ Real.negMulLog (q i)))
    (hSr : Summable (fun j ↦ Real.negMulLog (r j))) :
    Summable (fun a ↦ Real.negMulLog (p a)) ∧
      spectralShannonEntropy p ≤ spectralShannonEntropy q + spectralShannonEntropy r := by
  have hq (i : I) : 0 ≤ q i := (hRow i).tsum_eq ▸ tsum_nonneg (fun j ↦ hp (i, j))
  have hr (j : J) : 0 ≤ r j := (hCol j).tsum_eq ▸ tsum_nonneg (fun i ↦ hp (i, j))
  have hq₁ (i : I) : q i ≤ 1 := le_hasSum hQ i (fun j _ ↦ hq j)
  have hr₁ (j : J) : r j ≤ 1 := le_hasSum hR j (fun i _ ↦ hr i)
  have hPs : Summable p :=
    (summable_prod_of_nonneg hp).2 ⟨fun i ↦ (hRow i).summable,
      by simpa only [(hRow _).tsum_eq] using hQ.summable⟩
  have hP : HasSum p 1 :=
    ((hPs.hasSum.prod_fiberwise hRow).unique hQ) ▸ hPs.hasSum
  have hQR : HasSum (fun a : I × J ↦ q a.1 * r a.2) 1 := by
    have hRows (i : I) : HasSum (fun j ↦ q i * r j) (q i) := by
      simpa only [mul_one] using hR.mul_left (q i)
    let g (a : I × J) := q a.1 * r a.2
    have hg : Summable g :=
      (summable_prod_of_nonneg (fun a ↦ mul_nonneg (hq a.1) (hr a.2))).2
        ⟨fun i ↦ (hRows i).summable, by simpa only [(hRows _).tsum_eq] using hQ.summable⟩
    exact ((hg.hasSum.prod_fiberwise hRows).unique hQ) ▸ hg.hasSum
  have hCq := hasSum_crossEntropy_of_hasSum_rows p q hp hRow hq hq₁ hSq
  have hCr := (hasSum_crossEntropy_of_hasSum_rows (fun a : J × I ↦ p a.swap)
    r (fun a ↦ hp a.swap) hCol hr hr₁ hSr)
  have hCr' : HasSum (fun a : I × J ↦ p a * -Real.log (r a.2))
      (∑' j, Real.negMulLog (r j)) := (Equiv.prodComm I J).hasSum_iff.mpr hCr
  have hBound := ((hCq.add hCr').add hQR).sub hP
  rw [add_sub_cancel_right] at hBound
  have hpq (a : I × J) : p a ≤ q a.1 := le_hasSum (hRow a.1) a.2 (fun j _ ↦ hp (a.1, j))
  have hpr (a : I × J) : p a ≤ r a.2 := le_hasSum (hCol a.2) a.1 (fun i _ ↦ hp (i, a.2))
  have hB (a : I × J) : Real.negMulLog (p a) ≤
      p a * -Real.log (q a.1) + p a * -Real.log (r a.2) + q a.1 * r a.2 - p a :=
    negMulLog_le_crossEntropy (hp a) (hq a.1) (hr a.2) (hpq a) (hpr a)
  have hn (a : I × J) : 0 ≤ Real.negMulLog (p a) := Real.negMulLog_nonneg (hp a) ((hpq a).trans (hq₁ a.1))
  have hS := hBound.summable.of_nonneg_of_le hn hB
  refine ⟨hS, ?_⟩
  unfold spectralShannonEntropy
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hS,
    ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.negMulLog_nonneg (hq i) (hq₁ i)) hSq,
    ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ Real.negMulLog_nonneg (hr j) (hr₁ j)) hSr,
    ← ENNReal.ofReal_add (tsum_nonneg (fun i ↦ Real.negMulLog_nonneg (hq i) (hq₁ i)))
      (tsum_nonneg (fun j ↦ Real.negMulLog_nonneg (hr j) (hr₁ j)))]
  exact ENNReal.ofReal_le_ofReal (hasSum_le hB hS.hasSum hBound)

/-- In a product basis diagonalizing the output states, the input spectral
entropy is bounded by the sum of the two marginal spectral entropies. -/
theorem spectralShannonEntropy_le_basisMarginals {K I J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (basis : HilbertBasis (I × J) ℂ H) (ψ : K → H) (hψ : Orthonormal ℂ ψ)
    (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hP : HasSum p 1)
    (hS : Summable (fun k ↦ Real.negMulLog (p k)))
    (q : I → ℝ) (r : J → ℝ) (hQ : HasSum q 1) (hR : HasSum r 1)
    (hRow : ∀ i, HasSum (fun j ↦ spectralBasisWeights basis ψ p (i, j)) (q i))
    (hCol : ∀ j, HasSum (fun i ↦ spectralBasisWeights basis ψ p (i, j)) (r j))
    (hSq : Summable (fun i ↦ Real.negMulLog (q i))) (hSr : Summable (fun j ↦ Real.negMulLog (r j))) :
    spectralShannonEntropy p ≤ spectralShannonEntropy q + spectralShannonEntropy r := by
  have h : ∀ a, 0 ≤ spectralBasisWeights basis ψ p a :=
    fun a ↦ tsum_nonneg (fun k ↦ mul_nonneg (hp k) (sq_nonneg ‖basis.repr (ψ k) a‖))
  obtain ⟨hs, hle⟩ := spectralShannonEntropy_prod_le_marginals
    (spectralBasisWeights basis ψ p) q r h hQ hR hRow hCol hSq hSr
  exact (spectralShannonEntropy_le_basisWeights basis ψ hψ p hp hP hS hs).trans hle

end
end BoseEinstein
