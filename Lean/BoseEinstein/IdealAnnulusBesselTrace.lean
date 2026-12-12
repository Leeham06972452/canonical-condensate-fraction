import BoseEinstein.TraceComparison

/-!
# Trace lower bounds for cutoff families

Applying a contraction to an orthonormal family preserves a Bessel
bound on the images. The spectral Jensen estimate uses the squared
norm of each image as its weight in the trace.
-/

namespace BoseEinstein

open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

/-- An orthonormal family mapped by a contractive operator is a Bessel
family with constant one. -/
theorem sum_inner_sq_le_of_contracting_orthonormal {Ω H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K) (hA : ‖A‖ ≤ 1) (ψ : Ω → H) (hψ : Orthonormal ℂ ψ)
    (s : Finset Ω) (x : K) :
    ∑ α ∈ s, ‖⟪A (ψ α), x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let A' := ContinuousLinearMap.adjoint A
  have hA' : ‖A'‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map A).trans_le hA
  have hbound : ‖A' x‖ ≤ ‖x‖ :=
    (A'.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hA')
  calc
    _ = ∑ α ∈ s, ‖⟪ψ α, A' x⟫_ℂ‖ ^ 2 := Finset.sum_congr rfl fun α _ ↦ by
      rw [show ⟪ψ α, A' x⟫_ℂ = ⟪A (ψ α), x⟫_ℂ from A.adjoint_inner_right (ψ α) x]
    _ ≤ ‖A' x‖ ^ 2 := hψ.sum_inner_products_le _
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hbound 2

/-- The diagonal Boltzmann term of a trial vector of arbitrary norm. -/
def trialBoltzmannWeight (T : Temperature) (squaredNorm energy : ℝ) : ℝ :=
  squaredNorm * Real.exp (-(energy / squaredNorm) / T.val)

/-- The diagonal Boltzmann sum of a finite Bessel family is bounded by the
canonical trace. The form energy bound belongs to the unnormalized vectors. -/
theorem boltzmannTrace_lower_of_besselTrials {ι Ω H : Type*} [Fintype Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Temperature) (B : HilbertBasis ι ℂ H) (E : ι → ℝ)
    (hTrace : Summable (boltzmannWeight E T)) (ψ : Ω → H) (e : Ω → ℝ)
    (hBessel : ∀ i, (∑ α, ‖B.repr (ψ α) i‖ ^ 2) ≤ 1)
    (hMean : ∀ α, ∃ m, HasSum (fun i ↦ E i * ‖B.repr (ψ α) i‖ ^ 2) m ∧ m ≤ e α) :
    (∑ α, trialBoltzmannWeight T (‖ψ α‖ ^ 2) (e α)) ≤ partitionFunction E T := by
  classical
  let A (α : Ω) (i : ι) := ‖B.repr (ψ α) i‖ ^ 2
  have hA (α : Ω) (i : ι) : 0 ≤ A α i := sq_nonneg _
  have hsummable (α : Ω) : Summable (fun i ↦ boltzmannWeight E T i * A α i) := by
    apply hTrace.of_nonneg_of_le (fun i ↦ mul_nonneg (boltzmannWeight_pos E T i).le (hA α i))
    intro i
    apply mul_le_of_le_one_right (boltzmannWeight_pos E T i).le
    exact (Finset.single_le_sum (fun β _ ↦ hA β i) (Finset.mem_univ α)).trans (hBessel i)
  have hpoint (α : Ω) : trialBoltzmannWeight T (‖ψ α‖ ^ 2) (e α) ≤
      ∑' i, boltzmannWeight E T i * A α i := by
    let S := ‖ψ α‖ ^ 2
    have hS₀ : 0 ≤ S := sq_nonneg _
    by_cases hS : S = 0
    · change S * Real.exp (-(e α / S) / T.val) ≤ _
      rw [hS, zero_mul]
      exact tsum_nonneg fun i ↦ mul_nonneg (boltzmannWeight_pos E T i).le (hA α i)
    have hSpos : 0 < S := lt_of_le_of_ne hS₀ (Ne.symm hS)
    let p (i : ι) := A α i / S
    have hA' : HasSum (A α) S := by
      simpa only [A, S, ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map] using
        lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr (ψ α))
    have hp (i : ι) : 0 ≤ p i := div_nonneg (hA α i) hS₀
    have hpSum : HasSum p 1 := by
      have h := hA'.div_const S
      rwa [div_self hS] at h
    obtain ⟨m, hm, hme⟩ := hMean α
    have hm' : HasSum (fun i ↦ E i * p i) (m / S) :=
      (hm.div_const S).congr_fun (fun i ↦ by change E i * (A α i / S) = _; rw [mul_div_assoc])
    have hweight : Summable (fun i ↦ boltzmannWeight E T i * p i) :=
      hTrace.of_nonneg_of_le (fun i ↦ mul_nonneg (boltzmannWeight_pos E T i).le (hp i))
        (fun i ↦ mul_le_of_le_one_right (boltzmannWeight_pos E T i).le
          (le_hasSum hpSum i (fun j _ ↦ hp j)))
    have hj := exp_neg_div_le_weighted_sum T E p hp hpSum hm'
      ((div_le_div_iff_of_pos_right hSpos).2 hme) hweight
    change S * Real.exp (-(e α / S) / T.val) ≤ _
    refine (mul_le_mul_of_nonneg_left hj hS₀).trans_eq ?_
    rw [← hweight.tsum_mul_left S]
    apply tsum_congr
    intro i
    change S * (boltzmannWeight E T i * (A α i / S)) = _
    field_simp [hS]
  refine (Finset.sum_le_sum (fun α _ ↦ hpoint α)).trans ?_
  have hs := hasSum_sum (s := Finset.univ) (fun α _ ↦ (hsummable α).hasSum)
  refine hasSum_le (fun i ↦ ?_) hs hTrace.hasSum
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (boltzmannWeight_pos E T i).le (hBessel i)

end
end BoseEinstein
