import BoseEinstein.ColdCutPreparationEntropy

/-! # Finite spectral test matrices for the time-cut preparation -/

namespace BoseEinstein

open MeasureTheory InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem complex_re_sum (A : Finset I) (z : I → ℂ) :
    (∑ i ∈ A, z i).re = ∑ i ∈ A, (z i).re := map_sum Complex.reCLM z A

omit [CompleteSpace H] in
private theorem norm_sq_sum_smul_orthonormal (e : I → H) (he : Orthonormal ℂ e)
    (A : Finset I) (z : I → ℂ) : ‖∑ i ∈ A, z i • e i‖ ^ 2 = ∑ i ∈ A, Complex.normSq (z i) := by
  classical
  have hδ := orthonormal_iff_ite.mp he
  have hInner (i : I) (hi : i ∈ A) : ⟪e i, ∑ j ∈ A, z j • e j⟫_ℂ = z i := by
    rw [inner_sum]
    simp only [inner_smul_right, hδ, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, hi, ite_true]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  change Complex.re (∑ i ∈ A, ⟪z i • e i, ∑ j ∈ A, z j • e j⟫_ℂ) = _
  rw [complex_re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_smul_left, hInner i hi, mul_comm, Complex.mul_conj, Complex.ofReal_re]

private def preparationFiniteMatrix (e : I → H) (f : J → H) (A : Finset I) (B : Finset J)
    (z : I → J → ℂ) : H →L[ℂ] H :=
  ∑ i ∈ A, ∑ j ∈ B, z i j • rankOne ℂ (f j) (e i)

omit [CompleteSpace H] in
private theorem preparationFiniteMatrix_apply_basis [DecidableEq I] (e : I → H) (f : J → H)
    (he : Orthonormal ℂ e) (A : Finset I) (B : Finset J) (z : I → J → ℂ) (i : I) :
    preparationFiniteMatrix e f A B z (e i) = if i ∈ A then ∑ j ∈ B, z i j • f j else 0 := by
  classical
  have hδ := orthonormal_iff_ite.mp he
  calc
    _ = ∑ j ∈ B, ∑ k ∈ A, if k = i then z k j • f j else 0 := by
      rw [Finset.sum_comm]
      simp only [preparationFiniteMatrix, sum_apply, smul_apply,
        rankOne_apply, hδ, ite_smul, one_smul, zero_smul, smul_ite, smul_zero]
    _ = _ := by
      by_cases hi : i ∈ A <;> simp [Finset.sum_ite_eq', hi]

private theorem adjoint_preparationFiniteMatrix (e : I → H) (f : J → H)
    (A : Finset I) (B : Finset J) (z : I → J → ℂ) :
    (preparationFiniteMatrix e f A B z).adjoint = preparationFiniteMatrix f e B A (fun j i ↦ conj (z i j)) := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  simp only [preparationFiniteMatrix, star_sum, star_smul, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]
  exact Finset.sum_comm

private theorem sum_rectangle_extendZero [DecidableEq I] [DecidableEq J] (S : Finset (I × J)) (G : I × J → ℝ) :
    (∑ i ∈ S.image Prod.fst, ∑ j ∈ S.image Prod.snd, if (i, j) ∈ S then G (i, j) else 0) = ∑ p ∈ S, G p := by
  classical
  rw [← Finset.sum_product', ← Finset.sum_filter]
  have h : ((S.image Prod.fst) ×ˢ (S.image Prod.snd)).filter (fun p ↦ p ∈ S) = S := by
    ext p
    constructor
    · exact fun hp ↦ (Finset.mem_filter.mp hp).2
    · intro hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩, hp⟩
  rw [h]

set_option maxHeartbeats 1000000 in
private theorem preparationFiniteMatrix_spectralTrace (e : I → H) (f : J → H)
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) (r : I → ℝ) (s : J → ℝ)
    (S : Finset (I × J)) (z : I × J → ℂ) :
    ∃ V : H →L[ℂ] H,
      (∑' i, r i * (⟪e i, V (e i)⟫_ℂ).re) = ∑ p ∈ S, r p.1 * (conj ⟪f p.2, e p.1⟫_ℂ * z p).re ∧
      (∑' i, r i * ‖V (e i)‖ ^ 2) = ∑ p ∈ S, r p.1 * Complex.normSq (z p) ∧
      (∑' j, s j * ‖V.adjoint (f j)‖ ^ 2) = ∑ p ∈ S, s p.2 * Complex.normSq (z p) := by
  classical
  let A := S.image Prod.fst
  let B := S.image Prod.snd
  let Z (i : I) (j : J) := if (i, j) ∈ S then z (i, j) else 0
  let V := preparationFiniteMatrix e f A B Z
  have hVe (i : I) := preparationFiniteMatrix_apply_basis e f he A B Z i
  have hVf (j : J) : V.adjoint (f j) = if j ∈ B then ∑ i ∈ A, conj (Z i j) • e i else 0 := by
    rw [show V.adjoint = _ from adjoint_preparationFiniteMatrix e f A B Z]
    exact preparationFiniteMatrix_apply_basis f e hf B A (fun j i ↦ conj (Z i j)) j
  refine ⟨V, ?_, ?_, ?_⟩
  · rw [tsum_eq_sum (s := A) (fun i hi ↦ by rw [hVe i, ite_eq_right hi, inner_zero_right, Complex.zero_re, mul_zero])]
    rw [← sum_rectangle_extendZero S (fun p ↦ r p.1 * (conj ⟪f p.2, e p.1⟫_ℂ * z p).re)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hVe i, ite_eq_left hi, inner_sum, complex_re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right, ← inner_conj_symm (e i) (f j)]
    by_cases hij : (i, j) ∈ S
    · simp [Z, hij, mul_comm (z (i, j))]
    · simp [Z, hij]
  · rw [tsum_eq_sum (s := A) (fun i hi ↦ by rw [hVe i, ite_eq_right hi, norm_zero, zero_pow (by decide), mul_zero])]
    rw [← sum_rectangle_extendZero S (fun p ↦ r p.1 * Complex.normSq (z p))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hVe i, ite_eq_left hi, norm_sq_sum_smul_orthonormal f hf, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : (i, j) ∈ S <;> simp [Z, hij]
  · rw [tsum_eq_sum (s := B) (fun j hj ↦ by rw [hVf j, ite_eq_right hj, norm_zero, zero_pow (by decide), mul_zero])]
    rw [← sum_rectangle_extendZero S (fun p ↦ s p.2 * Complex.normSq (z p)), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hVf j, ite_eq_left hj, norm_sq_sum_smul_orthonormal e he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : (i, j) ∈ S <;> simp [Z, hij]

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 1000000 in
/-- Relative entropy decreases when two scalar densities prepare states with the same normalized
columns. The verification uses bounded observables in their occupied spectral families and all
finite mixed spectral matrices. -/
theorem preparation_relativeEntropy_le_of_spectralTraces (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : Ω → H) (hφ : AEStronglyMeasurable φ μ) (hφNorm : ∀ᵐ x ∂μ, ‖φ x‖ ≤ 1)
    (a : Ω → ℝ) (ha : Measurable a) (hA : ∀ x, 0 < a x)
    (e : I → H) (f : J → H) (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f)
    (r : I → ℝ) (s : J → ℝ) (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j)
    (hW : Summable (fun p : I × J ↦ r p.1 * Complex.normSq ⟪f p.2, e p.1⟫_ℂ))
    (hLogA : Integrable (fun x ↦ Real.log (a x)) μ)
    (hLogB : Summable (fun p : I × J ↦ r p.1 * Complex.normSq ⟪f p.2, e p.1⟫_ℂ * Real.log (s p.2 / r p.1)))
    (hMass : μ.real Set.univ = ∑' p : I × J, r p.1 * Complex.normSq ⟪f p.2, e p.1⟫_ℂ)
    (hPrepareP : ∀ V : H →L[ℂ] H,
      Integrable (fun x ↦ (⟪φ x, V (φ x)⟫_ℂ).re) μ ∧
        (∫ x, (⟪φ x, V (φ x)⟫_ℂ).re ∂μ) = ∑' i, r i * (⟪e i, V (e i)⟫_ℂ).re)
    (hPrepareQ : ∀ V : H →L[ℂ] H,
      Integrable (fun x ↦ a x * (⟪φ x, V (φ x)⟫_ℂ).re) μ ∧
        (∫ x, a x * (⟪φ x, V (φ x)⟫_ℂ).re ∂μ) = ∑' j, s j * (⟪f j, V (f j)⟫_ℂ).re) :
    (∑' p : I × J, r p.1 * Complex.normSq ⟪f p.2, e p.1⟫_ℂ * (Real.log (r p.1) - Real.log (s p.2))) ≤
      -(∫ x, Real.log (a x) ∂μ) := by
  apply preparation_relativeEntropy_le_of_finite_compression μ a (r ∘ Prod.fst) (s ∘ Prod.snd)
    (fun p : I × J ↦ ⟪f p.2, e p.1⟫_ℂ) ha hA (fun p ↦ hr p.1) (fun p ↦ hs p.2) hW hLogA hLogB hMass
  intro S z t ht
  obtain ⟨V, hV, hRight, hLeft⟩ := preparationFiniteMatrix_spectralTrace e f he hf r s S z
  obtain ⟨hP, hPe⟩ := hPrepareP V
  obtain ⟨hPr, hPre⟩ := hPrepareP (V.adjoint.comp V)
  obtain ⟨hQl, hQle⟩ := hPrepareQ (V.comp V.adjoint)
  have hR (x : H) : (⟪x, (V.adjoint.comp V) x⟫_ℂ).re = ‖V x‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (V x)).symm
  have hL (x : H) : (⟪x, (V.comp V.adjoint) x⟫_ℂ).re = ‖V.adjoint x‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (V.adjoint x)).symm
  simp only [hR] at hPr hPre
  simp only [hL] at hQl hQle
  have hC := preparation_compress_operator μ φ a hφ hφNorm ha (fun x ↦ (hA x).le) V ht.le hP hPr hQl
    (hPe.trans hV) (hPre.trans hRight) (hQle.trans hLeft)
  simpa only [Function.comp_apply, Complex.star_def, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc] using hC

end
end BoseEinstein
