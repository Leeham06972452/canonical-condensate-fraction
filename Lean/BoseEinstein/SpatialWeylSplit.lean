import BoseEinstein.LocalWeylGaussianAverage
import BoseEinstein.HilbertSumEffects

/-! # Weyl displacements on an orthogonal split of the orbital space -/

namespace BoseEinstein

open Filter Function Set
open scoped ComplexConjugate ENNReal InnerProductSpace
open private exponentialCombination_dense from BoseEinstein.LocalWeylCore

noncomputable section

variable {A H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem inner_linearCombination_self (u : A → H) (c : A →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ u c, Finsupp.linearCombination ℂ u c⟫_ℂ =
      c.sum (fun j b ↦ b * c.sum (fun i a ↦ conj a * ⟪u i, u j⟫_ℂ)) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
    inner_smul_left, inner_smul_right]

private theorem norm_linearCombination_eq_of_inner
    (u : A → H) (v : A → K) (h : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ) (c : A →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ u c‖ = ‖Finsupp.linearCombination ℂ v c‖ := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_linearCombination_self, h]

variable [CompleteSpace K]

/-- Matching Gram matrices extend a linear identification of generating
families to an isometry on the original Hilbert space. -/
def isometryOfDenseGram (u : A → H) (v : A → K)
    (hDense : Dense (Submodule.span ℂ (range u) : Set H))
    (h : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ) : H →ₗᵢ[ℂ] K :=
  (Finsupp.linearCombination ℂ v).extendOfIsometry (exponentialCombination_dense u hDense)
    (fun c ↦ (norm_linearCombination_eq_of_inner u v h c).symm)

@[simp] theorem isometryOfDenseGram_apply
    (u : A → H) (v : A → K) (hDense : Dense (Submodule.span ℂ (range u) : Set H))
    (h : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ) (i : A) :
    isometryOfDenseGram u v hDense h (u i) = v i := by
  simpa only [isometryOfDenseGram, Finsupp.linearCombination_single, one_smul] using
    (LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ v)
      (exponentialCombination_dense u hDense)
      (fun c ↦ (norm_linearCombination_eq_of_inner u v h c).symm) (Finsupp.single i 1))

section Columns

variable {J : Type*} {G F : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] (B : HilbertBasis J ℂ G)

/-- In exterior coordinates a simple product vector has one local vector
multiplied by each exterior expansion coefficient. -/
def spatialProductColumns (x : F) (y : G) : lp (fun _ : J ↦ F) 2 :=
  ⟨fun j ↦ B.repr y j • x, memℓp_gen (by
    have h := (hilbertSum_hasSum_norm_sq (B.repr y)).summable.mul_right (‖x‖ ^ 2)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, mul_pow] using h)⟩

@[simp] theorem spatialProductColumns_apply (x : F) (y : G) (j : J) :
    spatialProductColumns B x y j = B.repr y j • x := rfl

theorem inner_spatialProductColumns (x x' : F) (y y' : G) :
    ⟪spatialProductColumns B x y, spatialProductColumns B x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ := by
  rw [lp.inner_eq_tsum, ← B.repr.inner_map_map y y', lp.inner_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  simp only [spatialProductColumns_apply, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ring

end Columns

section Split

variable {E EI EO H FI FO J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup EI] [InnerProductSpace ℂ EI]
  [NormedAddCommGroup EO] [InnerProductSpace ℂ EO]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup FI] [InnerProductSpace ℂ FI] [CompleteSpace FI]
  [NormedAddCommGroup FO] [InnerProductSpace ℂ FO] [CompleteSpace FO]
  (I : E →ₗ[ℂ] EI) (O : E →ₗ[ℂ] EO)
  (hIO : ∀ x y, ⟪x, y⟫_ℂ = ⟪I x, I y⟫_ℂ + ⟪O x, O y⟫_ℂ)
  (e : E → H) (g : EI → FI) (f : EO → FO)
  (he : ∀ x y, ⟪e x, e y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
  (hg : ∀ x y, ⟪g x, g y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
  (hf : ∀ x y, ⟪f x, f y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
  (de : Dense (Submodule.span ℂ (range e) : Set H))
  (dg : Dense (Submodule.span ℂ (range g) : Set FI))
  (B : HilbertBasis J ℂ FO)

include hIO he hg hf in
omit [CompleteSpace H] [CompleteSpace FI] [CompleteSpace FO] in
private theorem spatialSplit_gram (x y : E) :
    ⟪e x, e y⟫_ℂ =
      ⟪spatialProductColumns B (g (I x)) (f (O x)), spatialProductColumns B (g (I y)) (f (O y))⟫_ℂ := by
  rw [he, hIO, Complex.exp_add, inner_spatialProductColumns, hg, hf]

/-- Split an exponential vector into the inside vector and exterior
coefficients, and extend this map to the full bosonic Fock space. -/
def spatialWeylSplitColumns : H →ₗᵢ[ℂ] lp (fun _ : J ↦ FI) 2 :=
  isometryOfDenseGram e (fun x ↦ spatialProductColumns B (g (I x)) (f (O x))) de
    (spatialSplit_gram I O hIO e g f he hg hf B)

omit [CompleteSpace H] [CompleteSpace FO] in
theorem spatialWeylSplitColumns_apply_exponential (x : E) :
    spatialWeylSplitColumns I O hIO e g f he hg hf de B (e x) =
      spatialProductColumns B (g (I x)) (f (O x)) :=
  isometryOfDenseGram_apply _ _ _ _ _

omit [CompleteSpace FO] in
/-- A Weyl displacement whose probe has zero exterior part acts on each
inside column by the corresponding local Weyl displacement. -/
theorem spatialWeylSplitColumns_weyl (z : E) (hz : O z = 0) (x : H) (j : J) :
    spatialWeylSplitColumns I O hIO e g f he hg hf de B
      (weylDisplacement e he de z x) j =
    weylDisplacement g hg dg (I z) (spatialWeylSplitColumns I O hIO e g f he hg hf de B x j) := by
  let U := (spatialWeylSplitColumns I O hIO e g f he hg hf de B).toContinuousLinearMap
  let V := (weylDisplacement e he de z).toLinearIsometry.toContinuousLinearMap
  let W := (weylDisplacement g hg dg (I z)).toLinearIsometry.toContinuousLinearMap
  let P := (lp.evalCLM ℂ (fun _ : J ↦ FI) 2 j).comp U
  have hEq : P.comp V = W.comp P := by
    apply ContinuousLinearMap.ext_on de
    rintro _ ⟨y, rfl⟩
    have hs : weylDisplacementScalar z y = weylDisplacementScalar (I z) (I y) := by
      unfold weylDisplacementScalar
      rw [hIO z z, hIO z y, hz, inner_zero_left, inner_zero_left, add_zero, add_zero]
    change spatialWeylSplitColumns I O hIO e g f he hg hf de B
      (weylDisplacement e he de z (e y)) j =
      weylDisplacement g hg dg (I z) (spatialWeylSplitColumns I O hIO e g f he hg hf de B (e y) j)
    rw [weylDisplacement_apply_exponential, map_smul, lp.coeFn_smul, Pi.smul_apply,
      spatialWeylSplitColumns_apply_exponential, spatialWeylSplitColumns_apply_exponential,
      spatialProductColumns_apply, spatialProductColumns_apply, map_smul, weylDisplacement_apply_exponential,
      map_add I, map_add O, hz, zero_add, hs, smul_comm]
  exact DFunLike.congr_fun hEq x

omit [CompleteSpace FO] in
theorem inner_weyl_eq_tsum_spatialWeylSplitColumns (z : E) (hz : O z = 0) (x y : H) :
    ⟪x, weylDisplacement e he de z y⟫_ℂ =
      ∑' j, ⟪spatialWeylSplitColumns I O hIO e g f he hg hf de B x j,
        weylDisplacement g hg dg (I z) (spatialWeylSplitColumns I O hIO e g f he hg hf de B y j)⟫_ℂ := by
  rw [← (spatialWeylSplitColumns I O hIO e g f he hg hf de B).inner_map_map x,
    lp.inner_eq_tsum]
  exact tsum_congr fun j ↦ congrArg _
    (spatialWeylSplitColumns_weyl I O hIO e g f he hg hf de dg B z hz y j)

end Split

end
end BoseEinstein
