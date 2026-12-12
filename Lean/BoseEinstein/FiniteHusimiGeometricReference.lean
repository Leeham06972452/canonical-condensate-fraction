import BoseEinstein.CanonicalSelectedHusimiEntropy
import BoseEinstein.RelativeEntropyReferenceDomination
import BoseEinstein.ProductDensities
import BoseEinstein.LocalStateIdentificationGaussian

/-!
# Actual ideal geometric reference for canonical Husimi outcomes
-/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

noncomputable section

open private measurable_finiteHusimiSpectralDensity finiteHusimiSpectralDensity_nonneg
  finiteHusimiSpectralDensity_domination from BoseEinstein.FiniteModeHusimiEntropy

variable {J I : Type*} [Fintype J] [Fintype I]

/-- The full ideal product of the one-mode geometric Husimi laws. -/
def geometricHusimiProduct (p : J → unitInterval) : Measure (J → ℂ) :=
  Measure.pi (fun j ↦ diagonalHusimiMeasure (fun n ↦ geometricMeasure (p j) {n}))

/-- The physical Gaussian density of the complete ideal product. -/
def geometricHusimiProductDensity (p : J → unitInterval) (z : J → ℂ) : ℝ :=
  ∏ j, (p j : ℝ) / Real.pi * Real.exp (-(p j : ℝ) * ‖z j‖ ^ 2)

private theorem geometricHusimiProductDensity_nonneg (p : J → unitInterval) (z : J → ℂ) :
    0 ≤ geometricHusimiProductDensity p z := Finset.prod_nonneg (fun j _ ↦
      mul_nonneg (div_nonneg (p j).property.1 Real.pi_pos.le) (Real.exp_nonneg _))

private theorem measurable_geometricHusimiProductDensity (p : J → unitInterval) : Measurable (geometricHusimiProductDensity p) := by
  have h (j : J) : Continuous (fun z : J → ℂ ↦ z j) := continuous_apply j
  unfold geometricHusimiProductDensity
  exact (by fun_prop : Continuous _).measurable

theorem isProbabilityMeasure_geometricHusimiProduct (p : J → unitInterval) (hp : ∀ j, 0 < (p j : ℝ)) :
    IsProbabilityMeasure (geometricHusimiProduct p) := by
  let (j : J) : IsProbabilityMeasure (diagonalHusimiMeasure (fun n ↦ geometricMeasure (p j) {n})) :=
    isProbabilityMeasure_geometricHusimi (fun h ↦ (hp j).ne' (congrArg Subtype.val h))
  unfold geometricHusimiProduct
  infer_instance

theorem geometricHusimiProduct_eq_withDensity (p : J → unitInterval) (hp : ∀ j, 0 < (p j : ℝ)) :
    geometricHusimiProduct p = volume.withDensity (fun z ↦ ENNReal.ofReal (geometricHusimiProductDensity p z)) := by
  let F (j : J) (z : ℂ) := ENNReal.ofReal ((p j : ℝ) / Real.pi * Real.exp (-(p j : ℝ) * ‖z‖ ^ 2))
  have h (j : J) : diagonalHusimiMeasure (fun n ↦ geometricMeasure (p j) {n}) = volume.withDensity (F j) :=
    diagonalHusimiMeasure_geometric (fun h ↦ (hp j).ne' (congrArg Subtype.val h))
  let (j : J) : IsProbabilityMeasure (diagonalHusimiMeasure (fun n ↦ geometricMeasure (p j) {n})) :=
    isProbabilityMeasure_geometricHusimi (fun h ↦ (hp j).ne' (congrArg Subtype.val h))
  let (j : J) : SigmaFinite (volume.withDensity (F j)) := (h j) ▸
    (inferInstance : SigmaFinite (diagonalHusimiMeasure (fun n ↦ geometricMeasure (p j) {n})))
  have hm (j : J) : Measurable (F j) := by unfold F; fun_prop
  simp_rw [geometricHusimiProduct, h]
  rw [prodMeasure_withDensity_eq _ _ hm]
  congr 1
  funext z
  rw [geometricHusimiProductDensity, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦
    mul_nonneg (div_nonneg (p j).property.1 Real.pi_pos.le) (Real.exp_nonneg _))]

/-- Original ideal occupation weight on a retained finite array of counts. -/
def finiteGeometricOccupationWeight (N : ℕ) (p : J → unitInterval) (a : J → Fin (N + 1)) : ℝ :=
  ∏ j, (p j : ℝ) * (1 - (p j : ℝ)) ^ (a j : ℕ)

private theorem finiteGeometricOccupationWeight_pos (N : ℕ) (p : J → unitInterval)
    (hp : ∀ j, 0 < (p j : ℝ)) (hp' : ∀ j, (p j : ℝ) < 1) (a : J → Fin (N + 1)) :
    0 < finiteGeometricOccupationWeight N p a := Finset.prod_pos (fun j _ ↦
      mul_pos (hp j) (pow_pos (sub_pos.mpr (hp' j)) _))

private theorem norm_husimiNumberCoefficient_sq (n : ℕ) (z : ℂ) :
    ‖husimiNumberCoefficient n z‖ ^ 2 = numberStateHusimiDensity n z := by
  rw [husimiNumberCoefficient, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm n, numberStateHusimiDensity]
  ring

private theorem norm_finiteHusimiAmplitude_standard_basis_sq {A : Type*} [Fintype A] (n : A → J → ℕ)
    (a : A) (z : J → ℂ) : ‖finiteHusimiAmplitude n ((EuclideanSpace.basisFun A ℂ) a) z‖ ^ 2 =
      ∏ j, numberStateHusimiDensity (n a j) (z j) := by
  classical
  simp only [finiteHusimiAmplitude, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  rw [Fintype.sum_eq_single a]
  · simp only [ite_true, mul_one, Complex.norm_conj, finiteHusimiCoefficient, norm_prod, ← Finset.prod_pow,
      norm_husimiNumberCoefficient_sq]
  · intro d hd
    rw [ite_eq_right hd, mul_zero]

private theorem finiteGeometricOccupationDensity_le [DecidableEq J] (N : ℕ) (p : J → unitInterval) (z : J → ℂ) :
    finiteHusimiSpectralDensity (fun a : J → Fin (N + 1) ↦ fun j ↦ (a j : ℕ))
      (EuclideanSpace.basisFun (J → Fin (N + 1)) ℂ) (finiteGeometricOccupationWeight N p) z ≤
        geometricHusimiProductDensity p z := by
  classical
  unfold finiteHusimiSpectralDensity finiteGeometricOccupationWeight geometricHusimiProductDensity
  simp_rw [norm_finiteHusimiAmplitude_standard_basis_sq, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : J) (a : Fin (N + 1)) ↦
    (p j : ℝ) * (1 - (p j : ℝ)) ^ (a : ℕ) * numberStateHusimiDensity a (z j))]
  apply Finset.prod_le_prod₀
  · intro j _
    exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (mul_nonneg (p j).property.1
      (pow_nonneg (sub_nonneg.mpr (p j).property.2) _)) (numberStateHusimiDensity_nonneg _ _))
  · intro j _
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((p j : ℝ) * (1 - (p j : ℝ)) ^ k) * numberStateHusimiDensity k (z j))]
    have h := hasSum_numberStateHusimiDensity_geometric (p j) (z j)
    exact (h.summable.sum_le_tsum _ (fun k _ ↦ mul_nonneg (mul_nonneg (p j).property.1
      (pow_nonneg (sub_nonneg.mpr (p j).property.2) _)) (numberStateHusimiDensity_nonneg _ _))).trans_eq h.tsum_eq

private theorem finite_spectral_relativeEntropy_nonneg {A : Type*} [Fintype A]
    (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ A)) (f : OrthonormalBasis A ℂ (EuclideanSpace ℂ A))
    (r : I → ℝ) (q : A → ℝ) (hr : ∀ i, 0 ≤ r i) (hR : ∑ i, r i = 1)
    (hq : ∀ a, 0 < q a) (hQ : ∑ a, q a = 1) :
    0 ≤ ∑ ia : I × A, r ia.1 * Complex.normSq ⟪f ia.2, e ia.1⟫_ℂ *
      (Real.log (r ia.1) - Real.log (q ia.2)) := by
  have h := finitePOVM_relativeEntropy_le (fun _ : Unit ↦ (LinearMap.id : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A))
    (Fintype.sum_unique _) (fun _ x ↦ by
      change 0 ≤ RCLike.re ⟪x, x⟫_ℂ
      rw [inner_self_eq_norm_sq]
      positivity)
    (fun _ _ _ ↦ rfl) e f r q hr hq
  have hP : finitePOVMWeight (LinearMap.id : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A) e r = 1 := by
    change (∑ i, r i * RCLike.re ⟪e i, e i⟫_ℂ) = 1
    simp only [inner_self_eq_norm_sq, e.orthonormal.norm_eq_one, one_pow, mul_one, hR]
  have hQ' : finitePOVMWeight (LinearMap.id : EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A) f q = 1 := by
    change (∑ a, q a * RCLike.re ⟪f a, f a⟫_ℂ) = 1
    simp only [inner_self_eq_norm_sq, f.orthonormal.norm_eq_one, one_pow, mul_one, hQ]
  dsimp only at h
  simpa only [hP, hQ', Real.log_one, sub_self, mul_zero, Finset.sum_const_zero] using h

/-- Continuous coherent relative entropy against the complete geometric
reference is bounded by the retained spectral entropy against the original
ideal weights. The reference keeps all occupations; compression is used only
to prove the bound on the finite support of the measured state. -/
theorem finiteHusimiSpectralMeasure_klDiv_geometricHusimiProduct_le [DecidableEq J] (N : ℕ) (p : J → unitInterval)
    (hp : ∀ j, 0 < (p j : ℝ)) (hp' : ∀ j, (p j : ℝ) < 1)
    (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ (J → Fin (N + 1))))
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hR : ∑ i, r i = 1) :
    klDiv (finiteHusimiSpectralMeasure (fun a : J → Fin (N + 1) ↦ fun j ↦ (a j : ℕ)) e r)
      (geometricHusimiProduct p) ≤ ENNReal.ofReal
      (∑ ia : I × (J → Fin (N + 1)), r ia.1 * Complex.normSq
        ⟪(EuclideanSpace.basisFun (J → Fin (N + 1)) ℂ) ia.2, e ia.1⟫_ℂ *
        (Real.log (r ia.1) - Real.log (finiteGeometricOccupationWeight N p ia.2))) := by
  classical
  let A := J → Fin (N + 1)
  let n (a : A) (j : J) := (a j : ℕ)
  let f := EuclideanSpace.basisFun A ℂ
  let g := finiteGeometricOccupationWeight N p
  let Z := ∑ a, g a
  let q (a : A) := g a / Z
  let μ := finiteHusimiSpectralMeasure n e r
  let ν := finiteHusimiSpectralMeasure n f q
  let ξ := geometricHusimiProduct p
  have hn : Function.Injective n := fun _ _ h ↦ funext (fun j ↦ Fin.ext (congrFun h j))
  have hg (a) : 0 < g a := finiteGeometricOccupationWeight_pos N p hp hp' a
  have hZ : 0 < Z := Finset.sum_pos (fun a _ ↦ hg a) Finset.univ_nonempty
  have hq (a) : 0 < q a := div_pos (hg a) hZ
  have hQ : (∑ a, q a) = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self hZ.ne'
  let : IsProbabilityMeasure μ := isProbabilityMeasure_finiteHusimiSpectralMeasure n hn e hr hR
  let : IsProbabilityMeasure ν := isProbabilityMeasure_finiteHusimiSpectralMeasure n hn f (fun a ↦ (hq a).le) hQ
  let : IsProbabilityMeasure ξ := isProbabilityMeasure_geometricHusimiProduct p hp
  let P := finiteHusimiSpectralDensity n e r
  let Q := finiteHusimiSpectralDensity n f q
  let G := geometricHusimiProductDensity p
  let : IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (P z))) := (inferInstance : IsProbabilityMeasure μ)
  let : IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (Q z))) := (inferInstance : IsProbabilityMeasure ν)
  have hξ : ξ = volume.withDensity (fun z ↦ ENNReal.ofReal (G z)) := geometricHusimiProduct_eq_withDensity p hp
  let : IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (G z))) := hξ ▸ (inferInstance : IsProbabilityMeasure ξ)
  have hDom (z) : Z * Q z ≤ G z := by
    have he : Z * Q z = finiteHusimiSpectralDensity n f g z := by
      simp only [Q, finiteHusimiSpectralDensity, Finset.mul_sum, ← mul_assoc, q]
      refine Finset.sum_congr rfl (fun a _ ↦ ?_)
      rw [mul_comm Z, div_mul_cancel₀ _ hZ.ne']
    rw [he]
    exact finiteGeometricOccupationDensity_le N p z
  have hMeasure := klDiv_le_of_reference_density_domination (volume : Measure (J → ℂ))
    (p := P) (q := Q) (d := G)
    (measurable_finiteHusimiSpectralDensity n e r) (measurable_finiteHusimiSpectralDensity n f q)
    (measurable_geometricHusimiProductDensity p) (finiteHusimiSpectralDensity_nonneg n e hr)
    (finiteHusimiSpectralDensity_nonneg n f (fun a ↦ (hq a).le)) (geometricHusimiProductDensity_nonneg p)
    (Finset.sum_nonneg (fun a _ ↦ inv_nonneg.mpr (hq a).le)) hZ
    (finiteHusimiSpectralDensity_domination n e f hr hR hq) hDom
  let U (ia : I × A) := r ia.1 * Complex.normSq ⟪f ia.2, e ia.1⟫_ℂ
  let V := ∑ ia : I × A, U ia * (Real.log (r ia.1) - Real.log (q ia.2))
  have hV₀ : 0 ≤ V := finite_spectral_relativeEntropy_nonneg e f r q hr hR hq hQ
  have hV : (klDiv μ ν).toReal ≤ V := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (finiteHusimiSpectralMeasure_klDiv_le n hn e f r q hr hR hq hQ)
    exact h.trans_eq (ENNReal.toReal_ofReal hV₀)
  have hMass : ∑ ia : I × A, U ia = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [U, ← Finset.mul_sum, Complex.normSq_eq_norm_sq, f.sum_sq_norm_inner_right,
      e.orthonormal.norm_eq_one, one_pow, mul_one, hR]
  have hLog (a : A) : Real.log (q a) = Real.log (g a) - Real.log Z := Real.log_div (hg a).ne' hZ.ne'
  have hCancels : V - Real.log Z = ∑ ia : I × A, U ia * (Real.log (r ia.1) - Real.log (g ia.2)) := by
    have hTerm (ia : I × A) : U ia * (Real.log (r ia.1) - Real.log (q ia.2)) =
        U ia * (Real.log (r ia.1) - Real.log (g ia.2)) + U ia * Real.log Z := by rw [hLog]; ring
    dsimp only [V]
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, hMass, one_mul, add_sub_cancel_right]
  change klDiv μ ξ ≤ _
  have h := hMeasure.trans (ENNReal.ofReal_le_ofReal (sub_le_sub_right hV (Real.log Z)))
  rw [← hξ, hCancels] at h
  exact h

/-- The exact joint canonical Husimi law measured against the full ideal
product is controlled by the spectral cost of its retained density. -/
theorem SectorSpectralTrial.exists_selectedHusimi_klDiv_geometricProduct_le
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) (S : Finset Mode) (p : S → unitInterval)
    (hp : ∀ j, 0 < (p j : ℝ)) (hp' : ∀ j, (p j : ℝ) < 1) :
    let A := SelectedModeCounts b.particles S
    ∃ (e : OrthonormalBasis (Fin (Fintype.card A)) ℂ (EuclideanSpace ℂ A)) (r : Fin (Fintype.card A) → ℝ),
      (∀ i, 0 ≤ r i) ∧ (∑ i, r i = 1) ∧
      s.selectedHusimiMeasure S =
        finiteHusimiSpectralMeasure (fun a : A ↦ fun j ↦ (a j : ℕ)) e r ∧
      klDiv (s.selectedHusimiMeasure S) (geometricHusimiProduct p) ≤ ENNReal.ofReal
        (∑ ia : Fin (Fintype.card A) × A, r ia.1 * Complex.normSq
          ⟪(EuclideanSpace.basisFun A ℂ) ia.2, e ia.1⟫_ℂ *
          (Real.log (r ia.1) - Real.log (finiteGeometricOccupationWeight b.particles p ia.2))) := by
  classical
  obtain ⟨e, r, hr, hR, hSpec⟩ := s.exists_selectedHusimiSpectrum S
  refine ⟨e, r, hr, hR, hSpec, ?_⟩
  rw [hSpec]
  exact finiteHusimiSpectralMeasure_klDiv_geometricHusimiProduct_le _ p hp hp' e r hr hR

end
end BoseEinstein
