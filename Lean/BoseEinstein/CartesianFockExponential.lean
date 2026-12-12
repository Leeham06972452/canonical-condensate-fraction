import BoseEinstein.LocalWeylGaussianAverage

/-! # Exponential vectors in the symmetric Cartesian cut -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology
open private cartesianCutVolume memLp_cartesianCoherentAmplitude
  from BoseEinstein.CanonicalTerminalCoherentProjection
open private cartesianCutRelabel cartesianCutRelabel_ae from BoseEinstein.CanonicalTerminalSymmetricCut
open private terminalConfigurationLift measurePreserving_terminalConfigurationLift
  terminalCartesianLift terminalConfigurationProject_lift from BoseEinstein.CanonicalTerminalModalFock
open private eq_of_inner_weylExponential from BoseEinstein.LocalWeylGaussianAverage

noncomputable section

variable (Q : Set (Fin 3 → ℝ))

/-- The one-particle Hilbert space of the Cartesian terminal cut. -/
abbrev CartesianCutOrbital := Lp ℂ 2 (cartesianCutVolume Q)

private theorem measurable_cartesianCutOrbital (u : CartesianCutOrbital Q) : Measurable u :=
  (Lp.stronglyMeasurable u).measurable

private theorem integrable_cartesianCutOrbital_sq (u : CartesianCutOrbital Q) :
    Integrable (fun x ↦ ‖u x‖ ^ 2) (cartesianCutVolume Q) :=
  (Lp.memLp u).integrable_norm_pow (by decide)

/-- The unnormalized position exponential vector of a local orbital. -/
def cartesianFockExponential (u : CartesianCutOrbital Q) : cartesianSymmetricFock Q :=
  (Real.exp (‖u‖ ^ 2 / 2) : ℂ) • cartesianSymmetricCoherentVector Q
    (measurable_cartesianCutOrbital Q u) (integrable_cartesianCutOrbital_sq Q u)

private theorem coherentIntensity_cartesianCutOrbital_real (u : CartesianCutOrbital Q) :
    (coherentIntensity (cartesianCutVolume Q) u).real univ = ‖u‖ ^ 2 := by
  rw [measureReal_def, coherentIntensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_cartesianCutOrbital_sq Q u)
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), integral_lp_norm_sq]

private theorem cartesianFockExponential_sector_ae (u : CartesianCutOrbital Q) (n : ℕ) :
    (cartesianFockExponential Q u).val n =ᵐ[Measure.pi fun _ : Fin n ↦ cartesianCutVolume Q]
      fun X ↦ (∏ i, u (X i)) / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  let hφ := measurable_cartesianCutOrbital Q u
  let hφ₂ := integrable_cartesianCutOrbital_sq Q u
  let a : ℂ := Real.exp (‖u‖ ^ 2 / 2)
  let f := cartesianCoherentSector hφ hφ₂ n
  change a • f =ᵐ[_] _
  have hf : f =ᵐ[Measure.pi fun _ : Fin n ↦ cartesianCutVolume Q]
      coherentSectorAmplitude (cartesianCutVolume Q) u n :=
    (memLp_cartesianCoherentAmplitude hφ hφ₂ n).coeFn_toLp
  filter_upwards [Lp.coeFn_smul a f, hf] with X hX hF
  rw [hX, Pi.smul_apply, hF, coherentSectorAmplitude, coherentIntensity_cartesianCutOrbital_real]
  have ha : (a : ℂ) * (↑(Real.exp (-(‖u‖ ^ 2) / 2) / Real.sqrt (n.factorial : ℝ)) : ℂ) =
      (↑(Real.sqrt (n.factorial : ℝ)) : ℂ)⁻¹ := by
    dsimp only [a]
    rw [← Complex.ofReal_mul, ← mul_div_assoc, ← Real.exp_add, show ‖u‖ ^ 2 / 2 + -(‖u‖ ^ 2) / 2 = 0 by ring,
      Real.exp_zero, one_div, Complex.ofReal_inv]
  rw [smul_eq_mul, ← mul_assoc, ha, div_eq_mul_inv, mul_comm]

/-- The Gram kernel in each particle sector is the corresponding divided
power of the one-particle inner product. -/
theorem inner_cartesianFockExponential_sector (u v : CartesianCutOrbital Q) (n : ℕ) :
    ⟪(cartesianFockExponential Q u).val n, (cartesianFockExponential Q v).val n⟫_ℂ =
      ⟪u, v⟫_ℂ ^ n / n.factorial := by
  let d : ℂ := Real.sqrt (n.factorial : ℝ)
  let G (X : Fin n → Fin 3 → ℝ) := ∏ i, ⟪u (X i), v (X i)⟫_ℂ
  rw [L2.inner_def]
  have h : (fun X ↦ ⟪(cartesianFockExponential Q u).val n X, (cartesianFockExponential Q v).val n X⟫_ℂ)
      =ᵐ[Measure.pi fun _ : Fin n ↦ cartesianCutVolume Q] (fun X ↦ G X / (n.factorial : ℂ)) := by
    filter_upwards [cartesianFockExponential_sector_ae Q u n, cartesianFockExponential_sector_ae Q v n]
      with X hU hV
    rw [hU, hV, RCLike.inner_apply]
    change ((∏ i, v (X i)) / d) * conj ((∏ i, u (X i)) / d) = _
    have hd : conj d = d := Complex.conj_ofReal _
    have hSq : d * d = (n.factorial : ℂ) := by
      rw [← sq]
      change (↑(Real.sqrt (n.factorial : ℝ)) : ℂ) ^ 2 = _
      exact_mod_cast Real.sq_sqrt (show 0 ≤ (n.factorial : ℝ) by positivity)
    rw [map_div₀, hd, div_mul_div_comm, hSq, map_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [integral_congr_ae h, integral_div]
  congr 1
  change (∫ X : Fin n → Fin 3 → ℝ, ∏ i, ⟪u (X i), v (X i)⟫_ℂ
    ∂Measure.pi fun _ : Fin n ↦ cartesianCutVolume Q) = _
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin n) x ↦ ⟪u x, v x⟫_ℂ)
    (μ := fun _ : Fin n ↦ cartesianCutVolume Q)]
  simp only [← L2.inner_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The actual symmetric Cartesian exponential vectors have the full
coherent Gram kernel, with the physical local one-particle volume. -/
theorem inner_cartesianFockExponential (u v : CartesianCutOrbital Q) :
    ⟪cartesianFockExponential Q u, cartesianFockExponential Q v⟫_ℂ = Complex.exp ⟪u, v⟫_ℂ := by
  change ⟪(cartesianFockExponential Q u).val, (cartesianFockExponential Q v).val⟫_ℂ = _
  rw [lp.inner_eq_tsum]
  simp_rw [inner_cartesianFockExponential_sector Q]
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp ⟪u, v⟫_ℂ).tsum_eq

theorem cartesianFockExponential_sector_smul (z : ℂ) (u : CartesianCutOrbital Q) (n : ℕ) :
    (cartesianFockExponential Q (z • u)).val n =
      z ^ n • (cartesianFockExponential Q u).val n := by
  let p := cartesianFockExponential Q u
  have hAll : ∀ᵐ X ∂Measure.pi (fun _ : Fin n ↦ cartesianCutVolume Q),
      ∀ i, (z • u) (X i) = z • u (X i) :=
    ae_all_iff.mpr fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ cartesianCutVolume Q) i).ae (Lp.coeFn_smul z u)
  apply Lp.ext
  filter_upwards [cartesianFockExponential_sector_ae Q (z • u) n,
    cartesianFockExponential_sector_ae Q u n, hAll, Lp.coeFn_smul (z ^ n) (p.val n)]
    with X hZu hU hX hZ
  rw [hZu, hZ, Pi.smul_apply]
  change ((∏ i, (z • u) (X i)) / (Real.sqrt (n.factorial : ℝ) : ℂ)) = z ^ n • p.val n X
  rw [show p.val n X = _ from hU]
  simp_rw [hX, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]

/-- Vanishing against all local exponentials gives vanishing sector by
sector against the corresponding pure tensor powers. -/
theorem inner_cartesianFockExponential_sector_eq_zero_of_total_overlap
    (v : cartesianSymmetricFock Q) (h : ∀ u, ⟪v, cartesianFockExponential Q u⟫_ℂ = 0)
    (u : CartesianCutOrbital Q) (n : ℕ) :
    ⟪v.val n, (cartesianFockExponential Q u).val n⟫_ℂ = 0 := by
  let c (k : ℕ) := ⟪v.val k, (cartesianFockExponential Q u).val k⟫_ℂ
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hCoeff (z : ℂ) (k : ℕ) :
      p k (fun _ ↦ z) = ⟪v.val k, (cartesianFockExponential Q (z • u)).val k⟫_ℂ := by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, cartesianFockExponential_sector_smul,
      inner_smul_right]
    change c k * z ^ k = z ^ k * c k
    exact mul_comm _ _
  have hRadius : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    let w := (cartesianFockExponential Q ((r : ℝ) • u)).val
    have hMul := lp.summable_mul (p := 2) (q := 2)
      (by rw [Real.holderConjugate_iff]; norm_num) v.val w
    have hS := Summable.of_nonneg_of_le
      (g := fun k ↦ ‖⟪v.val k, w k⟫_ℂ‖) (fun _ ↦ norm_nonneg _) (fun k ↦ norm_inner_le_norm _ _) hMul
    refine hS.congr (fun k ↦ ?_)
    have hn := congrArg norm (hCoeff ((r : ℝ) : ℂ) k)
    change ‖FormalMultilinearSeries.ofScalars ℂ c k (fun _ ↦ ((r : ℝ) : ℂ))‖ = ‖⟪v.val k, w k⟫_ℂ‖ at hn
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] at hn
    rw [FormalMultilinearSeries.ofScalars_norm, ← hn, mul_comm]
  have hSeries : HasFPowerSeriesOnBall (fun z : ℂ ↦ ⟪v, cartesianFockExponential Q (z • u)⟫_ℂ) p 0 ⊤ := by
    refine ⟨hRadius.ge, by simp, fun {z} _ ↦ ?_⟩
    rw [zero_add]
    change HasSum (fun k ↦ p k (fun _ ↦ z))
      ⟪v.val, (cartesianFockExponential Q (z • u)).val⟫_ℂ
    simp_rw [hCoeff]
    exact lp.hasSum_inner (𝕜 := ℂ) v.val (cartesianFockExponential Q (z • u)).val
  have hZero : p = 0 := hSeries.hasFPowerSeriesAt.eq_zero_of_eventually (Eventually.of_forall fun z ↦ h (z • u))
  have hn := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n (fun _ ↦ 1)) hZero
  simpa only [p, c, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    FormalMultilinearSeries.zero_apply, zero_apply] using hn

private theorem memLp_cartesianTensorPower {n : ℕ} (u : Fin n → CartesianCutOrbital Q) :
    MemLp (fun X : Fin n → Fin 3 → ℝ ↦ ∏ i, u i (X i)) 2
      (Measure.pi fun _ : Fin n ↦ cartesianCutVolume Q) := by
  have hProd : Measurable (fun X : Fin n → Fin 3 → ℝ ↦ ∏ i, u i (X i)) :=
    Finset.measurable_fun_prod _ (fun i _ ↦ (measurable_cartesianCutOrbital Q (u i)).comp (measurable_pi_apply i))
  apply (memLp_two_iff_integrable_sq_norm hProd.aestronglyMeasurable).mpr
  have h := Integrable.fintype_prod (μ := fun _ : Fin n ↦ cartesianCutVolume Q)
    (fun i ↦ integrable_cartesianCutOrbital_sq Q (u i))
  simpa only [norm_prod, Finset.prod_pow] using h

private def cartesianTensorPower {n : ℕ} (u : Fin n → CartesianCutOrbital Q) :
    CartesianCutSector Q n :=
  (memLp_cartesianTensorPower Q u).toLp _

private theorem cartesianTensorPower_ae {n : ℕ} (u : Fin n → CartesianCutOrbital Q) :
    cartesianTensorPower Q u =ᵐ[Measure.pi fun _ : Fin n ↦ cartesianCutVolume Q]
      fun X ↦ ∏ i, u i (X i) :=
  (memLp_cartesianTensorPower Q u).coeFn_toLp

private theorem tensorCoefficient_eq_integral {n : ℕ} (v : CartesianCutSector Q n)
    (u : Fin n → CartesianCutOrbital Q) :
    ⟪v, cartesianTensorPower Q u⟫_ℂ =
      ∫ X : Fin n → Fin 3 → ℝ, conj (v X) * ∏ i, u i (X i)
        ∂Measure.pi (fun _ : Fin n ↦ cartesianCutVolume Q) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cartesianTensorPower_ae Q u] with X hX
  change ⟪v X, cartesianTensorPower Q u X⟫_ℂ = _
  rw [hX, RCLike.inner_apply, mul_comm]

private theorem integrable_tensorCoefficient {n : ℕ} (v : CartesianCutSector Q n)
    (u : Fin n → CartesianCutOrbital Q) :
    Integrable (fun X : Fin n → Fin 3 → ℝ ↦ conj (v X) * ∏ i, u i (X i))
      (Measure.pi (fun _ : Fin n ↦ cartesianCutVolume Q)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) v (cartesianTensorPower Q u)).congr
  filter_upwards [cartesianTensorPower_ae Q u] with X hX
  change ⟪v X, cartesianTensorPower Q u X⟫_ℂ = _
  rw [hX, RCLike.inner_apply, mul_comm]

private theorem tensorCoefficient_perm {n : ℕ} (v : CartesianCutSector Q n)
    (hv : ∀ σ : Equiv.Perm (Fin n), cartesianCutRelabel Q n σ v = v)
    (u : Fin n → CartesianCutOrbital Q) (σ : Equiv.Perm (Fin n)) :
    ⟪v, cartesianTensorPower Q (u ∘ σ)⟫_ℂ = ⟪v, cartesianTensorPower Q u⟫_ℂ := by
  let m := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Fin 3 → ℝ) σ
  have hm := measurePreserving_piCongrLeft (fun _ : Fin n ↦ cartesianCutVolume Q) σ
  let G (X : Fin n → Fin 3 → ℝ) := conj (v X) * ∏ i, u i (X i)
  rw [tensorCoefficient_eq_integral, tensorCoefficient_eq_integral]
  refine Eq.trans ?_ (hm.integral_comp' G)
  apply integral_congr_ae
  have hv' := cartesianCutRelabel_ae Q n σ.symm v
  rw [hv σ.symm] at hv'
  filter_upwards [hv'] with X hX
  have hmX : m X = X ∘ σ.symm := by
    funext i
    simp [m, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  change conj (v X) * (∏ i, u (σ i) (X i)) = conj (v (m X)) * (∏ i, u i (m X i))
  rw [hmX, ← hX]
  congr 1
  simpa [Function.comp_apply] using Equiv.prod_comp σ (fun i ↦ u i ((X ∘ σ.symm) i))

private def tensorAssignmentCounts {n : ℕ} (k : Fin n → Fin n) : Fin n →₀ ℕ :=
  ∑ i, Finsupp.single (k i) 1

private theorem tensorAssignmentCounts_apply {n : ℕ} (k : Fin n → Fin n) (j : Fin n) :
    tensorAssignmentCounts k j = Fintype.card {i : Fin n // k i = j} := by
  classical
  simp only [tensorAssignmentCounts, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem tensorAssignment_injective {n : ℕ} (k : Fin n → Fin n)
    (hk : tensorAssignmentCounts k = tensorAssignmentCounts id) : Function.Injective k := by
  intro i j hij
  have hCard : Fintype.card {a : Fin n // k a = k i} ≤ 1 := by
    rw [← tensorAssignmentCounts_apply, hk, tensorAssignmentCounts_apply]
    simp
  exact congrArg Subtype.val (Fintype.card_le_one_iff.mp hCard ⟨i, rfl⟩ ⟨j, hij.symm⟩)

private theorem eval_tensorAssignmentCounts {n : ℕ} (z : Fin n → ℂ) (k : Fin n → Fin n) :
    (tensorAssignmentCounts k).prod (fun i m ↦ z i ^ m) = ∏ i, z (k i) := by
  classical
  unfold tensorAssignmentCounts
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ ↦ pow_add _),
      ih]
    rw [Finsupp.prod_single_index (h := fun j m ↦ z j ^ m) (pow_zero _), pow_one]

/-- Pure tensor powers are total among symmetric (n)-particle waves
against every labelled product of local orbitals. The square-free coefficient
in a finite polynomial extracts the symmetrized labelled product. -/
theorem inner_cartesianTensorPower_eq_zero_of_power_overlap {n : ℕ} (v : CartesianCutSector Q n)
    (hv : ∀ σ : Equiv.Perm (Fin n), cartesianCutRelabel Q n σ v = v)
    (h : ∀ u : CartesianCutOrbital Q, ⟪v, (cartesianFockExponential Q u).val n⟫_ℂ = 0)
    (u : Fin n → CartesianCutOrbital Q) :
    ⟪v, cartesianTensorPower Q u⟫_ℂ = 0 := by
  classical
  let C (k : Fin n → Fin n) := ⟪v, cartesianTensorPower Q (u ∘ k)⟫_ℂ
  let P : MvPolynomial (Fin n) ℂ := ∑ k : Fin n → Fin n, MvPolynomial.monomial (tensorAssignmentCounts k) (C k)
  have hEval (z : Fin n → ℂ) :
      MvPolynomial.eval z P =
        ∫ X : Fin n → Fin 3 → ℝ, conj (v X) * ∏ i, ∑ j, z j * u j (X i)
          ∂Measure.pi (fun _ : Fin n ↦ cartesianCutVolume Q) := by
    simp only [P, map_sum, MvPolynomial.eval_monomial, eval_tensorAssignmentCounts]
    simp_rw [Fintype.prod_sum (κ := fun _ : Fin n ↦ Fin n), Finset.mul_sum, Finset.prod_mul_distrib]
    have hEq (k : Fin n → Fin n) : C k * (∏ i, z (k i)) =
        ∫ X : Fin n → Fin 3 → ℝ, conj (v X) * ((∏ i, z (k i)) * ∏ i, u (k i) (X i))
          ∂Measure.pi (fun _ : Fin n ↦ cartesianCutVolume Q) := by
      rw [show C k = _ from tensorCoefficient_eq_integral Q v (u ∘ k), mul_comm, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun X ↦ by
        change _ * (conj (v X) * (∏ i, u (k i) (X i))) =
          conj (v X) * (_ * (∏ i, u (k i) (X i)))
        ring
    simp_rw [hEq]
    symm
    refine integral_finsetSum _ (fun k _ ↦ ?_)
    have hI := (integrable_tensorCoefficient Q v (u ∘ k)).const_mul (∏ i, z (k i))
    exact hI.congr (Eventually.of_forall fun X ↦ by
      change _ * (conj (v X) * (∏ i, u (k i) (X i))) =
        conj (v X) * (_ * (∏ i, u (k i) (X i)))
      ring)
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero, hEval]
    let U : CartesianCutOrbital Q := ∑ j, z j • u j
    have hA : U =ᵐ[cartesianCutVolume Q] fun x ↦ ∑ j, z j * u j x := by
      have hU := Lp.coeFn_finsetSum (μ := cartesianCutVolume Q) Finset.univ (fun j ↦ z j • u j)
      filter_upwards [hU, ae_all_iff.mpr (fun j ↦ Lp.coeFn_smul (z j) (u j))] with x hUx hZ
      rw [hUx, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      exact hZ j
    have hX := ae_all_iff.mpr (fun i : Fin n ↦ (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n ↦ cartesianCutVolume Q) i).ae hA)
    have hInt := h U
    rw [L2.inner_def] at hInt
    have hF : (fun X : Fin n → Fin 3 → ℝ ↦ conj (v X) * ∏ i, ∑ j, z j * u j (X i))
        =ᵐ[Measure.pi (fun _ : Fin n ↦ cartesianCutVolume Q)]
          fun X ↦ ⟪v X, (cartesianFockExponential Q U).val n X⟫_ℂ * (Real.sqrt (n.factorial : ℝ) : ℂ) := by
      filter_upwards [hX, cartesianFockExponential_sector_ae Q U n] with X hY hU
      rw [hU, RCLike.inner_apply]
      simp_rw [← hY]
      field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < (n.factorial : ℝ))]
    rw [integral_congr_ae hF, integral_mul_const, hInt, zero_mul]
  have hCoeff := congrArg (fun p : MvPolynomial (Fin n) ℂ ↦
    p.coeff (tensorAssignmentCounts (id : Fin n → Fin n))) hP
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero] at hCoeff
  rw [← Finset.sum_filter] at hCoeff
  let S := (Finset.univ : Finset (Fin n → Fin n)).filter
    (fun k ↦ tensorAssignmentCounts k = tensorAssignmentCounts id)
  have hC (k : Fin n → Fin n) (hk : k ∈ S) : C k = C id := by
    have hInj := tensorAssignment_injective k (Finset.mem_filter.mp hk).2
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective k ⟨hInj, Finite.injective_iff_surjective.mp hInj⟩
    exact tensorCoefficient_perm Q v hv u σ
  have hSum : (∑ k ∈ S, C k) = S.card • C id := by
    rw [Finset.sum_congr rfl (fun k hk ↦ hC k hk), Finset.sum_const]
  have hNonempty : S.Nonempty := ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hZ : (S.card : ℂ) * C id = 0 := by
    rw [← nsmul_eq_mul, ← hSum]
    exact hCoeff
  exact (mul_eq_zero.mp hZ).resolve_left (Nat.cast_ne_zero.mpr hNonempty.card_ne_zero)

/-- The same exact exponential family transported into modal Fock. -/
def cartesianModalExponential (L : SideLength) (u : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    OccupationAmplitudes GrandOccupation :=
  cartesianModalFockEquiv L (cartesianFockExponential (cartesianTerminalCube L.val) u)

theorem inner_cartesianModalExponential (L : SideLength)
    (u v : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    ⟪cartesianModalExponential L u, cartesianModalExponential L v⟫_ℂ = Complex.exp ⟪u, v⟫_ℂ := by
  rw [cartesianModalExponential, cartesianModalExponential, (cartesianModalFockEquiv L).inner_map_map]
  exact inner_cartesianFockExponential _ u v

private theorem memLp_cartesianPlaneWave (L : SideLength) (k : Mode) :
    MemLp (fun x ↦ planeWave L k (localTorusPositionProject L x)) 2
      (cartesianCutVolume (cartesianTerminalCube L.val)) := by
  have hWave : Continuous (planeWave L k) := continuous_const.mul
    (continuous_finsetProd _ (fun j _ ↦ (fourier (k j)).continuous.comp (continuous_apply j)))
  refine MemLp.of_bound (hWave.comp (continuous_localTorusPositionProject L)).aestronglyMeasurable
    (Real.sqrt (L.val ^ 3))⁻¹ (Eventually.of_forall fun x ↦ ?_)
  rw [planeWave, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_prod]
  simp [fourier_apply, Circle.norm_coe]

private def cartesianPlaneWave (L : SideLength) (k : Mode) :
    CartesianCutOrbital (cartesianTerminalCube L.val) :=
  (memLp_cartesianPlaneWave L k).toLp _

private theorem cartesianTorusSectorEquiv_tensorMode (L : SideLength) (n : ℕ)
    (k : ModeAssignment n) :
    cartesianTorusSectorEquiv L n (cartesianTensorPower (cartesianTerminalCube L.val)
      (fun i ↦ cartesianPlaneWave L (k i))) = configurationFourierBasis ⟨n, L⟩ k := by
  let Q := cartesianTerminalCube L.val
  let f (i : Fin n) := cartesianPlaneWave L (k i)
  let w := cartesianTensorPower Q f
  let h := measurePreserving_terminalConfigurationLift L n
  have hf : ∀ᵐ X ∂Measure.pi (fun _ : Fin n ↦ cartesianCutVolume Q), ∀ i,
      f i (X i) = planeWave L (k i) (localTorusPositionProject L (X i)) :=
    ae_all_iff.mpr fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ cartesianCutVolume Q) i).ae
        (memLp_cartesianPlaneWave L (k i)).coeFn_toLp
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving w h, h.quasiMeasurePreserving.ae (cartesianTensorPower_ae Q f),
    h.quasiMeasurePreserving.ae hf, configurationFourierBasis_ae_eq ⟨n, L⟩ k]
    with X hW hT hF hB
  change cartesianTorusSectorEquiv L n w X = _
  change cartesianTorusSectorEquiv L n w X = w (terminalConfigurationLift L n X) at hW
  change w (terminalConfigurationLift L n X) = _ at hT
  rw [hW, hT, hB, configurationWave_eq_prod_planeWave]
  apply Finset.prod_congr rfl
  intro i _
  rw [hF i]
  exact congrArg (planeWave L (k i)) (congrFun (terminalConfigurationProject_lift L n X) i)

/-- The exponential vectors span a dense subspace of the actual symmetric
Cartesian Fock space. Fourier product waves check totality sector by sector. -/
theorem cartesianFockExponential_dense (L : SideLength) :
    Dense (Submodule.span ℂ (range (cartesianFockExponential (cartesianTerminalCube L.val))) :
      Set (cartesianSymmetricFock (cartesianTerminalCube L.val))) := by
  let Q := cartesianTerminalCube L.val
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure]
  have hOrtho : (Submodule.span ℂ (range (cartesianFockExponential Q)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h (u : CartesianCutOrbital Q) : ⟪v, cartesianFockExponential Q u⟫_ℂ = 0 := by
      have hz := (Submodule.mem_orthogonal _ _).mp hv
        (cartesianFockExponential Q u) (Submodule.subset_span (mem_range_self u))
      exact (inner_conj_symm v (cartesianFockExponential Q u)).symm.trans (by rw [hz, map_zero])
    apply Subtype.ext
    apply lp.ext
    funext n
    change v.val n = 0
    let U := cartesianTorusSectorEquiv L n
    let B := configurationFourierBasis ⟨n, L⟩
    have hSector (u : Fin n → CartesianCutOrbital Q) : ⟪v.val n, cartesianTensorPower Q u⟫_ℂ = 0 :=
      inner_cartesianTensorPower_eq_zero_of_power_overlap Q (v.val n)
        ((mem_cartesianSymmetricFock_iff Q _).mp v.property n)
        (fun w ↦ inner_cartesianFockExponential_sector_eq_zero_of_total_overlap Q v h w n) u
    apply U.injective
    rw [map_zero]
    apply B.repr.injective
    apply lp.ext
    funext k
    have hU := hSector (fun i ↦ cartesianPlaneWave L (k i))
    rw [← U.inner_map_map, cartesianTorusSectorEquiv_tensorMode] at hU
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_zero_right,
      ← inner_conj_symm, hU, map_zero]
  change (Submodule.span ℂ (range (cartesianFockExponential Q)))ᗮᗮ = ⊤
  rw [hOrtho, Submodule.bot_orthogonal_eq_top]

theorem cartesianModalExponential_dense (L : SideLength) :
    Dense (Submodule.span ℂ (range (cartesianModalExponential L)) :
      Set (OccupationAmplitudes GrandOccupation)) := by
  let U := cartesianModalFockEquiv L
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure]
  have hOrtho : (Submodule.span ℂ (range (cartesianModalExponential L)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hEq : U.symm v = 0 := by
      apply eq_of_inner_weylExponential _ (cartesianFockExponential_dense L)
      intro u
      rw [inner_zero_right, ← U.inner_map_map, U.apply_symm_apply]
      exact (Submodule.mem_orthogonal _ _).mp hv (cartesianModalExponential L u)
        (Submodule.subset_span (mem_range_self u))
    exact U.symm.injective (by simpa only [map_zero] using hEq)
  rw [hOrtho, Submodule.bot_orthogonal_eq_top]

/-- The Weyl displacement on the actual grand occupation representation of
the terminal cube. -/
def cartesianModalWeyl (L : SideLength) (u : CartesianCutOrbital (cartesianTerminalCube L.val)) :
    OccupationAmplitudes GrandOccupation ≃ₗᵢ[ℂ] OccupationAmplitudes GrandOccupation :=
  weylDisplacement (cartesianModalExponential L) (inner_cartesianModalExponential L)
    (cartesianModalExponential_dense L) u

/-- Complete Weyl tests separate all normal states in the physical terminal
modal Fock space. -/
theorem cartesianModal_normalExpectation_ext_of_weyl (L : SideLength)
    (η ξ : LocalExpectation (OccupationAmplitudes GrandOccupation))
    (hη : η ∈ localTraceClassSubspace) (hξ : ξ ∈ localTraceClassSubspace)
    (hWeyl : ∀ u, η (cartesianModalWeyl L u).toLinearIsometry.toContinuousLinearMap =
      ξ (cartesianModalWeyl L u).toLinearIsometry.toContinuousLinearMap) :
    η = ξ :=
  localNormalExpectation_ext_of_weyl (cartesianModalExponential L) (inner_cartesianModalExponential L)
    (cartesianModalExponential_dense L) η ξ hη hξ hWeyl

end
end BoseEinstein
