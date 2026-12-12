import BoseEinstein.HilbertDiagonal
import BoseEinstein.KineticDomain
import BoseEinstein.FreePathHeat

/-!
# Short-time derivative of free propagation

On the domain of the bosonic kinetic Hamiltonian, the difference
quotient for Brownian propagation converges to the negative Hamiltonian.
The bounded difference-quotient factors converge on the occupation basis.
-/

namespace BoseEinstein

open Filter Set
open OAI.HardSphere
open scoped ENNReal Topology

noncomputable section

private def freeHeatCoefficient (b : Box) (t : ℝ) (n : Occupation b.particles) : ℂ :=
  (Real.exp (-max 0 t * occupationKineticEnergy b.side n) : ℝ)

private theorem norm_freeHeatCoefficient_le (b : Box) (t : ℝ) (n : Occupation b.particles) :
    ‖freeHeatCoefficient b t n‖ ≤ 1 := by
  rw [freeHeatCoefficient, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_left _ _)) (occupationKineticEnergy_nonneg b.side n))

/-- Free propagation on the symmetric occupation basis. -/
def bosonicFreeHeat (b : Box) (t : ℝ) : BosonicL2 b →L[ℂ] BosonicL2 b :=
  diagonalInBasis (occupationBasis b) (freeHeatCoefficient b t) zero_le_one (norm_freeHeatCoefficient_le b t)

theorem freeTransition_subtypeL (b : Box) {t : ℝ} (ht : 0 ≤ t) :
    (freeTransition b.particles b.side t).comp (bosonicSubmodule b).subtypeL =
      (bosonicSubmodule b).subtypeL.comp (bosonicFreeHeat b t) := by
  have hd : Dense (Submodule.span ℂ (Set.range (occupationBasis b)) : Set (BosonicL2 b)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, (occupationBasis b).dense_span]
    rfl
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨n, rfl⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, bosonicFreeHeat, diagonalInBasis_apply_basis, occupationBasis_apply]
  change freeTransition b.particles b.side t (occupationWave b n) =
    freeHeatCoefficient b t n • occupationWave b n
  rw [freeTransition_occupationWave b t ht, freeHeatCoefficient, max_eq_right ht]

private def kineticQuotientFactor (x : ℝ) : ℝ :=
  if x = 0 then 1 else (1 - Real.exp (-x)) / x

private theorem kineticQuotientFactor_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ kineticQuotientFactor x := by
  by_cases hz : x = 0
  · simp [kineticQuotientFactor, hz]
  · rw [kineticQuotientFactor, ite_eq_right hz]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.2 (neg_nonpos.mpr hx))) hx

private theorem kineticQuotientFactor_le_one {x : ℝ} (hx : 0 ≤ x) :
    kineticQuotientFactor x ≤ 1 := by
  by_cases hz : x = 0
  · simp [kineticQuotientFactor, hz]
  · rw [kineticQuotientFactor, ite_eq_right hz, div_le_iff₀ (hx.lt_of_ne (Ne.symm hz)), one_mul]
    linarith [Real.add_one_le_exp (-x)]

private theorem tendsto_kineticQuotientFactor : Tendsto kineticQuotientFactor (𝓝[>] 0) (𝓝 1) := by
  have hder : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub (1 : ℝ)
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hder).2
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  refine h.congr' (hpos.mono (fun x hx ↦ ?_))
  rw [kineticQuotientFactor, ite_eq_right hx.ne', slope_def_field, sub_zero, neg_zero, Real.exp_zero,
    sub_self, sub_zero]

private def kineticHeatQuotientCoefficient (b : Box) (t : ℝ) (n : Occupation b.particles) : ℂ :=
  (kineticQuotientFactor (max 0 t * occupationKineticEnergy b.side n) : ℝ)

private theorem norm_kineticHeatQuotientCoefficient_le (b : Box) (t : ℝ) (n : Occupation b.particles) :
    ‖kineticHeatQuotientCoefficient b t n‖ ≤ 1 := by
  have h : 0 ≤ max 0 t * occupationKineticEnergy b.side n :=
    mul_nonneg (le_max_left _ _) (occupationKineticEnergy_nonneg _ _)
  rw [kineticHeatQuotientCoefficient, Complex.norm_real, Real.norm_of_nonneg (kineticQuotientFactor_nonneg h)]
  exact kineticQuotientFactor_le_one h

private theorem tendsto_kineticHeatQuotientCoefficient (b : Box) (n : Occupation b.particles) :
    Tendsto (fun t ↦ kineticHeatQuotientCoefficient b t n) (𝓝[>] 0) (𝓝 1) := by
  let E := occupationKineticEnergy b.side n
  rcases (occupationKineticEnergy_nonneg b.side n).eq_or_lt with hzero | hpos
  · simp [kineticHeatQuotientCoefficient, ← hzero, kineticQuotientFactor]
  have hpos' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hposE : 0 < E := hpos
  have ht : Tendsto (fun t : ℝ ↦ max 0 t * E) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    have hC : Continuous (fun t : ℝ ↦ max 0 t * E) := (continuous_const.max continuous_id).mul continuous_const
    constructor
    · have hm := hC.continuousAt (x := (0 : ℝ))
      exact (by simpa only [ContinuousAt, max_self, zero_mul] using hm :
        Tendsto (fun t : ℝ ↦ max 0 t * E) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    · exact hpos'.mono (fun t ht ↦ mul_pos (ht.trans_le (le_max_right _ _)) hposE)
  have h := Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))
  simpa only [ContinuousAt, Function.comp_def, Complex.ofReal_one, kineticHeatQuotientCoefficient, E] using
    h.tendsto.comp (tendsto_kineticQuotientFactor.comp ht)

private def kineticDifferenceFactor (b : Box) (t : ℝ) : BosonicL2 b →L[ℂ] BosonicL2 b :=
  diagonalInBasis (occupationBasis b) (kineticHeatQuotientCoefficient b t) zero_le_one (norm_kineticHeatQuotientCoefficient_le b t)

private theorem tendsto_kineticDifferenceFactor (b : Box) (ψ : BosonicL2 b) :
    Tendsto (fun t ↦ kineticDifferenceFactor b t ψ) (𝓝[>] 0) (𝓝 ψ) := by
  simpa only [kineticDifferenceFactor, diagonalInBasis_one, ContinuousLinearMap.id_apply] using
    tendsto_diagonalInBasis (occupationBasis b) (kineticHeatQuotientCoefficient b) (fun _ ↦ 1) zero_le_one
      (norm_kineticHeatQuotientCoefficient_le b) (fun _ ↦ norm_one.le) (tendsto_kineticHeatQuotientCoefficient b) ψ

private theorem kineticDifferenceFactor_eq (b : Box) {t : ℝ} (ht : 0 < t)
    (ψ : (freeHamiltonian b).domain) :
    (t : ℂ)⁻¹ • (bosonicFreeHeat b t ψ.val - ψ.val) =
      -kineticDifferenceFactor b t (freeHamiltonian b ψ) := by
  apply (occupationBasis b).repr.injective
  apply lp.ext
  funext n
  simp only [map_smul, map_sub, map_neg, lp.coeFn_smul, lp.coeFn_sub, lp.coeFn_neg,
    Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, bosonicFreeHeat, kineticDifferenceFactor,
    repr_diagonalInBasis_apply, repr_freeHamiltonian_apply]
  let E := occupationKineticEnergy b.side n
  have he : t⁻¹ * (Real.exp (-t * E) - 1) = -(kineticQuotientFactor (t * E) * E) := by
    by_cases hz : E = 0
    · simp [hz]
    · rw [kineticQuotientFactor, ite_eq_right (mul_ne_zero ht.ne' hz)]
      field_simp
      ring
  have heC := congrArg Complex.ofReal he
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg] at heC
  simp only [freeHeatCoefficient, kineticHeatQuotientCoefficient, max_eq_right ht.le]
  let z : ℂ := (occupationBasis b).repr ψ.val n
  change (t : ℂ)⁻¹ * ((Real.exp (-t * E) : ℂ) * z - z) =
    -((kineticQuotientFactor (t * E) : ℂ) * ((E : ℂ) * z))
  calc
    _ = ((t : ℂ)⁻¹ * ((Real.exp (-t * E) : ℂ) - 1)) * z := by ring
    _ = _ := by rw [heC]; ring

theorem tendsto_freeTransition_differenceQuotient (b : Box) (ψ : (freeHamiltonian b).domain) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • (freeTransition b.particles b.side (max 0 t) ψ.val.val - ψ.val.val))
      (𝓝[>] 0) (𝓝 (-(freeHamiltonian b ψ).val)) := by
  let J := (bosonicSubmodule b).subtypeL
  have h := J.continuous.continuousAt.tendsto.comp (tendsto_kineticDifferenceFactor b (freeHamiltonian b ψ)).neg
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact h.congr' (hpos.mono (fun t ht ↦ by
    have h := DFunLike.congr_fun (freeTransition_subtypeL b ht.le) ψ.val
    change freeTransition b.particles b.side t ψ.val.val = J (bosonicFreeHeat b t ψ.val) at h
    change J (-kineticDifferenceFactor b t (freeHamiltonian b ψ)) =
      (t : ℂ)⁻¹ • (freeTransition b.particles b.side (max 0 t) ψ.val.val - J ψ.val)
    rw [max_eq_right ht.le, h, ← map_sub, ← map_smul, kineticDifferenceFactor_eq b ht]))

end
end BoseEinstein
