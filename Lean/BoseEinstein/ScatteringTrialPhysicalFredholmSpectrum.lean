import BoseEinstein.ScatteringTrialFourierWeightComplement

/-!
# The weighted physical Fourier fugacity is a strict contraction
-/

namespace BoseEinstein

open MeasureTheory Matrix WithLp
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate ComplexOrder Matrix
open private realDiagonal_conjTranspose scatteringFugacityRoot_mul_self
  from BoseEinstein.ScatteringTrialFiniteFredholmNormalization
open private scatteringFiniteMassiveModeWeight_mem_Ioo from BoseEinstein.ScatteringTrialFiniteThermalPosition

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem eigenvalues_le_of_posSemidef_sub_scalar {S : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (c : ℝ) (h : ((c : ℂ) • (1 : Matrix ι ι ℂ) - S).PosSemidef) (i : ι) :
    hS.eigenvalues i ≤ c := by
  let v := hS.eigenvectorBasis i
  let x := ofLp v
  have hx : star x ⬝ᵥ x = 1 := by
    rw [dotProduct_comm]
    change ⟪v, v⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hS.eigenvectorBasis.orthonormal.norm_eq_one]
    norm_num
  have he : (star x ⬝ᵥ (S *ᵥ x)).re = hS.eigenvalues i := (hS.eigenvalues_eq i).symm
  have hpos := h.re_dotProduct_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    hx, smul_eq_mul, mul_one] at hpos
  change 0 ≤ ((c : ℂ) - star x ⬝ᵥ (S *ᵥ x)).re at hpos
  rw [Complex.sub_re, Complex.ofReal_re, he] at hpos
  exact sub_nonneg.mp hpos

theorem scatteringWeightedFugacity_eigenvalues_le {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    {K : Matrix ι ι ℂ} (hK : K.PosSemidef) (hH : (1 - K).PosSemidef)
    {c : ℝ} (hc : ∀ i, q i ≤ c) (i : ι) :
    (scatteringWeightedFugacity_posSemidef q hH).isHermitian.eigenvalues i ≤ c := by
  let R := scatteringFugacityRoot q
  let Q : Matrix ι ι ℂ := diagonal (fun i ↦ (q i : ℂ))
  let S := scatteringWeightedFugacity q K
  have hR : Rᴴ = R := realDiagonal_conjTranspose _
  have hQ : R * R = Q := scatteringFugacityRoot_mul_self hq
  have hD : ((c : ℂ) • (1 : Matrix ι ι ℂ) - Q).PosSemidef := by
    have he : (c : ℂ) • (1 : Matrix ι ι ℂ) = diagonal (fun _ ↦ (c : ℂ)) := by
      rw [← diagonal_one, ← diagonal_smul]
      congr 1
      funext i
      simp
    rw [he, show Q = diagonal (fun i ↦ (q i : ℂ)) from rfl, diagonal_sub]
    exact Matrix.posSemidef_diagonal_iff.mpr (fun i ↦ by
      rw [← Complex.ofReal_sub]
      exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hc i), rfl⟩)
  have hRK : (R * K * R).PosSemidef := by
    have h := hK.conjTranspose_mul_mul_same R
    rwa [hR] at h
  have he : (c : ℂ) • (1 : Matrix ι ι ℂ) - S =
      (c : ℂ) • (1 : Matrix ι ι ℂ) - Q + R * K * R := by
    rw [← hQ, show S = R * (1 - K) * R from rfl]
    noncomm_ring
  apply eigenvalues_le_of_posSemidef_sub_scalar
  change ((c : ℂ) • (1 : Matrix ι ι ℂ) - S).PosSemidef
  rw [he]
  exact hD.add hRK

/-- The loop trace expansion applies to the actual Fourier compression
at every finite collection of physical thermal modes. -/
theorem hasSum_scatteringFiniteThermal_loopTrace (L : SideLength) (A : Finset Mode)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) {g : Torus L → ℝ≥0∞}
    (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    let K := scatteringFourierWeight L A (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg)
      (fun _ ↦ tsub_le_self)
    let S := scatteringWeightedFugacity (fun k : A ↦ massiveIdealModeWeight L β m k.val) K
    HasSum (fun j : ℕ ↦ ((S ^ (j + 1)).trace).re / (j + 1))
      (-Real.log (1 - S).det.re) := by
  intro K S
  let q (k : A) := massiveIdealModeWeight L β m k.val
  let c := Real.exp (-(β * m))
  have hq (k : A) : 0 ≤ q k := (scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k.val).1.le
  have hc : c < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hm))
  have hqc (k : A) : q k ≤ c := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))) hβ.le)
  have hK : K.PosSemidef :=
    scatteringFourierWeight_posSemidef L A (measurable_const.sub hg) (fun _ ↦ tsub_le_self)
  have hH : (1 - K).PosSemidef := by
    have h := scatteringFourierWeight_complement L A hg hg₁
    change K + scatteringFourierWeight L A hg hg₁ = 1 at h
    rw [← h, add_sub_cancel_left]
    exact scatteringFourierWeight_posSemidef L A hg hg₁
  have hS : S.PosSemidef := scatteringWeightedFugacity_posSemidef q hH
  apply hasSum_scatteringHermitian_logDet hS.isHermitian
  intro i
  rw [abs_of_nonneg (hS.eigenvalues_nonneg i)]
  exact (scatteringWeightedFugacity_eigenvalues_le hq hK hH hqc i).trans_lt hc

end
end BoseEinstein

