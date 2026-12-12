import BoseEinstein.ScatteringTrialFiniteFredholmSeries

/-!
# Normalizing the finite determinant by its thermal fugacities
-/

namespace BoseEinstein

open Matrix
open scoped ComplexOrder Matrix BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The square root of the diagonal matrix of mode fugacities. -/
def scatteringFugacityRoot (q : ι → ℝ) : Matrix ι ι ℂ :=
  diagonal (fun i ↦ (Real.sqrt (q i) : ℂ))

private def scatteringVacuumRoot (q : ι → ℝ) : Matrix ι ι ℂ :=
  diagonal (fun i ↦ (Real.sqrt (1 - q i) : ℂ))

omit [Fintype ι] in
private theorem realDiagonal_conjTranspose (v : ι → ℝ) :
    (diagonal (fun i ↦ (v i : ℂ)))ᴴ = diagonal (fun i ↦ (v i : ℂ)) := by
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  exact Complex.conj_ofReal _

private theorem scatteringVacuumRoot_mul_noise {q : ι → ℝ} (hq : ∀ i, q i < 1) :
    scatteringVacuumRoot q * scatteringThermalNoiseMatrix q = scatteringFugacityRoot q := by
  rw [scatteringVacuumRoot, scatteringThermalNoiseMatrix, scatteringFugacityRoot, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (sub_nonneg.mpr (hq i).le)]
  congr 1
  field_simp [(sub_pos.mpr (hq i)).ne']

private theorem scatteringNoise_mul_vacuumRoot {q : ι → ℝ} (hq : ∀ i, q i < 1) :
    scatteringThermalNoiseMatrix q * scatteringVacuumRoot q = scatteringFugacityRoot q := by
  have h : scatteringThermalNoiseMatrix q * scatteringVacuumRoot q =
      scatteringVacuumRoot q * scatteringThermalNoiseMatrix q := by
    rw [scatteringThermalNoiseMatrix, scatteringVacuumRoot, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_comm]
  exact h.trans (scatteringVacuumRoot_mul_noise hq)

private theorem scatteringVacuumRoot_mul_self {q : ι → ℝ} (hq : ∀ i, q i < 1) :
    scatteringVacuumRoot q * scatteringVacuumRoot q = 1 - diagonal (fun i ↦ (q i : ℂ)) := by
  rw [scatteringVacuumRoot, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]
  congr 1
  funext i
  rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (hq i).le), Complex.ofReal_sub,
    Complex.ofReal_one]

private theorem scatteringFugacityRoot_mul_self {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    scatteringFugacityRoot q * scatteringFugacityRoot q = diagonal (fun i ↦ (q i : ℂ)) := by
  rw [scatteringFugacityRoot, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hq i)]

/-- The weighted fugacity operator in self-adjoint Fourier coordinates. -/
def scatteringWeightedFugacity (q : ι → ℝ) (K : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  scatteringFugacityRoot q * (1 - K) * scatteringFugacityRoot q

theorem scatteringWeightedFugacity_posSemidef (q : ι → ℝ) {K : Matrix ι ι ℂ}
    (hK : (1 - K).PosSemidef) : (scatteringWeightedFugacity q K).PosSemidef := by
  unfold scatteringWeightedFugacity
  have h := hK.conjTranspose_mul_mul_same (scatteringFugacityRoot q)
  rwa [show (scatteringFugacityRoot q)ᴴ = scatteringFugacityRoot q from realDiagonal_conjTranspose _] at h

private theorem scatteringGaussianPrecision_congruence {q : ι → ℝ} (hq₀ : ∀ i, 0 ≤ q i)
    (hq₁ : ∀ i, q i < 1) (K : Matrix ι ι ℂ) :
    scatteringVacuumRoot q * scatteringGaussianPrecision K (scatteringThermalNoiseMatrix q) *
        scatteringVacuumRoot q =
      1 - scatteringWeightedFugacity q K := by
  let V := scatteringVacuumRoot q
  let R := scatteringFugacityRoot q
  let T := scatteringThermalNoiseMatrix q
  have hT : Tᴴ = T := realDiagonal_conjTranspose _
  have h₁ : V * T = R := scatteringVacuumRoot_mul_noise hq₁
  have h₂ : T * V = R := scatteringNoise_mul_vacuumRoot hq₁
  have h₃ : V * V = 1 - R * R := by rw [scatteringVacuumRoot_mul_self hq₁, scatteringFugacityRoot_mul_self hq₀]
  change V * (1 + Tᴴ * K * T) * V = 1 - R * (1 - K) * R
  have hV : V * (T * K * T) * V = R * K * R := by
    calc
      _ = (V * T) * K * (T * V) := by noncomm_ring
      _ = _ := by rw [h₁, h₂]
  rw [hT, mul_add, add_mul, mul_one, h₃, hV]
  noncomm_ring

/-- Exact determinant normalization by the product of the vacuum
probabilities of the retained modes. -/
theorem scatteringGaussianPrecision_det_normalization {q : ι → ℝ}
    (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∀ i, q i < 1) (K : Matrix ι ι ℂ) :
    (1 - scatteringWeightedFugacity q K).det =
      (1 - diagonal (fun i ↦ (q i : ℂ))).det *
        (scatteringGaussianPrecision K (scatteringThermalNoiseMatrix q)).det := by
  rw [← scatteringGaussianPrecision_congruence hq₀ hq₁ K, ← scatteringVacuumRoot_mul_self hq₁,
    det_mul, det_mul, det_mul]
  ring

end
end BoseEinstein

