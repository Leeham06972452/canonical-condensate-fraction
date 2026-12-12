import BoseEinstein.Measurement

/-!
# The canonical measurement from spectral data

Normalized Boltzmann weights and the Born distribution in the occupation
basis give the joint law. Eigenstates from a hard-core subspace can be
supplied as vectors in the full bosonic Hilbert space by zero extension.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {ι Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def boltzmannWeight (energy : ι → ℝ) (T : Temperature) (i : ι) : ℝ :=
  Real.exp (-energy i / T.val)

theorem boltzmannWeight_pos (energy : ι → ℝ) (T : Temperature) (i : ι) :
    0 < boltzmannWeight energy T i :=
  Real.exp_pos _

def partitionFunction (energy : ι → ℝ) (T : Temperature) : ℝ :=
  ∑' i, boltzmannWeight energy T i

theorem partitionFunction_pos [Nonempty ι] (energy : ι → ℝ) (T : Temperature)
    (h : Summable (boltzmannWeight energy T)) :
    0 < partitionFunction energy T :=
  h.tsum_pos (fun i ↦ (boltzmannWeight_pos energy T i).le)
    (Classical.choice ‹Nonempty ι›) (boltzmannWeight_pos energy T _)

private theorem tsum_boltzmannWeight (energy : ι → ℝ) (T : Temperature)
    (h : Summable (boltzmannWeight energy T)) :
    (∑' i, ENNReal.ofReal (boltzmannWeight energy T i)) =
      ENNReal.ofReal (partitionFunction energy T) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (boltzmannWeight_pos energy T i).le) h).symm

def boltzmannPMF [Nonempty ι] (energy : ι → ℝ) (T : Temperature)
    (h : Summable (boltzmannWeight energy T)) : PMF ι :=
  PMF.normalize (fun i ↦ ENNReal.ofReal (boltzmannWeight energy T i))
    (by rw [tsum_boltzmannWeight energy T h]
        exact (ENNReal.ofReal_pos.2 (partitionFunction_pos energy T h)).ne')
    (by rw [tsum_boltzmannWeight energy T h]
        exact ENNReal.ofReal_ne_top)

theorem boltzmannPMF_apply [Nonempty ι] (energy : ι → ℝ) (T : Temperature)
    (h : Summable (boltzmannWeight energy T)) (i : ι) :
    boltzmannPMF energy T h i = ENNReal.ofReal (boltzmannWeight energy T i) *
      (ENNReal.ofReal (partitionFunction energy T))⁻¹ := by
  rw [boltzmannPMF, PMF.normalize_apply, tsum_boltzmannWeight energy T h]

/-- The Born probabilities for a normalized vector measured in a complete
orthonormal basis. Parseval's identity supplies the normalization. -/
def bornPMF (basis : HilbertBasis Ω ℂ H) (ψ : H) (hψ : ‖ψ‖ = 1) : PMF Ω := by
  have hsum : HasSum (fun o ↦ ‖basis.repr ψ o‖ ^ 2) 1 := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (basis.repr ψ)
    simpa [Real.rpow_two, hψ] using h
  refine ⟨fun o ↦ ENNReal.ofReal (‖basis.repr ψ o‖ ^ 2), ENNReal.summable.hasSum_iff.2 ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun o ↦ sq_nonneg _) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

@[simp] theorem bornPMF_apply (basis : HilbertBasis Ω ℂ H) (ψ : H) (hψ : ‖ψ‖ = 1) (o : Ω) :
    bornPMF basis ψ hψ o = ENNReal.ofReal (‖basis.repr ψ o‖ ^ 2) :=
  rfl

/-- The normalized Gibbs mixture, measured in the occupation basis. -/
def spectralOccupationPMF [Nonempty ι] {N : ℕ} (basis : HilbertBasis (Occupation N) ℂ H)
    (energy : ι → ℝ) (eigenvector : ι → H) (hEigenvector : Orthonormal ℂ eigenvector)
    (T : Temperature) (h : Summable (boltzmannWeight energy T)) : PMF (Occupation N) :=
  (boltzmannPMF energy T h).bind
    (fun i ↦ bornPMF basis (eigenvector i) (hEigenvector.norm_eq_one i))

def spectralOccupationDistribution [Nonempty ι] {N : ℕ}
    (basis : HilbertBasis (Occupation N) ℂ H)
    (energy : ι → ℝ) (eigenvector : ι → H) (hEigenvector : Orthonormal ℂ eigenvector)
    (T : Temperature) (h : Summable (boltzmannWeight energy T)) :
    ProbabilityMeasure (Occupation N) :=
  (spectralOccupationPMF basis energy eigenvector hEigenvector T h).toMeasure.toProbabilityMeasure

/-- The spectral trace formula for a single joint occupation outcome. -/
theorem spectralOccupationDistribution_singleton [Nonempty ι] {N : ℕ}
    (basis : HilbertBasis (Occupation N) ℂ H)
    (energy : ι → ℝ) (eigenvector : ι → H) (hEigenvector : Orthonormal ℂ eigenvector)
    (T : Temperature) (h : Summable (boltzmannWeight energy T)) (o : Occupation N) :
    (spectralOccupationDistribution basis energy eigenvector hEigenvector T h :
      Measure (Occupation N)) {o} =
      ∑' i, ENNReal.ofReal (boltzmannWeight energy T i) *
        (ENNReal.ofReal (partitionFunction energy T))⁻¹ *
        ENNReal.ofReal (‖basis.repr (eigenvector i) o‖ ^ 2) := by
  change (spectralOccupationPMF basis energy eigenvector hEigenvector T h).toMeasure {o} = _
  rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  simp only [spectralOccupationPMF, PMF.bind_apply, boltzmannPMF_apply, bornPMF_apply]

end
end BoseEinstein
