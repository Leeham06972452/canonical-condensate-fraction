import BoseEinstein.CoherentPoissonPosition
import BoseEinstein.BosonicSpace
import BoseEinstein.IdealAnnulusPhysicalCellTrace
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The coherent vector in bosonic Fock space

The explicit sector amplitudes define elements of the fixed bosonic
subspaces on every torus. Their Hilbert sum is a unit vector, and its
position probabilities are the Poisson law of the amplitude's intensity.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem memLp_coherentSectorAmplitude (μ : Measure Ω) [SigmaFinite μ]
    {φ : Ω → ℂ} (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ) (n : ℕ) :
    MemLp (coherentSectorAmplitude μ φ n) 2 (Measure.pi (fun _ : Fin n ↦ μ)) := by
  let : IsFiniteMeasure (coherentIntensity μ φ) := isFiniteMeasure_coherentIntensity μ φ hφ₂
  have hAmp := measurable_coherentSectorAmplitude μ hφ n
  apply (memLp_two_iff_integrable_sq_norm hAmp.aestronglyMeasurable).mpr
  refine ⟨(hAmp.norm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ sq_nonneg ‖coherentSectorAmplitude μ φ n x‖)).mpr ?_⟩
  have hv : coherentSectorPosition μ φ n univ = ∫⁻ x : Fin n → Ω,
      ENNReal.ofReal (‖coherentSectorAmplitude μ φ n x‖ ^ 2) ∂Measure.pi (fun _ ↦ μ) := by
    rw [coherentSectorPosition, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← hv, coherentSectorPosition_eq μ hφ hφ₂, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem memLp_torusCoherentSector {L : SideLength} {φ : Torus L → ℂ}
    (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2)) (n : ℕ) :
    MemLp (coherentSectorAmplitude volume φ n) 2 (volume : Measure (Configuration ⟨n, L⟩)) := by
  rw [volume_pi]
  exact memLp_coherentSectorAmplitude volume hφ hφ₂ n

/-- The `n`-particle component as an element of the symmetric position Hilbert space. -/
def torusCoherentSector {L : SideLength} {φ : Torus L → ℂ}
    (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2)) (n : ℕ) : BosonicL2 ⟨n, L⟩ := by
  let w := coherentSectorAmplitude volume φ n
  let h := memLp_torusCoherentSector hφ hφ₂ n
  refine ⟨h.toLp w, (mem_bosonicSubmodule _ _).mpr fun σ ↦ ?_⟩
  have hp := measurePreserving_relabelConfiguration ⟨n, L⟩ σ
  filter_upwards [h.coeFn_toLp, hp.quasiMeasurePreserving.ae h.coeFn_toLp] with x hx hσ
  change (h.toLp w) (fun i ↦ x (σ i)) = (h.toLp w) x
  rw [show (fun i ↦ x (σ i)) = relabelConfiguration ⟨n, L⟩ σ x by
      funext i; exact (relabelConfiguration_apply _ _ _ _).symm, hx, hσ]
  rw [show relabelConfiguration ⟨n, L⟩ σ x = x ∘ σ by
    funext i; exact relabelConfiguration_apply _ _ _ _]
  exact coherentSectorAmplitude_relabel volume φ n σ x

theorem ofReal_norm_torusCoherentSector_sq {L : SideLength} {φ : Torus L → ℂ}
    (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2)) (n : ℕ) :
    ENNReal.ofReal (‖torusCoherentSector hφ hφ₂ n‖ ^ 2) =
      ∫⁻ x : Fin n → Torus L, ENNReal.ofReal (‖coherentSectorAmplitude volume φ n x‖ ^ 2)
        ∂Measure.pi (fun _ ↦ volume) := by
  let h := memLp_torusCoherentSector hφ hφ₂ n
  have hEq : (torusCoherentSector hφ hφ₂ n : ConfigurationL2 ⟨n, L⟩) =
      h.toLp (coherentSectorAmplitude volume φ n) := rfl
  rw [← Submodule.norm_coe, hEq, norm_toLp_complex_sq h, ofReal_integral_eq_lintegral_ofReal
    (h.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) (Eventually.of_forall fun x ↦ sq_nonneg _)]
  rw [volume_pi]

private theorem tsum_ofReal_norm_torusCoherentSector_sq {L : SideLength} {φ : Torus L → ℂ}
    (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2)) :
    (∑' n, ENNReal.ofReal (‖torusCoherentSector hφ hφ₂ n‖ ^ 2)) = 1 := by
  simp_rw [ofReal_norm_torusCoherentSector_sq]
  exact coherentSectorAmplitude_normalized volume hφ hφ₂

/-- The normalized coherent vector as a Hilbert sum of bosonic sectors. -/
def torusCoherentFockVector {L : SideLength} {φ : Torus L → ℂ}
    (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2)) :
    lp (fun n ↦ BosonicL2 ⟨n, L⟩) 2 := by
  refine ⟨torusCoherentSector hφ hφ₂, memℓp_gen ?_⟩
  have h := ENNReal.summable_toReal (f := fun n ↦ ENNReal.ofReal (‖torusCoherentSector hφ hφ₂ n‖ ^ 2))
    (by rw [tsum_ofReal_norm_torusCoherentSector_sq hφ hφ₂]; exact ENNReal.one_ne_top)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat, Real.rpow_two] using h

theorem norm_torusCoherentFockVector {L : SideLength} {φ : Torus L → ℂ}
    (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2)) :
    ‖torusCoherentFockVector hφ hφ₂‖ = 1 := by
  have hSq := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (torusCoherentFockVector hφ hφ₂)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hSq
  change ‖torusCoherentFockVector hφ hφ₂‖ ^ 2 = ∑' n, ‖torusCoherentSector hφ hφ₂ n‖ ^ 2 at hSq
  have hSum := congrArg ENNReal.toReal (tsum_ofReal_norm_torusCoherentSector_sq hφ hφ₂)
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)] at hSum
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_one] at hSum
  nlinarith [norm_nonneg (torusCoherentFockVector hφ hφ₂)]

end
end BoseEinstein
