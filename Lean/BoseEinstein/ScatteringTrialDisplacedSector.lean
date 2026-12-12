import BoseEinstein.ScatteringTrialPhysicalMultiplier
import BoseEinstein.ScatteringTrialDensityMatrixTrace
import BoseEinstein.DisplacedThermalTrialWeyl

/-!
# Physical particle-number blocks of the filtered Weyl state

The block is the compression of the displaced ideal density operator,
with the physical Jastrow multiplier on each side.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem occupationNormSq_hasSum {ι : Type*} (u : OccupationAmplitudes ι) :
    HasSum (fun i ↦ ‖u i‖ ^ 2) (‖u‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

private theorem sectorOccupation_injective (n : ℕ) :
    Function.Injective (fun k : Occupation n ↦ grandOccupationZeroModeEquiv ⟨n, k⟩) := by
  intro k j h
  have hh := grandOccupationZeroModeEquiv.injective h
  exact eq_of_heq (Sigma.mk.inj hh).2

private theorem sectorCoefficients_norm_le (u : OccupationAmplitudes (ℕ × ExcitedOccupation))
    (n : ℕ) : ‖displacedOccupationSectorCoefficients u n‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  let e (k : Occupation n) := grandOccupationZeroModeEquiv ⟨n, k⟩
  have hR := occupationNormSq_hasSum (displacedOccupationSectorCoefficients u n)
  have hU := occupationNormSq_hasSum u
  rw [← hR.tsum_eq, ← hU.tsum_eq]
  change (∑' k, ‖u (e k)‖ ^ 2) ≤ ∑' i, ‖u i‖ ^ 2
  exact Summable.tsum_le_tsum_of_inj e (sectorOccupation_injective n)
    (fun i _ ↦ sq_nonneg (‖u i‖)) (fun _ ↦ le_rfl) hR.summable hU.summable

/-- Extract and physically realize one particle-number component. -/
def displacedOccupationSectorProjection (L : SideLength) (n : ℕ) :
    OccupationAmplitudes (ℕ × ExcitedOccupation) →L[ℂ] BosonicL2 ⟨n, L⟩ := by
  let B := occupationBasis ⟨n, L⟩
  let R : OccupationAmplitudes (ℕ × ExcitedOccupation) →ₗ[ℂ] OccupationAmplitudes (Occupation n) :=
    { toFun := fun u ↦ displacedOccupationSectorCoefficients u n
      map_add' := fun u w ↦ lp.ext (funext fun k ↦ rfl)
      map_smul' := fun c u ↦ lp.ext (funext fun k ↦ rfl) }
  let P := R.mkContinuous 1 (fun u ↦ by rw [one_mul]; exact sectorCoefficients_norm_le u n)
  exact B.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp P

theorem displacedOccupationSectorProjection_apply (L : SideLength) (n : ℕ)
    (u : OccupationAmplitudes (ℕ × ExcitedOccupation)) :
    displacedOccupationSectorProjection L n u = displacedOccupationSectorWave L u n := rfl

/-- The sector projection has norm at most one. -/
theorem displacedOccupationSectorProjection_norm_le (L : SideLength) (n : ℕ) :
    ‖displacedOccupationSectorProjection L n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [displacedOccupationSectorProjection_apply, displacedOccupationSectorWave, one_mul,
    LinearIsometryEquiv.norm_map]
  exact sectorCoefficients_norm_le u n

local instance (L : SideLength) (n : ℕ) : CompleteSpace (BosonicL2 ⟨n, L⟩) :=
  (isClosed_bosonicSubmodule ⟨n, L⟩).isComplete.completeSpace_coe

variable (L : SideLength) (β m D : ℝ)

/-- The square-root Gibbs weight times the physical projection of the
corresponding Weyl-displaced eigenvector. -/
def weylScatteringReferenceColumn (n : ℕ) (i : ℕ × ExcitedOccupation) : BosonicL2 ⟨n, L⟩ :=
  (Real.sqrt (displacedThermalWeight L β m i) : ℂ) •
    displacedOccupationSectorProjection L n
      (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D)) i)

theorem weylScatteringReferenceColumn_summable (hβ : 0 < β) (hm : 0 < m) (n : ℕ) :
    Summable fun i ↦ ‖weylScatteringReferenceColumn L β m D n i‖ ^ 2 := by
  apply (displacedThermalWeight_hasSum L hβ hm).summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
  intro i
  let P := displacedOccupationSectorProjection L n
  let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
  have hP : ‖P (B i)‖ ≤ 1 := by
    apply (P.le_opNorm (B i)).trans
    rw [B.orthonormal.norm_eq_one, mul_one]
    exact displacedOccupationSectorProjection_norm_le L n
  change ‖(Real.sqrt (displacedThermalWeight L β m i) : ℂ) • P (B i)‖ ^ 2 ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (displacedThermalWeight_pos L β m i).le]
  exact mul_le_of_le_one_right (displacedThermalWeight_pos L β m i).le
    (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hP 2)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The density of the projected reference columns is exactly the
particle-number compression of the Weyl-displaced reference. -/
theorem weylScatteringReferenceColumn_density (hβ : 0 < β) (hm : 0 < m) (n : ℕ) :
    scatteringTrialDensity (scatteringTrialSynthesis (weylScatteringReferenceColumn L β m D n)
      (weylScatteringReferenceColumn_summable L β m D hβ hm n)) =
      (displacedOccupationSectorProjection L n).comp ((weylDisplacedThermalOperator L hβ hm D).comp
        (displacedOccupationSectorProjection L n).adjoint) := by
  let P := displacedOccupationSectorProjection L n
  let τ := weylDisplacedThermalOperator L hβ hm D
  let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
  let w := weylScatteringReferenceColumn L β m D n
  let hw := weylScatteringReferenceColumn_summable L β m D hβ hm n
  ext ψ : 1
  have h := (P.comp τ).hasSum (B.hasSum_repr (P.adjoint ψ))
  have h' := scatteringTrialSynthesis_density_hasSum (ContinuousLinearMap.id ℂ _) w hw ψ
  refine h'.unique ((h.congr_fun (fun i ↦ ?_)).congr_fun fun _ ↦ rfl)
  change ⟪w i, ψ⟫_ℂ • w i = P (τ (B.repr (P.adjoint ψ) i • B i))
  have hτ := weylDisplacedThermalOperator_spectrum L hβ hm D
  have hEigen : τ (B i) = (displacedThermalWeight L β m i : ℂ) • B i := (hτ.2 i).1
  simp only [map_smul, hEigen, HilbertBasis.repr_apply_apply, P.adjoint_inner_right]
  let v := P (B i)
  let q := displacedThermalWeight L β m i
  let r := Real.sqrt q
  change ⟪(r : ℂ) • v, ψ⟫_ℂ • ((r : ℂ) • v) = ⟪v, ψ⟫_ℂ • ((q : ℂ) • v)
  have hInner : ⟪(r : ℂ) • v, ψ⟫_ℂ = starRingEnd ℂ (r : ℂ) * ⟪v, ψ⟫_ℂ :=
    inner_smul_left v ψ (r : ℂ)
  rw [hInner, Complex.conj_ofReal]
  have hq : r * r = q := Real.mul_self_sqrt (displacedThermalWeight_pos L β m i).le
  simp only [smul_smul]
  rw [mul_right_comm _ ⟪P (B i), ψ⟫_ℂ, ← Complex.ofReal_mul, hq, mul_comm]

variable {L β m D}

/-- An actual particle-number block of the unnormalized filtered state. -/
def weylScatteringFilteredSector (f : ScatteringTrialProfile L) (hβ : 0 < β) (hm : 0 < m) (n : ℕ) :
    BosonicL2 ⟨n, L⟩ →L[ℂ] BosonicL2 ⟨n, L⟩ :=
  (f.multiplier n).comp ((displacedOccupationSectorProjection L n).comp
    ((weylDisplacedThermalOperator L hβ hm D).comp
      ((displacedOccupationSectorProjection L n).adjoint.comp (f.multiplier n))))

/-- The sum of the squared filtered column norms in one particle sector. -/
def weylScatteringSectorTrace (f : ScatteringTrialProfile L) (n : ℕ) : ℝ :=
  ∑' i, ‖f.multiplier n (weylScatteringReferenceColumn L β m D n i)‖ ^ 2

/-- The tilted sector trace is the expected squared Jastrow factor on the
configuration laws of the projected displaced eigenvectors. -/
theorem weylScatteringSectorTrace_eq_integral (f : ScatteringTrialProfile L) (n : ℕ) :
    weylScatteringSectorTrace (β := β) (m := m) (D := D) f n =
      ∑' i, displacedThermalWeight L β m i *
        ∫ X, f.factor n X ^ 2 * ‖(displacedOccupationSectorProjection L n
          (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D)) i)).val X‖ ^ 2 := by
  apply tsum_congr
  intro i
  rw [weylScatteringReferenceColumn, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (displacedThermalWeight_pos L β m i).le, f.multiplier_norm_sq]

local instance (n : ℕ) (v : Interaction) : CompleteSpace (hilbertFormDomain ⟨n, L⟩ v) :=
  (isClosed_hilbertFormDomain ⟨n, L⟩ v).isComplete.completeSpace_coe

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem weylScatteringFilteredSector_eq_density {v : Interaction}
    (f : ScatteringTrialProfile L) (hβ : 0 < β) (hm : 0 < m) (n : ℕ)
    (u : ℕ × ExcitedOccupation → hilbertFormDomain ⟨n, L⟩ v)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2)
    (hCol : ∀ i, formEmbedding ⟨n, L⟩ v (u i) =
      f.multiplier n (weylScatteringReferenceColumn L β m D n i)) :
    scatteringTrialDensity ((formEmbedding ⟨n, L⟩ v).comp (scatteringTrialSynthesis u hu)) =
      weylScatteringFilteredSector (D := D) f hβ hm n := by
  rw [scatteringTrialDensity_eq_filter _ _ _ _ hu
    (weylScatteringReferenceColumn_summable L β m D hβ hm n) hCol,
    weylScatteringReferenceColumn_density L β m D hβ hm n, f.multiplier_adjoint n]
  ext x : 1
  simp only [weylScatteringFilteredSector, ContinuousLinearMap.comp_apply]

end
end BoseEinstein
