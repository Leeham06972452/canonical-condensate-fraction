import BoseEinstein.ScatteringTrialDensityMatrixSpectrum
import BoseEinstein.TraceFromEigen

/-!
# Trace identities for the scattering trial

Two applications of Parseval compute the weighted squared norm of any
bounded form observable in the original and diagonalized ensembles.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace

noncomputable section

variable {ι C U H K : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem scatteringTrial_adjoint_trace {κ : Type*} (F : HilbertBasis ι ℂ C)
    (G : HilbertBasis κ ℂ K) (R : C →L[ℂ] K) :
    (∑' i, ENNReal.ofReal (‖R (F i)‖ ^ 2)) =
      ∑' k, ENNReal.ofReal (‖R.adjoint (G k)‖ ^ 2) := by
  simp_rw [← tsum_ofReal_norm_sq_inner_basis G (R _), ENNReal.tsum_comm (α := ι)]
  apply tsum_congr
  intro k
  have h (i : ι) : ‖⟪G k, R (F i)⟫_ℂ‖ = ‖⟪F i, R.adjoint (G k)⟫_ℂ‖ := by
    rw [norm_inner_symm (𝕜 := ℂ) (G k) _, R.adjoint_inner_right]
  simp_rw [h, tsum_ofReal_norm_sq_inner_basis F]

omit [CompleteSpace U] in
private theorem scatteringTrial_adjoint_mem_support (J : U →L[ℂ] H) (S : C →L[ℂ] U)
    (hJ : Function.Injective J) (T : U →L[ℂ] K) (y : K) :
    (T.comp S).adjoint y ∈ formWaveSpace (J.comp S).adjoint := by
  change (T.comp S).adjoint y ∈ (J.comp S).adjoint.toLinearMap.range.topologicalClosure
  rw [← (J.comp S).orthogonal_ker]
  refine (Submodule.mem_orthogonal _ _).2 (fun x hx ↦ ?_)
  have hs : S x = 0 := hJ (by simpa using hx)
  rw [(T.comp S).adjoint_inner_right, ContinuousLinearMap.comp_apply, hs, map_zero, inner_zero_left]

omit [CompleteSpace U] in
/-- Spectral transfer preserves the trace against the squared norm of any
bounded operator on the form domain. -/
theorem scatteringTrialEigenform_map_normSq_hasSum (J : U →L[ℂ] H) (S : C →L[ℂ] U)
    (hJ : Function.Injective J) (hA : IsCompactOperator (J.comp S))
    (F : HilbertBasis ι ℂ C) (T : U →L[ℂ] K)
    (hS : Summable fun i ↦ ‖T (S (F i))‖ ^ 2) :
    HasSum (fun i ↦ scatteringTrialEigenvalue i *
        ‖T (scatteringTrialEigenform (J.comp S) hA S i)‖ ^ 2)
      (∑' i, ‖T (S (F i))‖ ^ 2) := by
  let A := J.comp S
  let Q := formWaveSpace A.adjoint
  let B := scatteringTrialGramBasis A hA
  let R := T.comp S
  let RQ := R.comp Q.subtypeL
  obtain ⟨κ, G, _⟩ := exists_hilbertBasis ℂ K
  have hAdj (y : K) : RQ.adjoint y = (⟨R.adjoint y,
      scatteringTrial_adjoint_mem_support J S hJ T y⟩ : Q) := by
    apply ext_inner_left ℂ
    intro z
    rw [RQ.adjoint_inner_right]
    change ⟪R (z : C), y⟫_ℂ = ⟪(z : C), R.adjoint y⟫_ℂ
    exact (R.adjoint_inner_right z y).symm
  have hMass : (∑' i, ENNReal.ofReal (‖RQ (B i)‖ ^ 2)) =
      ENNReal.ofReal (∑' i, ‖T (S (F i))‖ ^ 2) := by
    rw [scatteringTrial_adjoint_trace B G RQ, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hS]
    simp_rw [hAdj]
    change (∑' k, ENNReal.ofReal (‖R.adjoint (G k)‖ ^ 2)) =
      ∑' i, ENNReal.ofReal (‖R (F i)‖ ^ 2)
    exact (scatteringTrial_adjoint_trace F G R).symm
  have hFin : (∑' i, ENNReal.ofReal (‖RQ (B i)‖ ^ 2)) ≠ ⊤ := by
    rw [hMass]
    exact ENNReal.ofReal_ne_top
  have hNorm := ENNReal.hasSum_toReal hFin
  rw [← ENNReal.tsum_toReal_eq (fun i ↦ ENNReal.ofReal_ne_top), hMass,
    ENNReal.toReal_ofReal (tsum_nonneg (fun i ↦ sq_nonneg _))] at hNorm
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hNorm
  refine hNorm.congr_fun (fun i ↦ ?_)
  have hEigen := scatteringTrialEigenvalue_pos A hA i
  change scatteringTrialEigenvalue i * ‖T (scatteringTrialEigenform A hA S i)‖ ^ 2 =
    ‖T (S (B i : C))‖ ^ 2
  rw [scatteringTrialEigenform, map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hEigen.le]
  field_simp [hEigen.ne']
  rfl

private def scatteringTrialCoordinateBasis : HilbertBasis ι ℂ (lp (fun _ : ι ↦ ℂ) 2) :=
  ⟨LinearIsometryEquiv.refl ℂ _⟩

@[simp] private theorem scatteringTrialCoordinateBasis_apply [DecidableEq ι] (i : ι) :
    scatteringTrialCoordinateBasis i = lp.single 2 i (1 : ℂ) :=
  (scatteringTrialCoordinateBasis (ι := ι)).repr_self i

/-- The density is also the norm-convergent sum on each wave of the
rank-one operators of the original weighted columns. -/
theorem scatteringTrialSynthesis_density_hasSum (J : U →L[ℂ] H)
    (u : ι → U) (hu : Summable fun i ↦ ‖u i‖ ^ 2) (x : H) :
    HasSum (fun i ↦ ⟪J (u i), x⟫_ℂ • J (u i))
      (scatteringTrialDensity (J.comp (scatteringTrialSynthesis u hu)) x) := by
  classical
  let A := J.comp (scatteringTrialSynthesis u hu)
  let F : HilbertBasis ι ℂ (lp (fun _ : ι ↦ ℂ) 2) := scatteringTrialCoordinateBasis
  have h := A.hasSum (F.hasSum_repr (A.adjoint x))
  refine h.congr_fun (fun i ↦ ?_)
  rw [map_smul]
  change _ = A.adjoint x i • A (scatteringTrialCoordinateBasis i)
  simp only [A, scatteringTrialSynthesis_comp_adjoint_apply, scatteringTrialCoordinateBasis_apply,
    ContinuousLinearMap.comp_apply, scatteringTrialSynthesis_single]

/-- The trace of any squared form observable is unchanged by spectral
transfer from weighted wave columns to orthonormal density eigenvectors. -/
theorem scatteringTrialSynthesis_map_normSq_hasSum (J : U →L[ℂ] H)
    (hJ : Function.Injective J) (hJc : IsCompactOperator J)
    (u : ι → U) (hu : Summable fun i ↦ ‖u i‖ ^ 2) (T : U →L[ℂ] K) :
    HasSum (fun i ↦ scatteringTrialEigenvalue i *
        ‖T (scatteringTrialEigenform (J.comp (scatteringTrialSynthesis u hu))
          (hJc.comp_clm _) (scatteringTrialSynthesis u hu) i)‖ ^ 2)
      (∑' i, ‖T (u i)‖ ^ 2) := by
  classical
  have h' : Summable (fun i : ι ↦ ‖T (scatteringTrialSynthesis u hu (scatteringTrialCoordinateBasis i))‖ ^ 2) := by
    simpa using scatteringTrial_summable_map_normSq u hu T
  simpa using scatteringTrialEigenform_map_normSq_hasSum J (scatteringTrialSynthesis u hu)
    hJ (hJc.comp_clm _) scatteringTrialCoordinateBasis T h'

end
end BoseEinstein
