import BoseEinstein.ScatteringTrialWeylSpectralUpper
import BoseEinstein.FockModeEntropy

/-!
# Entropy of the Jastrow-filtered upper trial

The Gram operator of each filtered sector is bounded by the Gibbs diagonal
before displacement. Finite reciprocal-weight tests give the logarithmic
comparison without requiring the unbounded inverse of that diagonal.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace

noncomputable section

open private scatteringTrialSectorSynthesis scatteringTrialSectorWaveSynthesis scatteringTrialSectorWaveSynthesis_compact
  from BoseEinstein.ScatteringTrialDensityMatrixSector
open private negMulLog_mul from BoseEinstein.FockNumberEntropy
open private weylScatteringFilteredForm_eq_zero_of_zero_trace from BoseEinstein.ScatteringTrialFockComparison
open private thermalOccupationAction thermalOccupationAction_kinetic_le displacedThermalWeight_eq_action
  from BoseEinstein.ScatteringTrialWeylMoments

private theorem trialUpper_hasSum_lp_normSq {I : Type*} (x : lp (fun _ : I ↦ ℂ) 2) :
    HasSum (fun i ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private theorem trialUpper_rankOne_log_le {I : Type*} {q : I → ℝ} (hq : ∀ i, 0 < q i)
    {r : ℝ} (hr : 0 < r) (v : lp (fun _ : I ↦ ℂ) 2) (hv : ‖v‖ = 1)
    (hOrder : ∀ x : lp (fun _ : I ↦ ℂ) 2,
      r * ‖⟪v, x⟫_ℂ‖ ^ 2 ≤ ∑' i, q i * ‖x i‖ ^ 2)
    (hLog : Summable (fun i ↦ ‖v i‖ ^ 2 * Real.log (q i))) :
    Real.log r ≤ ∑' i, ‖v i‖ ^ 2 * Real.log (q i) := by
  classical
  let w (i : I) := ‖v i‖ ^ 2
  let a (i : I) := w i / q i
  have ha (i : I) : 0 ≤ a i := div_nonneg (sq_nonneg _) (hq i).le
  have hFin (s : Finset I) : ∑ i ∈ s, a i ≤ 1 / r := by
    let t (i : I) : ℂ := (q i : ℂ)⁻¹ • v i
    let x : lp (fun _ : I ↦ ℂ) 2 := ∑ i ∈ s, lp.single 2 i (t i)
    have hInner : ⟪v, x⟫_ℂ = ((∑ i ∈ s, a i : ℝ) : ℂ) := by
      simp only [x, inner_sum, lp.inner_single_right, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [t, a, w, inner_smul_right, inner_self_eq_norm_sq_to_K, div_eq_mul_inv,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
      ring
    have hCoord (i : I) : x i = if i ∈ s then t i else 0 := by
      simp only [x, lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply]
      exact Finset.sum_ite_eq _ _ _
    have hQuad : (∑' i, q i * ‖x i‖ ^ 2) = ∑ i ∈ s, a i := by
      rw [tsum_eq_sum (s := s)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [hCoord, ite_eq_left hi]
        dsimp only [t, a, w]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hq i)]
        field_simp [(hq i).ne']
      · intro i hi
        simp [hCoord, hi]
    have h := hOrder x
    rw [hInner, hQuad, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    apply (le_div_iff₀ hr).2
    by_cases hpos : 0 < ∑ i ∈ s, a i
    · apply (mul_le_mul_iff_right₀ hpos).1
      nlinarith only [h]
    · have hz := le_antisymm (le_of_not_gt hpos) (Finset.sum_nonneg (fun i _ ↦ ha i))
      simp [hz]
  have hA := summable_of_sum_le ha hFin
  have hRec := hA.tsum_le_of_sum_le hFin
  have hW : HasSum w 1 := by simpa only [hv, one_pow] using trialUpper_hasSum_lp_normSq v
  have h := (hW.summable.mul_right (Real.log r) |>.sub hLog).tsum_le_tsum
    (g := fun i ↦ r * a i - w i) (fun i ↦ ?_) ((hA.mul_left r).sub hW.summable)
  · rw [Summable.tsum_sub (hW.summable.mul_right _) hLog,
      Summable.tsum_sub (hA.mul_left _) hW.summable, tsum_mul_right, tsum_mul_left, hW.tsum_eq,
      one_mul] at h
    have hR := (le_div_iff₀ hr).1 hRec
    linarith
  · rw [← mul_sub, ← Real.log_div hr.ne' (hq i).ne']
    calc
      _ ≤ w i * (r / q i - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr (hq i))) (sq_nonneg _)
      _ = _ := by dsimp only [a]; ring

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem trialUpper_gram_overlap_hasSum
    (A : lp (fun _ : I ↦ ℂ) 2 →L[ℂ] H) (hA : IsCompactOperator A)
    (x : lp (fun _ : I ↦ ℂ) 2) :
    HasSum (fun j : ScatteringTrialEigenIndex A ↦ scatteringTrialEigenvalue j *
      ‖⟪(scatteringTrialGramBasis A hA j : lp (fun _ : I ↦ ℂ) 2), x⟫_ℂ‖ ^ 2) (‖A x‖ ^ 2) := by
  let Q := formWaveSpace A.adjoint
  let B := scatteringTrialGramBasis A hA
  let z := formWaveEmbedding A.adjoint (A x)
  have h := ((innerSL ℂ x).comp Q.subtypeL).hasSum (B.hasSum_repr z)
  have h' := h.map Complex.reCLM Complex.reCLM.continuous
  change HasSum (fun j ↦ (⟪x, (B.repr z j • B j : Q)⟫_ℂ).re)
    (⟪x, A.adjoint (A x)⟫_ℂ).re at h'
  rw [A.adjoint_inner_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h'
  refine h'.congr_fun (fun j ↦ ?_)
  let v : lp (fun _ : I ↦ ℂ) 2 := B j
  let r : ℝ := scatteringTrialEigenvalue j
  have hEig : A.adjoint (A v) = (r : ℂ) • v := scatteringTrialGram_eigen A hA j
  have hRepr : B.repr z j = (r : ℂ) * ⟪v, x⟫_ℂ := by
    rw [B.repr_apply_apply]
    change ⟪v, A.adjoint (A x)⟫_ℂ = _
    rw [A.adjoint_inner_right, ← A.adjoint_inner_left, hEig, inner_smul_left, Complex.conj_ofReal]
  change r * ‖⟪v, x⟫_ℂ‖ ^ 2 = (⟪x, B.repr z j • v⟫_ℂ).re
  rw [inner_smul_right, hRepr, mul_assoc, ← inner_conj_symm (𝕜 := ℂ) x v]
  change r * ‖⟪v, x⟫_ℂ‖ ^ 2 = ((r : ℂ) * (⟪v, x⟫_ℂ * starRingEnd ℂ ⟪v, x⟫_ℂ)).re
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem trialUpper_gram_diagonal_hasSum
    (A : lp (fun _ : I ↦ ℂ) 2 →L[ℂ] H) (hA : IsCompactOperator A) [DecidableEq I] (i : I) :
    HasSum (fun j : ScatteringTrialEigenIndex A ↦ scatteringTrialEigenvalue j *
      ‖(scatteringTrialGramBasis A hA j : lp (fun _ : I ↦ ℂ) 2) i‖ ^ 2)
      (‖A (lp.single 2 i 1)‖ ^ 2) := by
  refine (trialUpper_gram_overlap_hasSum A hA (lp.single 2 i 1)).congr_fun (fun j ↦ ?_)
  rw [lp.inner_single_right]
  simp [RCLike.inner_apply]

private theorem trialUpper_gram_entropy_trace_le
    (A : lp (fun _ : I ↦ ℂ) 2 →L[ℂ] H) (hA : IsCompactOperator A) [DecidableEq I]
    (q : I → ℝ) (hq : ∀ i, 0 < q i) (hq₁ : ∀ i, q i ≤ 1)
    (hOrder : ∀ x : lp (fun _ : I ↦ ℂ) 2, ‖A x‖ ^ 2 ≤ ∑' i, q i * ‖x i‖ ^ 2)
    (hLog : Summable (fun i ↦ ‖A (lp.single 2 i 1)‖ ^ 2 * -Real.log (q i)))
    {Z M : ℝ} (hZ : 0 < Z)
    (hMass : HasSum (fun j : ScatteringTrialEigenIndex A ↦ scatteringTrialEigenvalue j) M)
    (hS : Summable fun j : ScatteringTrialEigenIndex A ↦ Real.negMulLog (scatteringTrialEigenvalue j / Z)) :
    (∑' i, ‖A (lp.single 2 i 1)‖ ^ 2 * -Real.log (q i)) / Z + M / Z * Real.log Z ≤
      ∑' j : ScatteringTrialEigenIndex A, Real.negMulLog (scatteringTrialEigenvalue j / Z) := by
  let r (j : ScatteringTrialEigenIndex A) := scatteringTrialEigenvalue j
  let v (j : ScatteringTrialEigenIndex A) := (scatteringTrialGramBasis A hA j : lp (fun _ : I ↦ ℂ) 2)
  let c (i : I) := -Real.log (q i)
  have hc (i : I) : 0 ≤ c i := neg_nonneg.mpr (Real.log_nonpos (hq i).le (hq₁ i))
  let D (p : I × ScatteringTrialEigenIndex A) := r p.2 * ‖v p.2 p.1‖ ^ 2 * c p.1
  have hRow (i : I) : HasSum (fun j ↦ D (i, j)) (‖A (lp.single 2 i 1)‖ ^ 2 * c i) :=
    (trialUpper_gram_diagonal_hasSum A hA i).mul_right (c i)
  have hD : Summable D := (summable_prod_of_nonneg
      (fun p ↦ mul_nonneg (mul_nonneg (scatteringTrialEigenvalue_pos A hA p.2).le (sq_nonneg _)) (hc p.1))).2
    ⟨fun i ↦ (hRow i).summable, hLog.congr (fun i ↦ (hRow i).tsum_eq.symm)⟩
  have hD' : Summable (fun p : ScatteringTrialEigenIndex A × I ↦ D (p.2, p.1)) :=
    (Equiv.prodComm _ _).summable_iff.2 hD
  let F (j : ScatteringTrialEigenIndex A) := ∑' i, D (i, j)
  have hF : HasSum F (∑' i, ‖A (lp.single 2 i 1)‖ ^ 2 * c i) := by
    have h := (Equiv.prodComm (ScatteringTrialEigenIndex A) I).hasSum_iff.2
      (HasSum.prod_fiberwise hD.hasSum hRow |>.unique hLog.hasSum ▸ hD.hasSum)
    exact h.prod_fiberwise (fun j ↦ (hD'.prod_factor j).hasSum)
  have hLocal (j : ScatteringTrialEigenIndex A) :
      F j / Z + r j / Z * Real.log Z ≤ Real.negMulLog (r j / Z) := by
    have hr := scatteringTrialEigenvalue_pos A hA j
    have hW : Summable (fun i ↦ ‖v j i‖ ^ 2 * c i) := by
      have h := (hD'.prod_factor j).div_const (r j)
      refine h.congr (fun i ↦ ?_)
      dsimp only [D]
      rw [mul_assoc, mul_div_cancel_left₀ _ (show r j ≠ 0 from hr.ne')]
    have hLog' : Summable (fun i ↦ ‖v j i‖ ^ 2 * Real.log (q i)) := by
      simpa only [c, ← mul_neg, neg_neg] using hW.neg
    have hComp := trialUpper_rankOne_log_le hq hr (v j)
      ((scatteringTrialGramBasis A hA).orthonormal.norm_eq_one j)
      (fun x ↦ (le_hasSum (trialUpper_gram_overlap_hasSum A hA x) j (fun k _ ↦
        mul_nonneg (scatteringTrialEigenvalue_pos A hA k).le (sq_nonneg _))).trans (hOrder x)) hLog'
    have hEq : F j = r j * ∑' i, ‖v j i‖ ^ 2 * c i := by
      dsimp only [F]
      rw [← tsum_mul_left]
      exact tsum_congr (fun _ ↦ mul_assoc _ _ _)
    rw [Real.negMulLog, Real.log_div hr.ne' hZ.ne', hEq]
    have hNeg : (∑' i, ‖v j i‖ ^ 2 * c i) = -(∑' i, ‖v j i‖ ^ 2 * Real.log (q i)) := by
      simp only [c, mul_neg, tsum_neg]
    rw [hNeg]
    have h := mul_le_mul_of_nonneg_left hComp (div_nonneg hr.le hZ.le)
    change (r j * -(∑' i, ‖v j i‖ ^ 2 * Real.log (q i))) / Z + r j / Z * Real.log Z ≤
      -(r j / Z) * (Real.log (r j) - Real.log Z)
    convert add_le_add_right (neg_le_neg h) (r j / Z * Real.log Z) using 1 <;> ring
  exact ((hF.div_const Z).add ((hMass.div_const Z).mul_right (Real.log Z))).tsum_eq ▸
    ((hF.summable.div_const Z).add ((hMass.summable.div_const Z).mul_right (Real.log Z))).tsum_le_tsum hLocal hS

private abbrev UpperOccupation := ℕ × ExcitedOccupation

local instance (b : Box) : CompleteSpace (BosonicL2 b) :=
  (isClosed_bosonicSubmodule b).isComplete.completeSpace_coe

local instance (b : Box) (v : Interaction) : CompleteSpace (hilbertFormDomain b v) :=
  (isClosed_hilbertFormDomain b v).isComplete.completeSpace_coe

private theorem trialUpper_gram_norm_le {L : SideLength} {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (f : ScatteringTrialProfile L) (v : Interaction) (hf : f.admissible v) (n : ℕ)
    (hu : Summable fun i ↦ ‖weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i‖ ^ 2)
    (x : OccupationAmplitudes UpperOccupation) :
    ‖scatteringTrialSectorWaveSynthesis (weylScatteringFilteredForm f v hf n) hu x‖ ^ 2 ≤
      ∑' i, displacedThermalWeight L β m i * ‖x i‖ ^ 2 := by
  classical
  let q := displacedThermalWeight L β m
  let u := weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n
  let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
  let P := displacedOccupationSectorProjection L n
  let a (i : UpperOccupation) : ℂ := Real.sqrt (q i)
  have ha (i : UpperOccupation) : ‖a i‖ ≤ 1 := by
    dsimp only [a]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (displacedThermalWeight_le_one L hβ hm i)
  let R := diagonalLp a zero_le_one ha
  let A := scatteringTrialSectorWaveSynthesis u hu
  have hEq (y : OccupationAmplitudes UpperOccupation) : A y = f.multiplier n (P (B.repr.symm (R y))) := by
    let M := (f.multiplier n).comp (P.comp (B.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp R))
    have hY := lp.hasSum_single (p := 2) (by norm_num) y
    apply (A.hasSum hY).unique
    refine (M.hasSum hY).congr_fun (fun i ↦ ?_)
    have hR (z : ℂ) : R (lp.single 2 i z) = lp.single 2 i (a i * z) := by
      apply lp.ext
      funext j
      rw [diagonalLp_apply_apply]
      by_cases hij : i = j
      · subst j
        simp
      · simp [Pi.single_eq_of_ne (Ne.symm hij)]
    have hA : A (lp.single 2 i 1) = f.multiplier n
        (weylScatteringReferenceColumn L β m D n i) := by
      simp only [A, scatteringTrialSectorWaveSynthesis, scatteringTrialSectorSynthesis, ContinuousLinearMap.comp_apply,
        scatteringTrialSynthesis_single, weylScatteringFilteredForm_embedding, u]
    have hSingle (z : ℂ) : lp.single (E := fun _ : UpperOccupation ↦ ℂ) 2 i z =
        z • lp.single 2 i (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    have hBasis : B.repr.symm (lp.single 2 i (a i * y i)) = (a i * y i) • B i := by
      rw [hSingle, map_smul, B.repr_symm_single]
    change A (lp.single 2 i (y i)) = M (lp.single 2 i (y i))
    rw [show M (lp.single 2 i (y i)) = f.multiplier n (P (B.repr.symm (R (lp.single 2 i (y i))))) from rfl,
      hR, hBasis, hSingle (y i), map_smul, hA]
    simp only [weylScatteringReferenceColumn, map_smul, smul_smul]
    rw [mul_comm (a i)]
  rw [hEq]
  have hP : ‖P (B.repr.symm (R x))‖ ≤ ‖R x‖ := by
    apply (P.le_opNorm _).trans
    rw [B.repr.symm.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (displacedOccupationSectorProjection_norm_le L n)
  have hG : ‖f.multiplier n (P (B.repr.symm (R x)))‖ ≤ ‖P (B.repr.symm (R x))‖ :=
    ((f.multiplier n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (f.multiplier_norm_le n))
  refine (pow_le_pow_left₀ (norm_nonneg _) (hG.trans hP) 2).trans_eq ?_
  rw [← (trialUpper_hasSum_lp_normSq (R x)).tsum_eq]
  apply tsum_congr
  intro i
  rw [diagonalLp_apply_apply, norm_mul, mul_pow]
  dsimp only [a]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (displacedThermalWeight_pos L β m i).le]

private theorem trialUpper_massiveLogPartition_nonneg (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) : 0 ≤ massiveIdealLogPartition L β m := by
  rw [massiveIdealLogPartition, ← tsum_neg]
  refine tsum_nonneg (fun k ↦ neg_nonneg.mpr (Real.log_nonpos ?_ (sub_le_self _ (Real.exp_nonneg _))))
  apply sub_nonneg.mpr
  rw [massiveIdealModeWeight, Real.exp_le_one_iff, neg_nonpos]
  exact idealModeGap_nonneg L hβ.le hm.le k

private theorem trialUpper_weight_le_kinetic (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (i : UpperOccupation) :
    displacedThermalWeight L β m i ≤
      Real.exp (-massiveIdealLogPartition L β m -
        (β * rescaledKineticCoefficient) * excitedOccupationKineticEnergy L i.2) := by
  rw [displacedThermalWeight_eq_action, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (thermalOccupationAction_kinetic_le L hm.le i) hβ.le
  linarith only [h]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The dephased Jastrow trial retains the entropy needed to cancel
the filtered reference kinetic energy. The reference mass gap only
improves the Gram comparison. -/
theorem weylScatteringFockSpectralTrial_entropy_lower
    {L : SideLength} {β m D Z : ℝ} (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (hβ : 0 < β) (hm : 0 < m) (hZ : 0 < Z)
    (hTrace : HasSum (weylScatteringSectorTrace (β := β) (m := m) (D := D) f) Z)
    (hNumber : Summable fun n ↦ weylScatteringSectorTrace (β := β) (m := m) (D := D) f n * (n : ℝ))
    (hEnergy : ∀ n, Summable fun i ↦ quadraticEnergy ⟨n, L⟩ v (hilbertJetEquiv ⟨n, L⟩
      (weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n i).val)) :
    let s := weylScatteringFockSpectralTrial f v hf hβ hm hZ hTrace hNumber hEnergy
    Summable s.weightedSectorEnergy →
      massiveIdealLogPartition L β m + Real.log Z + (β * rescaledKineticCoefficient) *
        (∑' p, weylScatteringFilteredColumnBaseline f β m D p) / Z ≤ s.entropy := by
  classical
  intro s hSE
  let T : Temperature := ⟨1, zero_lt_one⟩
  let P := massiveIdealLogPartition L β m
  let c := β * rescaledKineticCoefficient
  let b (n : ℕ) := weylScatteringSectorTrace (β := β) (m := m) (D := D) f n
  let K := weylScatteringFilteredColumnBaseline f β m D
  let Y (n : ℕ) := Real.negMulLog (s.numberWeight n) + s.weightedSectorEntropy n
  have hP : 0 ≤ P := trialUpper_massiveLogPartition_nonneg L hβ hm
  have hc : 0 ≤ c := mul_nonneg hβ.le rescaledKineticCoefficient_pos.le
  have hK : Summable K := summable_weylScatteringFilteredColumnBaseline hβ hm f
  have hY : HasSum Y s.entropy :=
    (particleNumber_entropy_le_log_mean s.numberWeight_nonneg s.numberWeight_sum
      s.number_summable.hasSum).1.hasSum.add (s.canonicalMixture_freeEnergy_le T hSE).2.1.hasSum
  have hCol (n : ℕ) : (∑' i, K (n, i)) * c / Z + b n / Z * (P + Real.log Z) ≤ Y n := by
    by_cases hbn : 0 < b n
    · let _ : CompleteSpace ↥(BosonicL2 ⟨n, L⟩) :=
        (isClosed_bosonicSubmodule ⟨n, L⟩).isComplete.completeSpace_coe
      let u := weylScatteringFilteredForm (β := β) (m := m) (D := D) f v hf n
      let hu := weylScatteringFilteredForm_summable f v hf hβ hm n (hEnergy n)
      let A := scatteringTrialSectorWaveSynthesis u hu
      let hA := scatteringTrialSectorWaveSynthesis_compact u hu
      let q (i : UpperOccupation) := Real.exp (-P - c * excitedOccupationKineticEnergy L i.2)
      have hq (i : UpperOccupation) : 0 < q i := Real.exp_pos _
      have hq₁ (i : UpperOccupation) : q i ≤ 1 := Real.exp_le_one_iff.mpr (by
        have h := mul_nonneg hc (excitedOccupationKineticEnergy_nonneg L i.2)
        linarith only [h, hP])
      have hOrder (x : OccupationAmplitudes UpperOccupation) : ‖A x‖ ^ 2 ≤
          ∑' i, q i * ‖x i‖ ^ 2 := by
        refine (trialUpper_gram_norm_le hβ hm f v hf n hu x).trans ?_
        have hS (p : UpperOccupation → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) :
            Summable (fun i ↦ p i * ‖x i‖ ^ 2) :=
          (trialUpper_hasSum_lp_normSq x).summable.of_nonneg_of_le
            (fun i ↦ mul_nonneg (hp i) (sq_nonneg _))
            (fun i ↦ mul_le_of_le_one_left (sq_nonneg _) (hp₁ i))
        exact (hS _ (fun i ↦ (displacedThermalWeight_pos L β m i).le)
          (displacedThermalWeight_le_one L hβ hm)).tsum_le_tsum
            (fun i ↦ mul_le_mul_of_nonneg_right (trialUpper_weight_le_kinetic L hβ hm i) (sq_nonneg _))
            (hS q (fun i ↦ (hq i).le) hq₁)
      let a (i : UpperOccupation) := ‖f.multiplier n (weylScatteringReferenceColumn L β m D n i)‖ ^ 2
      have hCoord (i : UpperOccupation) : ‖A (lp.single 2 i 1)‖ ^ 2 = a i := by
        simp only [A, scatteringTrialSectorWaveSynthesis, scatteringTrialSectorSynthesis, ContinuousLinearMap.comp_apply,
          scatteringTrialSynthesis_single, weylScatteringFilteredForm_embedding, u, a]
      have hAS : HasSum a (b n) :=
        (scatteringTrial_summable_map_normSq _ (weylScatteringReferenceColumn_summable L β m D hβ hm n)
          (f.multiplier n)).hasSum
      have hLogEq (i : UpperOccupation) :
          ‖A (lp.single 2 i 1)‖ ^ 2 * -Real.log (q i) = a i * P + K (n, i) * c := by
        rw [hCoord, show Real.log (q i) = -P - c * excitedOccupationKineticEnergy L i.2 from Real.log_exp _]
        unfold K weylScatteringFilteredColumnBaseline a
        ring
      have hLog := ((hAS.mul_right P).add ((hK.prod_factor n).hasSum.mul_right c)).congr_fun
        hLogEq
      have hMass := scatteringTrialSectorEigenvalue_hasSum u hu
      rw [show scatteringTrialSectorMass u = b n from weylScatteringFilteredForm_mass f v hf n] at hMass
      have hn : 0 < s.numberWeight n := div_pos hbn hZ
      let t := s.sector n hn
      have hWt (i : ScatteringTrialSectorEigenIndex u hu) :
          scatteringTrialEigenvalue i / Z = s.numberWeight n * t.weight i := by
        change scatteringTrialEigenvalue i / Z = (b n / Z) *
          (scatteringTrialEigenvalue i / scatteringTrialSectorMass u)
        rw [show scatteringTrialSectorMass u = b n from weylScatteringFilteredForm_mass f v hf n]
        field_simp [hbn.ne', hZ.ne']
      have hTS : Summable (fun i ↦ Real.negMulLog (t.weight i)) := (t.canonicalFreeEnergy_le T).2.1
      have hYS : HasSum (fun i : ScatteringTrialSectorEigenIndex u hu ↦ Real.negMulLog (scatteringTrialEigenvalue i / Z))
          (Y n) := by
        have H := (t.weight_sum.mul_right (Real.negMulLog (s.numberWeight n))).add
          (hTS.hasSum.mul_left (s.numberWeight n))
        simp only [one_mul, ← negMulLog_mul] at H
        dsimp only [Y]
        rw [FockSpectralTrial.weightedSectorEntropy, dite_eq_left hn]
        exact H.congr_fun (fun i ↦ congrArg Real.negMulLog (hWt i))
      have hEnt := trialUpper_gram_entropy_trace_le A hA q hq hq₁ hOrder hLog.summable hZ hMass hYS.summable
      rw [hYS.tsum_eq, hLog.tsum_eq] at hEnt
      convert hEnt using 1
      ring
    · have hb : b n = 0 := le_antisymm (not_lt.mp hbn) (tsum_nonneg (fun _ ↦ sq_nonneg _))
      have hn : s.numberWeight n = 0 := by change b n / Z = 0; rw [hb, zero_div]
      have hk (i : UpperOccupation) : K (n, i) = 0 := by
        have he := congrArg (formEmbedding ⟨n, L⟩ v)
          (weylScatteringFilteredForm_eq_zero_of_zero_trace f v hf hβ hm n i hb)
        rw [weylScatteringFilteredForm_embedding, map_zero] at he
        simp [K, weylScatteringFilteredColumnBaseline, he]
      simp [Y, hn, FockSpectralTrial.weightedSectorEntropy, hb, hk]
  have hRows := (hK.hasSum.prod_fiberwise (fun n ↦ (hK.prod_factor n).hasSum)).mul_right c
  have hSum := (hRows.div_const Z).add ((hTrace.div_const Z).mul_right (P + Real.log Z))
  have h := hSum.summable.tsum_le_tsum hCol hY.summable
  rw [hSum.tsum_eq, hY.tsum_eq, div_self hZ.ne', one_mul] at h
  convert h using 1
  ring

/-- The Poisson cutoff normalization contributes at most a cubic specific
free-energy cost when the cutoff radius is `D₁ * u`. -/
theorem trialUpper_logCutoffCost_div_volume_le {β β₀ V Z C D₁ u : ℝ}
    (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β) (hV : 0 < V) (hZ : 0 < Z) (hZ₁ : Z ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D₁) (hu : 0 ≤ u)
    (hCutoff : -Real.log Z ≤ 2 * Real.pi * C * V * (D₁ * u) ^ 3) :
    0 ≤ (-Real.log Z / β) / V ∧
      (-Real.log Z / β) / V ≤ (2 * Real.pi * C * D₁ ^ 3 / β₀) * u ^ 3 := by
  have hβ' := hβ₀.trans_le hβ
  have hLog : 0 ≤ -Real.log Z := neg_nonneg.mpr (Real.log_nonpos hZ.le hZ₁)
  have hNum : 0 ≤ 2 * Real.pi * C * V * (D₁ * u) ^ 3 := by positivity
  refine ⟨div_nonneg (div_nonneg hLog hβ'.le) hV.le, ?_⟩
  calc
    _ ≤ (2 * Real.pi * C * V * (D₁ * u) ^ 3 / β) / V :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hCutoff hβ'.le) hV.le
    _ ≤ (2 * Real.pi * C * V * (D₁ * u) ^ 3 / β₀) / V :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hNum hβ₀ hβ) hV.le
    _ = _ := by
      field_simp [hβ₀.ne', hV.ne']

end
end BoseEinstein
