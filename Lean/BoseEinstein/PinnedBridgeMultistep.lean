import BoseEinstein.PinnedBridgeSplit
import BoseEinstein.HalfPeriodIncrements
import BoseEinstein.HalfPeriodEntropyAux
import BoseEinstein.SweptDifferenceEntropy
import OAI.Analysis.HardSphere.Cutoffs.PathDiameter
import OAI.Analysis.HardSphere.Bridges.GaussianPacking

/-!
# Equal-step disintegration of a pinned Brownian bridge

Slicing a pinned bridge into `M + 1` equal intervals yields the `M`
independent-step displacements conditioned to sum to zero, together with
`M + 1` independent normalized sub-bridges. Each individual step increment
therefore has bounded density and finite relative entropy against free motion.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set InformationTheory
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The scaled displacement across the `j`-th of `n` equal time intervals. -/
def bridgeAllStepDisp (t : ℝ) {n : ℕ} (w : C(Time, ℝ)) (j : Fin n) : ℝ :=
  Real.sqrt (2 * ((n : ℝ) * t)) * (w (meshTime j 1) - w (meshTime j 0))

/-- The centered and rescaled sub-bridge on the `j`-th of `n` equal intervals. -/
def bridgeStepPiece {n : ℕ} (w : C(Time, ℝ)) (j : Fin n) : C(Time, ℝ) :=
  ⟨fun s ↦ Real.sqrt (n : ℝ) *
      (w (meshTime j s) - (1 - (s : ℝ)) * w (meshTime j 0) - (s : ℝ) * w (meshTime j 1)),
    continuous_const.mul (((w.continuous.comp (meshTime_continuous j)).sub
      ((continuous_const.sub continuous_subtype_val).mul continuous_const)).sub
      (continuous_subtype_val.mul continuous_const))⟩

@[simp] theorem bridgeStepPiece_apply {n : ℕ} (w : C(Time, ℝ)) (j : Fin n) (s : Time) :
    bridgeStepPiece w j s =
      Real.sqrt (n : ℝ) *
        (w (meshTime j s) - (1 - (s : ℝ)) * w (meshTime j 0) - (s : ℝ) * w (meshTime j 1)) :=
  rfl

theorem measurable_bridgeAllStepDisp (t : ℝ) {n : ℕ} (j : Fin n) :
    Measurable (fun w : C(Time, ℝ) ↦ bridgeAllStepDisp t w j) := by
  unfold bridgeAllStepDisp
  exact ((continuous_eval_const (meshTime j 1)).measurable.sub
    (continuous_eval_const (meshTime j 0)).measurable).const_mul _

theorem continuous_bridgeStepPiece {n : ℕ} (j : Fin n) :
    Continuous (fun w : C(Time, ℝ) ↦ bridgeStepPiece w j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Time, ℝ) × Time ↦
    Real.sqrt (n : ℝ) *
      (p.1 (meshTime j p.2) - (1 - (p.2 : ℝ)) * p.1 (meshTime j 0) -
        (p.2 : ℝ) * p.1 (meshTime j 1)))
  have h1 : Continuous (fun p : C(Time, ℝ) × Time ↦ p.1 (meshTime j p.2)) :=
    continuous_fst.eval ((meshTime_continuous j).comp continuous_snd)
  have h0 : Continuous (fun p : C(Time, ℝ) × Time ↦ p.1 (meshTime j 0)) :=
    (continuous_eval_const (meshTime j 0)).comp continuous_fst
  have h2 : Continuous (fun p : C(Time, ℝ) × Time ↦ p.1 (meshTime j 1)) :=
    (continuous_eval_const (meshTime j 1)).comp continuous_fst
  have hs : Continuous (fun p : C(Time, ℝ) × Time ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_const.mul (((h1.sub ((continuous_const.sub hs).mul h0)).sub (hs.mul h2)))

theorem measurable_bridgeStepPiece {n : ℕ} (j : Fin n) :
    Measurable (fun w : C(Time, ℝ) ↦ bridgeStepPiece w j) :=
  (continuous_bridgeStepPiece j).measurable

/-- Reconstructing the scaled increment across step `j` from its displacement and sub-bridge. -/
theorem bridge_step_reconstruct {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (w : C(Time, ℝ)) (j : Fin n) (s : Time) :
    Real.sqrt (2 * ((n : ℝ) * t)) * (w (meshTime j s) - w (meshTime j 0)) =
      (s : ℝ) * bridgeAllStepDisp t w j + Real.sqrt (2 * t) * bridgeStepPiece w j s := by
  have hsqrt : Real.sqrt (2 * t) * Real.sqrt (n : ℝ) = Real.sqrt (2 * ((n : ℝ) * t)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  simp only [bridgeAllStepDisp, bridgeStepPiece_apply]
  calc
    Real.sqrt (2 * ((n : ℝ) * t)) * (w (meshTime j s) - w (meshTime j 0))
      = Real.sqrt (2 * ((n : ℝ) * t)) *
          ((s : ℝ) * (w (meshTime j 1) - w (meshTime j 0)) +
            (w (meshTime j s) - (1 - (s : ℝ)) * w (meshTime j 0) - (s : ℝ) * w (meshTime j 1))) := by
        congr 1; ring
    _ = (s : ℝ) * (Real.sqrt (2 * ((n : ℝ) * t)) * (w (meshTime j 1) - w (meshTime j 0))) +
        (Real.sqrt (2 * t) * Real.sqrt (n : ℝ)) *
          (w (meshTime j s) - (1 - (s : ℝ)) * w (meshTime j 0) - (s : ℝ) * w (meshTime j 1)) := by
        rw [hsqrt]; ring
    _ = _ := by ring

theorem meshTime_castSucc_one_eq_succ_zero {M : ℕ} (i : Fin M) :
    meshTime (m := M + 1) i.castSucc 1 = meshTime (m := M + 1) i.succ 0 := by
  apply Subtype.ext
  simp [meshTime]

private def gridTime (M k : ℕ) (hk : k ≤ M + 1) : Time :=
  ⟨(k : ℝ) / ((M + 1 : ℕ) : ℝ),
    ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg (M + 1)),
      (div_le_one (Nat.cast_pos.mpr (Nat.succ_pos M))).mpr (Nat.cast_le.mpr hk)⟩⟩

theorem sum_bridgeAllStepDisp (t : ℝ) (M : ℕ) (w : C(Time, ℝ)) :
    (∑ j : Fin (M + 1), bridgeAllStepDisp t w j) =
      Real.sqrt (2 * (((M + 1 : ℕ) : ℝ) * t)) * (w 1 - w 0) := by
  have htel : ∀ k : ℕ, (hk : k ≤ M + 1) →
      (∑ j : Fin k, (w (meshTime (m := M + 1) ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ 1) -
        w (meshTime (m := M + 1) ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ 0))) =
      w (gridTime M k hk) - w 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : gridTime M 0 hk = 0 := by apply Subtype.ext; simp [gridTime]
      simp [h0]
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      have hPrev := ih (Nat.le_of_succ_le hk)
      have h1 : meshTime (m := M + 1) ⟨k, hk⟩ 0 = gridTime M k (Nat.le_of_succ_le hk) := by
        apply Subtype.ext; simp [meshTime, gridTime]
      have h2 : meshTime (m := M + 1) ⟨k, hk⟩ 1 = gridTime M (k + 1) hk := by
        apply Subtype.ext; simp [meshTime, gridTime]
      change (∑ j : Fin k, (w (meshTime (m := M + 1) ⟨j.val, _⟩ 1) -
          w (meshTime (m := M + 1) ⟨j.val, _⟩ 0))) +
        (w (meshTime (m := M + 1) ⟨k, hk⟩ 1) - w (meshTime (m := M + 1) ⟨k, hk⟩ 0)) = _
      rw [hPrev, h1, h2]
      ring
  have hfull := htel (M + 1) le_rfl
  have h1 : gridTime M (M + 1) le_rfl = 1 := by
    apply Subtype.ext
    exact div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M))
  rw [h1] at hfull
  unfold bridgeAllStepDisp
  rw [← Finset.mul_sum, hfull]

theorem bridgeAllStepDisp_last_of_endpoints (t : ℝ) (M : ℕ) {w : C(Time, ℝ)}
    (hw : w 0 = 0 ∧ w 1 = 0) :
    bridgeAllStepDisp t w (Fin.last M) = -∑ i : Fin M, bridgeAllStepDisp t w i.castSucc := by
  have h := sum_bridgeAllStepDisp t M w
  rw [hw.1, hw.2, sub_self, mul_zero, Fin.sum_univ_castSucc] at h
  linarith

/-- The `M` independent displacements and `M + 1` sub-bridges of a scalar bridge. -/
def bridgeSplit (t : ℝ) (M : ℕ) (w : C(Time, ℝ)) :
    (Fin M → ℝ) × (Fin (M + 1) → C(Time, ℝ)) :=
  (fun i ↦ bridgeAllStepDisp t w i.castSucc, fun j ↦ bridgeStepPiece w j)

theorem measurable_bridgeSplit (t : ℝ) (M : ℕ) : Measurable (bridgeSplit t M) := by
  have h1 : Measurable (fun w : C(Time, ℝ) ↦ fun i : Fin M ↦ bridgeAllStepDisp t w i.castSucc) :=
    measurable_pi_iff.mpr (fun i ↦ measurable_bridgeAllStepDisp t i.castSucc)
  have h2 : Measurable (fun w : C(Time, ℝ) ↦ fun j : Fin (M + 1) ↦ bridgeStepPiece w j) :=
    measurable_pi_iff.mpr (fun j ↦ measurable_bridgeStepPiece j)
  exact h1.prodMk h2

/-- The conditional density of the first `M` steps of a `(M + 1)`-step closed Gaussian chain. -/
def stepChainDensity (t : ℝ) (M : ℕ) (z : Fin M → ℝ) : ℝ≥0∞ :=
  ((∏ i : Fin M, gaussianPDF 0 (2 * t).toNNReal (z i)) *
      gaussianPDF 0 (2 * t).toNNReal (-∑ i : Fin M, z i)) /
    gaussianPDF 0 (2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal 0

theorem measurable_stepChainDensity (t : ℝ) (M : ℕ) : Measurable (stepChainDensity t M) := by
  unfold stepChainDensity
  exact ((Finset.measurable_fun_prod _ fun i _ ↦
      (measurable_gaussianPDF 0 _).comp (measurable_pi_apply i)).mul
    ((measurable_gaussianPDF 0 _).comp
      ((Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i).neg))).div_const _

private theorem gaussianPDFReal_zero_pos {v : ℝ≥0} (hv : 0 < v) :
    0 < gaussianPDFReal 0 v 0 := by
  rw [gaussianPDFReal]
  have hv' : (0 : ℝ) < v := hv
  positivity

private theorem gaussianPDF_zero_pos {v : ℝ≥0} (hv : 0 < v) :
    0 < gaussianPDF 0 v 0 :=
  ENNReal.ofReal_pos.mpr (gaussianPDFReal_zero_pos hv)

private theorem gaussianPDF_zero_ne_top (v : ℝ≥0) :
    gaussianPDF 0 v 0 ≠ ∞ := ENNReal.ofReal_ne_top

private theorem gaussianPDFReal_step_ratio {t : ℝ} (ht : 0 < t) (M : ℕ) (x : ℝ) :
    gaussianPDFReal 0 (2 * t * (((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ))).toNNReal x =
      gaussianPDFReal 0 (2 * t).toNNReal x *
        gaussianPDFReal 0 (2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal (-x) /
        gaussianPDFReal 0 (2 * (((M + 2 : ℕ) : ℝ) * t)).toNNReal 0 := by
  have hm1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hm2 : (0 : ℝ) < (M + 2 : ℕ) := by positivity
  have hv1 : ((2 * t).toNNReal : ℝ) = 2 * t := Real.coe_toNNReal _ (by positivity)
  have hv2 : ((2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal : ℝ) = 2 * ((M + 1 : ℕ) * t) :=
    Real.coe_toNNReal _ (by positivity)
  have hv3 : ((2 * (((M + 2 : ℕ) : ℝ) * t)).toNNReal : ℝ) = 2 * ((M + 2 : ℕ) * t) :=
    Real.coe_toNNReal _ (by positivity)
  have hv0 : ((2 * t * (((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ))).toNNReal : ℝ) =
      2 * t * ((M + 1 : ℕ) / (M + 2 : ℕ)) :=
    Real.coe_toNNReal _ (by positivity)
  simp only [gaussianPDFReal, sub_zero, neg_sq, zero_pow (by decide : (2 : ℕ) ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one, hv1, hv2, hv3, hv0]
  have hpre :
      (Real.sqrt (2 * Real.pi * (2 * t * (((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ)))))⁻¹ =
      (Real.sqrt (2 * Real.pi * (2 * t)))⁻¹ *
        (Real.sqrt (2 * Real.pi * (2 * (((M + 1 : ℕ) : ℝ) * t))))⁻¹ /
        (Real.sqrt (2 * Real.pi * (2 * (((M + 2 : ℕ) : ℝ) * t))))⁻¹ := by
    rw [div_inv_eq_mul, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_inv,
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [ht.ne', hm1.ne', hm2.ne', Real.pi_ne_zero]
  have hexp :
      -(x ^ 2) / (2 * (2 * t * (((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ)))) =
      -(x ^ 2) / (2 * (2 * t)) + -(x ^ 2) / (2 * (2 * (((M + 1 : ℕ) : ℝ) * t))) := by
    have hcast : ((M + 2 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    field_simp [ht.ne', hm1.ne', hm2.ne']
    rw [hcast]; ring
  rw [hpre, hexp, Real.exp_add]
  ring

private theorem gaussianPDFReal_shift_prod {t : ℝ} (ht : 0 < t) (M : ℕ) (x : ℝ)
    (v : Fin M → ℝ) :
    (∏ i : Fin M, gaussianPDFReal 0 (2 * t).toNNReal (v i - x / ((M + 1 : ℕ) : ℝ))) *
      gaussianPDFReal 0 (2 * t).toNNReal (-(∑ i : Fin M, v i) - x / ((M + 1 : ℕ) : ℝ)) =
    ((∏ i : Fin M, gaussianPDFReal 0 (2 * t).toNNReal (v i)) *
      gaussianPDFReal 0 (2 * t).toNNReal (-∑ i : Fin M, v i)) *
      (gaussianPDFReal 0 (2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal (-x) /
        gaussianPDFReal 0 (2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal 0) := by
  have hm1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hv1 : ((2 * t).toNNReal : ℝ) = 2 * t := Real.coe_toNNReal _ (by positivity)
  have hv2 : ((2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal : ℝ) = 2 * ((M + 1 : ℕ) * t) :=
    Real.coe_toNNReal _ (by positivity)
  simp only [gaussianPDFReal, sub_zero, neg_sq, zero_pow (by decide : (2 : ℕ) ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one, hv1, hv2]
  have hprePos : (Real.sqrt (2 * Real.pi * (2 * (((M + 1 : ℕ) : ℝ) * t))))⁻¹ ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hprePos]
  simp only [Finset.prod_mul_distrib, ← Real.exp_sum]
  let a := -(2 * (2 * t))⁻¹
  have hsum :
      (∑ i : Fin M, -(v i - x / ((M + 1 : ℕ) : ℝ)) ^ 2 / (2 * (2 * t))) +
        -((-∑ i : Fin M, v i) - x / ((M + 1 : ℕ) : ℝ)) ^ 2 / (2 * (2 * t)) =
      (∑ i : Fin M, -(v i) ^ 2 / (2 * (2 * t))) +
        -(-∑ i : Fin M, v i) ^ 2 / (2 * (2 * t)) +
        -(x ^ 2) / (2 * (2 * (((M + 1 : ℕ) : ℝ) * t))) := by
    let c := x / ((M + 1 : ℕ) : ℝ)
    have hsq : (∑ i : Fin M, (v i - c) ^ 2) + ((-∑ i : Fin M, v i) - c) ^ 2 =
        (∑ i : Fin M, v i ^ 2) + (-∑ i : Fin M, v i) ^ 2 + ((M + 1 : ℕ) : ℝ) * c ^ 2 := by
      have h1 : ∀ i : Fin M, (v i - c) ^ 2 = v i ^ 2 - 2 * c * v i + c ^ 2 := fun i ↦ by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hc : ((M + 1 : ℕ) : ℝ) * c ^ 2 = x ^ 2 / ((M + 1 : ℕ) : ℝ) := by
      dsimp only [c]
      field_simp [hm1.ne']
    have ha (y : ℝ) : -y / (2 * (2 * t)) = a * y := by dsimp only [a]; ring
    simp_rw [ha, ← Finset.mul_sum]
    rw [← mul_add, ← mul_add, hsq, hc]
    dsimp only [a]
    field_simp [ht.ne', hm1.ne']
    ring
  have h1 :
      (∏ _i : Fin M, (Real.sqrt (2 * Real.pi * (2 * t)))⁻¹) *
        Real.exp (∑ i : Fin M, -(v i - x / ((M + 1 : ℕ) : ℝ)) ^ 2 / (2 * (2 * t))) *
        ((Real.sqrt (2 * Real.pi * (2 * t)))⁻¹ *
          Real.exp (-((-∑ i : Fin M, v i) - x / ((M + 1 : ℕ) : ℝ)) ^ 2 / (2 * (2 * t)))) =
      ((∏ _i : Fin M, (Real.sqrt (2 * Real.pi * (2 * t)))⁻¹) *
          (Real.sqrt (2 * Real.pi * (2 * t)))⁻¹) *
        Real.exp ((∑ i : Fin M, -(v i - x / ((M + 1 : ℕ) : ℝ)) ^ 2 / (2 * (2 * t))) +
          -((-∑ i : Fin M, v i) - x / ((M + 1 : ℕ) : ℝ)) ^ 2 / (2 * (2 * t))) := by
    rw [Real.exp_add]; ring
  have h2 :
      ((∏ _i : Fin M, (Real.sqrt (2 * Real.pi * (2 * t)))⁻¹) *
          Real.exp (∑ i : Fin M, -(v i) ^ 2 / (2 * (2 * t))) *
        ((Real.sqrt (2 * Real.pi * (2 * t)))⁻¹ *
          Real.exp (-(∑ i : Fin M, v i) ^ 2 / (2 * (2 * t))))) *
        Real.exp (-(x ^ 2) / (2 * (2 * (((M + 1 : ℕ) : ℝ) * t)))) =
      ((∏ _i : Fin M, (Real.sqrt (2 * Real.pi * (2 * t)))⁻¹) *
          (Real.sqrt (2 * Real.pi * (2 * t)))⁻¹) *
        Real.exp ((∑ i : Fin M, -(v i) ^ 2 / (2 * (2 * t))) +
          -(-∑ i : Fin M, v i) ^ 2 / (2 * (2 * t)) +
          -(x ^ 2) / (2 * (2 * (((M + 1 : ℕ) : ℝ) * t)))) := by
    rw [neg_sq, Real.exp_add, Real.exp_add]; ring
  rw [h1, h2, hsum]

private theorem stepChainDensity_succ {t : ℝ} (ht : 0 < t) (M : ℕ) (x : ℝ) (v : Fin M → ℝ) :
    stepChainDensity t (M + 1) (Fin.cons x (fun i ↦ v i - x / ((M + 1 : ℕ) : ℝ))) =
      gaussianPDF 0 (2 * t * (((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ))).toNNReal x *
        stepChainDensity t M v := by
  have hm1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hm2 : (0 : ℝ) < (M + 2 : ℕ) := by positivity
  have hsum : -(∑ i : Fin (M + 1), Fin.cons (α := fun _ ↦ ℝ) x (fun j ↦ v j - x / ((M + 1 : ℕ) : ℝ)) i) =
      -(∑ j : Fin M, v j) - x / ((M + 1 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm1.ne']
    push_cast
    ring
  unfold stepChainDensity
  rw [Fin.prod_univ_succ, hsum]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hg (u : ℝ≥0) (y : ℝ) : gaussianPDF 0 u y = ENNReal.ofReal (gaussianPDFReal 0 u y) := rfl
  simp_rw [hg]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg ..),
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg ..)]
  have hpos1 : 0 < gaussianPDFReal 0 (2 * (((M + 1 : ℕ) : ℝ) * t)).toNNReal 0 :=
    gaussianPDFReal_zero_pos (Real.toNNReal_pos.mpr (by positivity))
  have hpos2 : 0 < gaussianPDFReal 0 (2 * (((M + 2 : ℕ) : ℝ) * t)).toNNReal 0 :=
    gaussianPDFReal_zero_pos (Real.toNNReal_pos.mpr (by positivity))
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..),
      ← ENNReal.ofReal_mul (mul_nonneg (gaussianPDFReal_nonneg ..)
        (Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg ..)),
      ← ENNReal.ofReal_div_of_pos hpos2,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg ..),
      ← ENNReal.ofReal_div_of_pos hpos1,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 1
  rw [mul_assoc, gaussianPDFReal_shift_prod ht M x v, gaussianPDFReal_step_ratio ht M x]
  field_simp [hpos1.ne', hpos2.ne']

private theorem bridgeSplit_succ_eq {t : ℝ} (ht : 0 ≤ t) (M : ℕ) {w : C(Time, ℝ)}
    (hw : w 0 = 0 ∧ w 1 = 0) :
    let u := splitTime 1 ((M + 1 : ℕ) : ℝ) zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos M))
    let sp := splitPinnedBridge u w
    let x := Real.sqrt (2 * (((M + 2 : ℕ) : ℝ) * t)) * sp.1
    let tail := bridgeSplit t M sp.2.2
    bridgeSplit t (M + 1) w =
      (Fin.cons x (fun i ↦ tail.1 i - x / ((M + 1 : ℕ) : ℝ)), Fin.cons sp.2.1 tail.2) := by
  intro u sp x tail
  have hm1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hm2 : (0 : ℝ) < (M + 2 : ℕ) := by positivity
  have huVal : (u : ℝ) = 1 / ((M + 2 : ℕ) : ℝ) := by
    change (1 : ℝ) / (1 + ((M + 1 : ℕ) : ℝ)) = 1 / ((M + 2 : ℕ) : ℝ)
    push_cast; ring
  have h1u : 1 - (u : ℝ) = ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) := by
    rw [huVal]; field_simp [hm2.ne']; push_cast; ring
  have hsqrtU : (Real.sqrt (u : ℝ))⁻¹ = Real.sqrt ((M + 2 : ℕ) : ℝ) := by
    rw [huVal, one_div, Real.sqrt_inv, inv_inv]
  have hsqrt1U : Real.sqrt (2 * (((M + 2 : ℕ) : ℝ) * t)) * Real.sqrt (1 - (u : ℝ)) =
      Real.sqrt (2 * (((M + 1 : ℕ) : ℝ) * t)) := by
    rw [h1u, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hm2.ne']
  have hsqrt1U' : Real.sqrt ((M + 2 : ℕ) : ℝ) * Real.sqrt (1 - (u : ℝ)) =
      Real.sqrt ((M + 1 : ℕ) : ℝ) := by
    rw [h1u, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hm2.ne']
  have hu0 : meshTime (m := M + 2) (0 : Fin (M + 2)) 0 = 0 := by
    apply Subtype.ext; simp [meshTime]
  have hu1 : meshTime (m := M + 2) (0 : Fin (M + 2)) 1 = u := by
    rw [mesh_firstTime (Nat.succ_pos M) 1]
    exact prefixTime_one u
  have hSuf (s : Time) : w (suffixTime u s) =
      (1 - (s : ℝ)) * w u + Real.sqrt (1 - (u : ℝ)) * sp.2.2 s := by
    have h1 : (Real.sqrt (1 - (u : ℝ))) ≠ 0 :=
      (Real.sqrt_pos.mpr (by rw [h1u]; positivity)).ne'
    have hsp : sp.2.2 s = (Real.sqrt (1 - (u : ℝ)))⁻¹ *
        ((w (suffixTime u s) - w u) - (s : ℝ) * (w 1 - w u)) := by
      simp only [sp, splitPinnedBridge, centerAtEndpoint_apply, normalizedSuffix, smul_apply,
        ContinuousMap.smul_apply, smul_eq_mul, suffixMap_apply, suffixTime_one]
      ring
    rw [hw.2] at hsp
    have hmul := congrArg (fun a ↦ Real.sqrt (1 - (u : ℝ)) * a) hsp
    rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul] at hmul
    linarith
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [bridgeSplit, bridgeAllStepDisp, Fin.cons_zero, x, sp, splitPinnedBridge,
        Fin.castSucc_zero, hu0, hu1, hw.1, sub_zero]
    · simp only [bridgeSplit, Fin.cons_succ, tail, bridgeAllStepDisp]
      have hj0 : meshTime (m := M + 2) j.succ.castSucc 0 = suffixTime u (meshTime (m := M + 1) j.castSucc 0) :=
        mesh_nextTime (Nat.succ_pos M) j.castSucc 0
      have hj1 : meshTime (m := M + 2) j.succ.castSucc 1 = suffixTime u (meshTime (m := M + 1) j.castSucc 1) :=
        mesh_nextTime (Nat.succ_pos M) j.castSucc 1
      rw [hj0, hj1, hSuf, hSuf]
      have hdiff : (meshTime (m := M + 1) j.castSucc 1 : ℝ) - (meshTime (m := M + 1) j.castSucc 0 : ℝ) =
          1 / ((M + 1 : ℕ) : ℝ) := by
        simp only [meshTime, Set.Icc.coe_one, Set.Icc.coe_zero, add_zero]
        field_simp [hm1.ne']; ring
      have hlin : (1 - (meshTime (m := M + 1) j.castSucc 1 : ℝ)) * w u -
          (1 - (meshTime (m := M + 1) j.castSucc 0 : ℝ)) * w u = -(w u / ((M + 1 : ℕ) : ℝ)) := by
        calc
          _ = -(((meshTime (m := M + 1) j.castSucc 1 : ℝ) -
                (meshTime (m := M + 1) j.castSucc 0 : ℝ)) * w u) := by ring
          _ = _ := by rw [hdiff]; ring
      calc
        Real.sqrt (2 * (((M + 2 : ℕ) : ℝ) * t)) *
            (((1 - (meshTime (m := M + 1) j.castSucc 1 : ℝ)) * w u +
                Real.sqrt (1 - (u : ℝ)) * sp.2.2 (meshTime j.castSucc 1)) -
              ((1 - (meshTime (m := M + 1) j.castSucc 0 : ℝ)) * w u +
                Real.sqrt (1 - (u : ℝ)) * sp.2.2 (meshTime j.castSucc 0)))
          = Real.sqrt (2 * (((M + 2 : ℕ) : ℝ) * t)) * Real.sqrt (1 - (u : ℝ)) *
              (sp.2.2 (meshTime j.castSucc 1) - sp.2.2 (meshTime j.castSucc 0)) +
            Real.sqrt (2 * (((M + 2 : ℕ) : ℝ) * t)) *
              ((1 - (meshTime (m := M + 1) j.castSucc 1 : ℝ)) * w u -
                (1 - (meshTime (m := M + 1) j.castSucc 0 : ℝ)) * w u) := by ring
        _ = _ := by
          rw [hsqrt1U, hlin]
          dsimp only [x, sp, splitPinnedBridge]
          ring
  · funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · ext s
      simp only [bridgeSplit, Fin.cons_zero, bridgeStepPiece_apply, sp, splitPinnedBridge,
        centerAtEndpoint_apply, normalizedPrefix, smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
        prefixMap_apply, prefixTime_one, hsqrtU, hu0, hu1, hw.1]
      rw [mesh_firstTime (Nat.succ_pos M) s]
      ring
    · ext s
      simp only [bridgeSplit, Fin.cons_succ, tail, bridgeStepPiece_apply]
      rw [mesh_nextTime (Nat.succ_pos M) i s, mesh_nextTime (Nat.succ_pos M) i 0,
        mesh_nextTime (Nat.succ_pos M) i 1, hSuf, hSuf, hSuf]
      have hlin : (meshTime (m := M + 1) i s : ℝ) =
          (1 - (s : ℝ)) * (meshTime (m := M + 1) i 0 : ℝ) +
            (s : ℝ) * (meshTime (m := M + 1) i 1 : ℝ) := by
        simp only [meshTime, Set.Icc.coe_zero, Set.Icc.coe_one, add_zero]
        field_simp [hm1.ne']; ring
      calc
        Real.sqrt ((M + 2 : ℕ) : ℝ) *
            (((1 - (meshTime i s : ℝ)) * w u + Real.sqrt (1 - (u : ℝ)) * sp.2.2 (meshTime i s)) -
              (1 - (s : ℝ)) * ((1 - (meshTime i 0 : ℝ)) * w u +
                Real.sqrt (1 - (u : ℝ)) * sp.2.2 (meshTime i 0)) -
              (s : ℝ) * ((1 - (meshTime i 1 : ℝ)) * w u +
                Real.sqrt (1 - (u : ℝ)) * sp.2.2 (meshTime i 1)))
          = Real.sqrt ((M + 2 : ℕ) : ℝ) * Real.sqrt (1 - (u : ℝ)) *
              (sp.2.2 (meshTime i s) - (1 - (s : ℝ)) * sp.2.2 (meshTime i 0) -
                (s : ℝ) * sp.2.2 (meshTime i 1)) +
            Real.sqrt ((M + 2 : ℕ) : ℝ) *
              (((1 - (s : ℝ)) * (meshTime i 0 : ℝ) + (s : ℝ) * (meshTime i 1 : ℝ) -
                (meshTime i s : ℝ)) * w u) := by ring
        _ = _ := by rw [hsqrt1U', hlin]; ring

private def shiftConsEquiv (M : ℕ) : ℝ × (Fin M → ℝ) ≃ᵐ (Fin (M + 1) → ℝ) where
  toFun p := Fin.cons p.1 (fun i ↦ p.2 i - p.1 / ((M + 1 : ℕ) : ℝ))
  invFun z := (z 0, fun i ↦ z i.succ + z 0 / ((M + 1 : ℕ) : ℝ))
  left_inv p := by
    apply Prod.ext
    · simp
    · funext i; simp
  right_inv z := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_fst
    · exact ((measurable_pi_apply j).comp measurable_snd).sub (measurable_fst.div_const _)
  measurable_invFun :=
    (measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).add
        ((measurable_pi_apply 0).div_const _))

private theorem shiftConsEquiv_preserving (M : ℕ) :
    MeasurePreserving (shiftConsEquiv M)
      ((volume : Measure ℝ).prod (volume : Measure (Fin M → ℝ)))
      (volume : Measure (Fin (M + 1) → ℝ)) := by
  let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
  have hA : MeasurePreserving A.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin M → ℝ)))
      (volume : Measure (Fin (M + 1) → ℝ)) := by
    simpa only [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ (volume : Measure ℝ)) 0).symm A
  let S (p : ℝ × (Fin M → ℝ)) : ℝ × (Fin M → ℝ) :=
    (p.1, fun i ↦ p.2 i - p.1 / ((M + 1 : ℕ) : ℝ))
  have hS : MeasurePreserving S
      ((volume : Measure ℝ).prod (volume : Measure (Fin M → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin M → ℝ))) := by
    change MeasurePreserving
      (fun p : ℝ × (Fin M → ℝ) ↦ (id p.1, p.2 - fun _ ↦ p.1 / ((M + 1 : ℕ) : ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin M → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin M → ℝ)))
    apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun (x : ℝ) (v : Fin M → ℝ) ↦ v - (fun _ ↦ x / ((M + 1 : ℕ) : ℝ)))
    · exact measurable_snd.sub (measurable_pi_iff.mpr fun _ ↦ measurable_fst.div_const _)
    · exact Filter.Eventually.of_forall fun x ↦ (measurePreserving_sub_right volume _).map_eq
  have heq : (shiftConsEquiv M : ℝ × (Fin M → ℝ) → (Fin (M + 1) → ℝ)) = A.symm ∘ S := by
    funext p
    change Fin.cons p.1 (fun i ↦ p.2 i - p.1 / ((M + 1 : ℕ) : ℝ)) = A.symm (S p)
    simp only [A, S, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero, cast_eq]
  rw [heq]
  exact hA.comp hS

set_option maxHeartbeats 650000 in
/-- Slicing `bridgeLaw` into `M + 1` equal intervals gives the exact zero-sum
Gaussian chain density and `M + 1` independent sub-bridges. -/
theorem bridgeSplit_preserving {t : ℝ} (ht : 0 < t) (M : ℕ) :
    MeasurePreserving (bridgeSplit t M) bridgeLaw
      ((volume.withDensity (stepChainDensity t M)).prod
        (Measure.pi (fun _ : Fin (M + 1) ↦ bridgeLaw))) := by
  induction M with
  | zero =>
    have hD : stepChainDensity t 0 = (1 : (Fin 0 → ℝ) → ℝ≥0∞) := by
      funext z
      simp only [stepChainDensity, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty,
        neg_zero, one_mul, zero_add, Nat.cast_one, Pi.one_apply]
      exact ENNReal.div_self (gaussianPDF_zero_pos (Real.toNNReal_pos.mpr (by positivity))).ne'
        (gaussianPDF_zero_ne_top _)
    have hVol : (volume : Measure (Fin 0 → ℝ)).withDensity (stepChainDensity t 0) =
        Measure.dirac Fin.elim0 := by
      rw [hD, withDensity_one, volume_pi, Measure.pi_of_empty]
      congr 1
    let e : C(Time, ℝ) → (Fin 0 → ℝ) × (Fin 1 → C(Time, ℝ)) := fun w ↦ (Fin.elim0, fun _ ↦ w)
    have hAe : bridgeSplit t 0 =ᵐ[bridgeLaw] e := by
      filter_upwards [bridge_endpoints] with w hw
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · funext j
        ext s
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        have h0 : meshTime (0 : Fin 1) 0 = 0 := by apply Subtype.ext; simp [meshTime]
        have h1 : meshTime (0 : Fin 1) 1 = 1 := by apply Subtype.ext; simp [meshTime]
        have hs : meshTime (0 : Fin 1) s = s := by apply Subtype.ext; simp [meshTime]
        simp [bridgeSplit, bridgeStepPiece_apply, h0, h1, hs, hw.1, hw.2, e]
    refine ⟨measurable_bridgeSplit t 0, ?_⟩
    rw [Measure.map_congr hAe, hVol]
    have hP : MeasurePreserving (fun w : C(Time, ℝ) ↦ fun _ : Fin 1 ↦ w) bridgeLaw
        (Measure.pi (fun _ : Fin 1 ↦ bridgeLaw)) := by
      have hEquiv := (measurePreserving_piFinSuccAbove (fun _ : Fin 1 ↦ bridgeLaw) 0).symm
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ C(Time, ℝ)) 0)
      have h0 : Measure.pi (fun _ : Fin 0 ↦ bridgeLaw) = Measure.dirac Fin.elim0 := by
        rw [Measure.pi_of_empty]; congr 1
      have hLeft : MeasurePreserving (fun w : C(Time, ℝ) ↦ (w, (Fin.elim0 : Fin 0 → C(Time, ℝ))))
          bridgeLaw (bridgeLaw.prod (Measure.dirac Fin.elim0)) :=
        ⟨measurable_id.prodMk measurable_const, (Measure.prod_dirac _).symm⟩
      have hcomp := hEquiv.comp (h0 ▸ hLeft)
      refine ⟨measurable_pi_iff.mpr fun _ ↦ measurable_id, ?_⟩
      convert hcomp.map_eq using 2
      funext w j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hDir : MeasurePreserving (fun y : Fin 1 → C(Time, ℝ) ↦ ((Fin.elim0 : Fin 0 → ℝ), y))
        (Measure.pi (fun _ : Fin 1 ↦ bridgeLaw))
        ((Measure.dirac Fin.elim0).prod (Measure.pi (fun _ : Fin 1 ↦ bridgeLaw))) :=
      ⟨measurable_const.prodMk measurable_id, (Measure.dirac_prod _).symm⟩
    exact (hDir.comp hP).map_eq
  | succ M ih =>
    let u := splitTime 1 ((M + 1 : ℕ) : ℝ) zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos M))
    have hm1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    have hm2 : (0 : ℝ) < (M + 2 : ℕ) := by positivity
    have huVal : (u : ℝ) = 1 / ((M + 2 : ℕ) : ℝ) := by
      change (1 : ℝ) / (1 + ((M + 1 : ℕ) : ℝ)) = 1 / ((M + 2 : ℕ) : ℝ)
      push_cast; ring
    have hu0 : 0 < (u : ℝ) := by rw [huVal]; positivity
    have hu1 : (u : ℝ) < 1 := by
      rw [huVal, div_lt_one hm2]
      exact_mod_cast (by omega : 1 < M + 2)
    have hSplit := splitPinnedBridge_preserving u hu0 hu1
    let scale := Real.sqrt (2 * (((M + 2 : ℕ) : ℝ) * t))
    let vStep := (2 * t * (((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ))).toNNReal
    have hvStep : 0 < vStep := Real.toNNReal_pos.mpr (by positivity)
    have hScale : MeasurePreserving (fun y : ℝ ↦ scale * y)
        (gaussianReal 0 (((u : ℝ) * (1 - (u : ℝ))).toNNReal))
        (gaussianReal 0 vStep) := by
      have hLaw := gaussianReal_const_mul
        (HasLaw.id (μ := gaussianReal 0 (((u : ℝ) * (1 - (u : ℝ))).toNNReal))) scale
      have hv : (NNReal.mk (scale ^ 2) (sq_nonneg _)) * ((u : ℝ) * (1 - (u : ℝ))).toNNReal = vStep := by
        apply Subtype.ext
        change scale ^ 2 * (((u : ℝ) * (1 - (u : ℝ))).toNNReal : ℝ) = (vStep : ℝ)
        rw [Real.sq_sqrt (by positivity), Real.coe_toNNReal _ (mul_nonneg hu0.le (sub_nonneg.mpr hu1.le)),
          Real.coe_toNNReal _ (by positivity), huVal]
        field_simp [hm2.ne']
        push_cast; ring
      refine ⟨measurable_id.const_mul scale, ?_⟩
      have h := hLaw.map_eq
      simp only [id_eq, mul_zero, hv] at h
      exact h
    let ν₁ := gaussianReal 0 vStep
    let ν₂ := volume.withDensity (stepChainDensity t M)
    let βTail := Measure.pi (fun _ : Fin (M + 1) ↦ bridgeLaw)
    have hStep1 : MeasurePreserving
        (fun p : ℝ × (C(Time, ℝ) × C(Time, ℝ)) ↦ (scale * p.1, (p.2.1, bridgeSplit t M p.2.2)))
        ((gaussianReal 0 (((u : ℝ) * (1 - (u : ℝ))).toNNReal)).prod (bridgeLaw.prod bridgeLaw))
        (ν₁.prod (bridgeLaw.prod (ν₂.prod βTail))) :=
      hScale.prod ((MeasurePreserving.id bridgeLaw).prod ih)
    let reg (p : ℝ × (C(Time, ℝ) × ((Fin M → ℝ) × (Fin (M + 1) → C(Time, ℝ))))) :
        (ℝ × (Fin M → ℝ)) × (C(Time, ℝ) × (Fin (M + 1) → C(Time, ℝ))) :=
      ((p.1, p.2.2.1), (p.2.1, p.2.2.2))
    have hReg : MeasurePreserving reg
        (ν₁.prod (bridgeLaw.prod (ν₂.prod βTail)))
        ((ν₁.prod ν₂).prod (bridgeLaw.prod βTail)) := by
      let e₁ : ℝ × (C(Time, ℝ) × ((Fin M → ℝ) × (Fin (M + 1) → C(Time, ℝ)))) ≃ᵐ
          ℝ × ((C(Time, ℝ) × (Fin M → ℝ)) × (Fin (M + 1) → C(Time, ℝ))) :=
        (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm
      let e₂ := (MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.prodComm (α := C(Time, ℝ)) (β := Fin M → ℝ)).prodCongr
          (MeasurableEquiv.refl (Fin (M + 1) → C(Time, ℝ))))
      let e₃ := (MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.prodAssoc (α := Fin M → ℝ) (β := C(Time, ℝ)) (γ := Fin (M + 1) → C(Time, ℝ)))
      let e₄ := (MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin M → ℝ)
        (γ := C(Time, ℝ) × (Fin (M + 1) → C(Time, ℝ)))).symm
      have h1 : MeasurePreserving e₁
          (ν₁.prod (bridgeLaw.prod (ν₂.prod βTail)))
          (ν₁.prod ((bridgeLaw.prod ν₂).prod βTail)) :=
        (MeasurePreserving.id ν₁).prod ((measurePreserving_prodAssoc bridgeLaw ν₂ βTail).symm _)
      have h2 : MeasurePreserving e₂
          (ν₁.prod ((bridgeLaw.prod ν₂).prod βTail))
          (ν₁.prod ((ν₂.prod bridgeLaw).prod βTail)) :=
        (MeasurePreserving.id ν₁).prod (Measure.measurePreserving_swap.prod (MeasurePreserving.id βTail))
      have h3 : MeasurePreserving e₃
          (ν₁.prod ((ν₂.prod bridgeLaw).prod βTail))
          (ν₁.prod (ν₂.prod (bridgeLaw.prod βTail))) :=
        (MeasurePreserving.id ν₁).prod (measurePreserving_prodAssoc ν₂ bridgeLaw βTail)
      have h4 : MeasurePreserving e₄
          (ν₁.prod (ν₂.prod (bridgeLaw.prod βTail)))
          ((ν₁.prod ν₂).prod (bridgeLaw.prod βTail)) :=
        (measurePreserving_prodAssoc ν₁ ν₂ (bridgeLaw.prod βTail)).symm _
      exact h4.comp (h3.comp (h2.comp h1))
    let B := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 2) ↦ C(Time, ℝ)) 0
    have hB : MeasurePreserving B.symm (bridgeLaw.prod βTail)
        (Measure.pi (fun _ : Fin (M + 2) ↦ bridgeLaw)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 2) ↦ bridgeLaw) 0).symm B
    have hShift : MeasurePreserving (shiftConsEquiv M) (ν₁.prod ν₂)
        (volume.withDensity (stepChainDensity t (M + 1))) := by
      have hProd : ν₁.prod ν₂ =
          ((volume : Measure ℝ).prod (volume : Measure (Fin M → ℝ))).withDensity
            (fun p ↦ gaussianPDF 0 vStep p.1 * stepChainDensity t M p.2) := by
        rw [show ν₁ = volume.withDensity (gaussianPDF 0 vStep) from gaussianReal_of_var_ne_zero 0 hvStep.ne']
        exact prod_withDensity (measurable_gaussianPDF 0 vStep) (measurable_stepChainDensity t M)
      refine ⟨(shiftConsEquiv M).measurable, ?_⟩
      ext S hS
      rw [Measure.map_apply (shiftConsEquiv M).measurable hS, hProd,
        withDensity_apply _ ((shiftConsEquiv M).measurable hS),
        withDensity_apply _ hS,
        ← lintegral_indicator ((shiftConsEquiv M).measurable hS),
        ← lintegral_indicator hS]
      have hInd (p : ℝ × (Fin M → ℝ)) :
          (shiftConsEquiv M ⁻¹' S).indicator
              (fun q ↦ gaussianPDF 0 vStep q.1 * stepChainDensity t M q.2) p =
            S.indicator (stepChainDensity t (M + 1)) (shiftConsEquiv M p) := by
        by_cases hp : shiftConsEquiv M p ∈ S
        · rw [Set.indicator_of_mem (show p ∈ shiftConsEquiv M ⁻¹' S from hp),
            Set.indicator_of_mem hp]
          exact (stepChainDensity_succ ht M p.1 p.2).symm
        · rw [Set.indicator_of_notMem (show p ∉ shiftConsEquiv M ⁻¹' S from hp),
            Set.indicator_of_notMem hp]
      simp_rw [hInd]
      exact (shiftConsEquiv_preserving M).lintegral_comp_emb (shiftConsEquiv M).measurableEmbedding _
    have hComp : MeasurePreserving
        ((shiftConsEquiv M).prodCongr B.symm ∘ reg ∘
          (fun p : ℝ × (C(Time, ℝ) × C(Time, ℝ)) ↦ (scale * p.1, (p.2.1, bridgeSplit t M p.2.2))) ∘
          splitPinnedBridge u)
        bridgeLaw
        ((volume.withDensity (stepChainDensity t (M + 1))).prod
          (Measure.pi (fun _ : Fin (M + 2) ↦ bridgeLaw))) :=
      (hShift.prod hB).comp (hReg.comp (hStep1.comp hSplit))
    have hAe : bridgeSplit t (M + 1) =ᵐ[bridgeLaw]
        ((shiftConsEquiv M).prodCongr B.symm ∘ reg ∘
          (fun p : ℝ × (C(Time, ℝ) × C(Time, ℝ)) ↦ (scale * p.1, (p.2.1, bridgeSplit t M p.2.2))) ∘
          splitPinnedBridge u) := by
      filter_upwards [bridge_endpoints] with w hw
      rw [bridgeSplit_succ_eq ht.le M hw]
      apply Prod.ext
      · rfl
      · change Fin.cons (splitPinnedBridge u w).2.1 (bridgeSplit t M (splitPinnedBridge u w).2.2).2 =
          B.symm ((splitPinnedBridge u w).2.1, (bridgeSplit t M (splitPinnedBridge u w).2.2).2)
        simp only [B, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
          Fin.insertNth_zero, cast_eq]
    exact ⟨measurable_bridgeSplit t (M + 1), (Measure.map_congr hAe).trans hComp.map_eq⟩

private theorem swapZeroLast_preserving (m : ℕ) :
    MeasurePreserving
      (fun z : Fin (m + 1) → ℝ ↦ Fin.cons (-∑ i : Fin (m + 1), z i) (fun j : Fin m ↦ z j.succ))
      (volume : Measure (Fin (m + 1) → ℝ)) (volume : Measure (Fin (m + 1) → ℝ)) := by
  let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hA : MeasurePreserving A (volume : Measure (Fin (m + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
    simpa only [volume_pi] using measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0
  have hA' : MeasurePreserving A.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      (volume : Measure (Fin (m + 1) → ℝ)) := hA.symm A
  let S (p : ℝ × (Fin m → ℝ)) : ℝ × (Fin m → ℝ) := (-p.1 - ∑ j : Fin m, p.2 j, p.2)
  have hS : MeasurePreserving S
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
    have hSw := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin m → ℝ)))
    have hSk : MeasurePreserving
        (fun q : (Fin m → ℝ) × ℝ ↦ (q.1, -q.2 - ∑ j : Fin m, q.1 j))
        ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
        ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ)) := by
      change MeasurePreserving
        (fun q : (Fin m → ℝ) × ℝ ↦ (id q.1, -q.2 - ∑ j : Fin m, q.1 j))
        ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
        ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
      apply (MeasurePreserving.id (volume : Measure (Fin m → ℝ))).skew_product
        (g := fun (v : Fin m → ℝ) (x : ℝ) ↦ -x - ∑ j : Fin m, v j)
      · exact measurable_snd.neg.sub (Finset.measurable_fun_sum _ fun j _ ↦
          (measurable_pi_apply j).comp measurable_fst)
      · exact Filter.Eventually.of_forall fun v ↦
          ((measurePreserving_sub_right volume (∑ j : Fin m, v j)).comp
            (Measure.measurePreserving_neg volume)).map_eq
    exact (Measure.measurePreserving_swap.comp hSk).comp hSw
  have heq : (fun z : Fin (m + 1) → ℝ ↦
      Fin.cons (α := fun _ ↦ ℝ) (-∑ i : Fin (m + 1), z i) (fun j : Fin m ↦ z j.succ)) =
      A.symm ∘ S ∘ A := by
    funext z i
    change Fin.cons (α := fun _ : Fin (m + 1) ↦ ℝ) (-∑ k : Fin (m + 1), z k) (fun j : Fin m ↦ z j.succ) i =
      A.symm (S (A z)) i
    have hAz : A z = (z 0, fun j : Fin m ↦ z j.succ) := by
      apply Prod.ext
      · rfl
      · funext j
        simp [A]
        rfl
    have hA' : A.symm (S (A z)) =
        Fin.cons (α := fun _ ↦ ℝ) (-z 0 - ∑ j : Fin m, z j.succ) (fun j : Fin m ↦ z j.succ) := by
      rw [hAz]
      simp only [A, S, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
    rw [hA']
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero, Fin.sum_univ_succ]
      ring
    · simp only [Fin.cons_succ]
  rw [heq]
  exact (hA'.comp hS).comp hA

set_option maxHeartbeats 650000 in
/-- Any step of a multi-step bridge has the exact same increment marginal as the first step. -/
theorem bridgeStep_marginal_eq_zero {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) (j : Fin (M + 1)) :
    bridgeLaw.map (fun w ↦ (bridgeAllStepDisp t w j, bridgeStepPiece w j)) =
      (gaussianReal 0 (2 * t * ((M : ℝ) / ((M + 1 : ℕ) : ℝ))).toNNReal).prod bridgeLaw := by
  let vStep := (2 * t * ((M : ℝ) / ((M + 1 : ℕ) : ℝ))).toNNReal
  have hZero : bridgeLaw.map (fun w ↦ (bridgeAllStepDisp t w (0 : Fin (M + 1)),
      bridgeStepPiece w (0 : Fin (M + 1)))) =
      (gaussianReal 0 vStep).prod bridgeLaw := by
    cases M with
    | zero => exact (Nat.lt_irrefl 0 hM).elim
    | succ m =>
      let u := splitTime 1 ((m + 1 : ℕ) : ℝ) zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos m))
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hm2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have huVal : (u : ℝ) = 1 / ((m + 2 : ℕ) : ℝ) := by
        change (1 : ℝ) / (1 + ((m + 1 : ℕ) : ℝ)) = 1 / ((m + 2 : ℕ) : ℝ)
        push_cast; ring
      have hu0 : 0 < (u : ℝ) := by rw [huVal]; positivity
      have hu1 : (u : ℝ) < 1 := by
        rw [huVal, div_lt_one hm2]; exact_mod_cast (by omega : 1 < m + 2)
      let scale := Real.sqrt (2 * (((m + 2 : ℕ) : ℝ) * t))
      have hSplit := splitPinnedBridge_preserving u hu0 hu1
      have hScale : MeasurePreserving (fun y : ℝ ↦ scale * y)
          (gaussianReal 0 (((u : ℝ) * (1 - (u : ℝ))).toNNReal))
          (gaussianReal 0 vStep) := by
        have hLaw := gaussianReal_const_mul
          (HasLaw.id (μ := gaussianReal 0 (((u : ℝ) * (1 - (u : ℝ))).toNNReal))) scale
        have hv : (NNReal.mk (scale ^ 2) (sq_nonneg _)) * ((u : ℝ) * (1 - (u : ℝ))).toNNReal = vStep := by
          apply Subtype.ext
          change scale ^ 2 * (((u : ℝ) * (1 - (u : ℝ))).toNNReal : ℝ) = (vStep : ℝ)
          rw [Real.sq_sqrt (by positivity), Real.coe_toNNReal _ (mul_nonneg hu0.le (sub_nonneg.mpr hu1.le)),
            Real.coe_toNNReal _ (by positivity), huVal]
          field_simp [hm2.ne']
          push_cast; ring
        refine ⟨measurable_id.const_mul scale, ?_⟩
        have h := hLaw.map_eq
        simp only [id_eq, mul_zero, hv] at h
        exact h
      have hProj : MeasurePreserving
          (fun p : ℝ × (C(Time, ℝ) × C(Time, ℝ)) ↦ (scale * p.1, p.2.1))
          ((gaussianReal 0 (((u : ℝ) * (1 - (u : ℝ))).toNNReal)).prod (bridgeLaw.prod bridgeLaw))
          ((gaussianReal 0 vStep).prod bridgeLaw) :=
        hScale.prod measurePreserving_fst
      have hAe : (fun w ↦ (bridgeAllStepDisp t w (0 : Fin (m + 2)),
          bridgeStepPiece w (0 : Fin (m + 2)))) =ᵐ[bridgeLaw]
          (fun p : ℝ × (C(Time, ℝ) × C(Time, ℝ)) ↦ (scale * p.1, p.2.1)) ∘ splitPinnedBridge u := by
        filter_upwards [bridge_endpoints] with w hw
        have h := bridgeSplit_succ_eq ht.le m hw
        have h1 := congrFun (congrArg Prod.fst h) (0 : Fin (m + 1))
        have h2 := congrFun (congrArg Prod.snd h) (0 : Fin (m + 2))
        exact Prod.ext h1 h2
      rw [Measure.map_congr hAe]
      exact (hProj.comp hSplit).map_eq
  let μ := (volume.withDensity (stepChainDensity t M)).prod
    (Measure.pi (fun _ : Fin (M + 1) ↦ bridgeLaw))
  have hSplit := bridgeSplit_preserving ht M
  have hStep : ∀ k : Fin (M + 1),
      bridgeLaw.map (fun w ↦ (bridgeAllStepDisp t w k, bridgeStepPiece w k)) =
        μ.map (fun p ↦ (if h : k.val < M then p.1 ⟨k.val, h⟩ else -∑ i : Fin M, p.1 i, p.2 k)) := by
    intro k
    have hM' : Measurable (fun p : (Fin M → ℝ) × (Fin (M + 1) → C(Time, ℝ)) ↦
        (if h : k.val < M then p.1 ⟨k.val, h⟩ else -∑ i : Fin M, p.1 i, p.2 k)) := by
      refine Measurable.prodMk ?_ ((measurable_pi_apply k).comp measurable_snd)
      by_cases hk : k.val < M
      · simp only [dite_eq_left hk]
        exact (measurable_pi_apply (⟨k.val, hk⟩ : Fin M)).comp measurable_fst
      · simp only [dite_eq_right hk]
        exact (Finset.measurable_fun_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst).neg
    dsimp only [μ]
    rw [← hSplit.map_eq, Measure.map_map hM' (measurable_bridgeSplit t M)]
    apply Measure.map_congr
    filter_upwards [bridge_endpoints] with w hw
    apply Prod.ext
    · change bridgeAllStepDisp t w k = _
      by_cases hk : k.val < M
      · simp only [dite_eq_left hk, Function.comp_apply, bridgeSplit]
        rfl
      · have hlast : k = Fin.last M := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
        subst hlast
        simp only [dite_eq_right hk, Function.comp_apply, bridgeSplit]
        exact bridgeAllStepDisp_last_of_endpoints t M hw
    · rfl
  rw [hStep j, ← hZero, hStep 0]
  have hPerm : ∃ (φ : (Fin M → ℝ) → (Fin M → ℝ)),
      MeasurePreserving φ (volume.withDensity (stepChainDensity t M))
        (volume.withDensity (stepChainDensity t M)) ∧
      ∀ z, (if h : j.val < M then z ⟨j.val, h⟩ else -∑ i : Fin M, z i) = (φ z) ⟨0, hM⟩ := by
    by_cases hj : j.val < M
    · let σ := Equiv.swap (⟨0, hM⟩ : Fin M) ⟨j.val, hj⟩
      refine ⟨fun z ↦ z ∘ σ, ?_, fun z ↦ by simp [dite_eq_left hj, σ]⟩
      have hVol : MeasurePreserving (fun z : Fin M → ℝ ↦ z ∘ σ) volume volume := by
        have hP := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin M ↦ (volume : Measure ℝ)) σ.symm
        have hEq : (MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ ℝ) σ.symm : (Fin M → ℝ) → (Fin M → ℝ)) =
            fun z ↦ z ∘ σ := by
          funext z i
          simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [volume_pi, ← hEq]
        exact hP
      have hDen (z : Fin M → ℝ) : stepChainDensity t M (z ∘ σ) = stepChainDensity t M z := by
        unfold stepChainDensity
        congr 2
        · exact Equiv.prod_comp σ (fun i ↦ gaussianPDF 0 (2 * t).toNNReal (z i))
        · congr 2; exact Equiv.sum_comp σ z
      refine ⟨hVol.measurable, ?_⟩
      ext S hS
      rw [Measure.map_apply hVol.measurable hS, withDensity_apply _ (hVol.measurable hS),
        withDensity_apply _ hS, ← lintegral_indicator (hVol.measurable hS), ← lintegral_indicator hS]
      have hInd (z : Fin M → ℝ) :
          ((fun w : Fin M → ℝ ↦ w ∘ σ) ⁻¹' S).indicator (stepChainDensity t M) z =
            S.indicator (stepChainDensity t M) (z ∘ σ) := by
        by_cases hz : z ∘ σ ∈ S
        · rw [Set.indicator_of_mem (show z ∈ (fun w : Fin M → ℝ ↦ w ∘ σ) ⁻¹' S from hz),
            Set.indicator_of_mem hz, hDen]
        · rw [Set.indicator_of_notMem (show z ∉ (fun w : Fin M → ℝ ↦ w ∘ σ) ⁻¹' S from hz),
            Set.indicator_of_notMem hz]
      simp_rw [hInd]
      exact hVol.lintegral_comp ((measurable_stepChainDensity t M).indicator hS)
    · cases M with
      | zero => exact (Nat.lt_irrefl 0 hM).elim
      | succ m =>
        let φ (z : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
          Fin.cons (-∑ i : Fin (m + 1), z i) (fun r : Fin m ↦ z r.succ)
        refine ⟨φ, ?_, fun z ↦ by rw [dite_eq_right hj]; simp [φ]⟩
        have hVol : MeasurePreserving φ volume volume := swapZeroLast_preserving m
        have hDen (z : Fin (m + 1) → ℝ) : stepChainDensity t (m + 1) (φ z) = stepChainDensity t (m + 1) z := by
          unfold stepChainDensity
          have hSum : -(∑ i : Fin (m + 1), φ z i) = z 0 := by
            rw [Fin.sum_univ_succ]
            simp only [φ, Fin.cons_zero, Fin.cons_succ]
            rw [Fin.sum_univ_succ]
            ring
          rw [hSum, Fin.prod_univ_succ (f := fun i ↦ gaussianPDF 0 (2 * t).toNNReal (φ z i)),
            Fin.prod_univ_succ (f := fun i ↦ gaussianPDF 0 (2 * t).toNNReal (z i))]
          simp only [φ, Fin.cons_zero, Fin.cons_succ]
          congr 1
          ring
        refine ⟨hVol.measurable, ?_⟩
        ext S hS
        rw [Measure.map_apply hVol.measurable hS, withDensity_apply _ (hVol.measurable hS),
          withDensity_apply _ hS, ← lintegral_indicator (hVol.measurable hS), ← lintegral_indicator hS]
        have hInd (z : Fin (m + 1) → ℝ) :
            (φ ⁻¹' S).indicator (stepChainDensity t (m + 1)) z =
              S.indicator (stepChainDensity t (m + 1)) (φ z) := by
          by_cases hz : φ z ∈ S
          · rw [Set.indicator_of_mem (show z ∈ φ ⁻¹' S from hz), Set.indicator_of_mem hz, hDen]
          · rw [Set.indicator_of_notMem (show z ∉ φ ⁻¹' S from hz), Set.indicator_of_notMem hz]
        simp_rw [hInd]
        exact hVol.lintegral_comp ((measurable_stepChainDensity t (m + 1)).indicator hS)
  obtain ⟨φ, hφ, hφ_eq⟩ := hPerm
  let τ := Equiv.swap (0 : Fin (M + 1)) j
  have hτ : MeasurePreserving (fun q : Fin (M + 1) → C(Time, ℝ) ↦ q ∘ τ)
      (Measure.pi (fun _ : Fin (M + 1) ↦ bridgeLaw))
      (Measure.pi (fun _ : Fin (M + 1) ↦ bridgeLaw)) := by
    have hP := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (M + 1) ↦ bridgeLaw) τ.symm
    have hEq : (MeasurableEquiv.piCongrLeft (fun _ : Fin (M + 1) ↦ C(Time, ℝ)) τ.symm :
        (Fin (M + 1) → C(Time, ℝ)) → (Fin (M + 1) → C(Time, ℝ))) = fun q ↦ q ∘ τ := by
      funext q i
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [← hEq]
    exact hP
  have hProd : MeasurePreserving (Prod.map φ (fun q ↦ q ∘ τ)) μ μ := hφ.prod hτ
  let proj0 (p : (Fin M → ℝ) × (Fin (M + 1) → C(Time, ℝ))) : ℝ × C(Time, ℝ) :=
    (if h : (0 : Fin (M + 1)).val < M then p.1 ⟨0, h⟩ else -∑ i : Fin M, p.1 i, p.2 0)
  have hProj0M : Measurable proj0 := by
    refine Measurable.prodMk ?_ ((measurable_pi_apply 0).comp measurable_snd)
    have hEq : (fun p : (Fin M → ℝ) × (Fin (M + 1) → C(Time, ℝ)) ↦
        if h : (0 : Fin (M + 1)).val < M then p.1 ⟨0, h⟩ else -∑ i : Fin M, p.1 i) =
        fun p ↦ p.1 ⟨0, hM⟩ :=
      funext fun p ↦ dite_eq_left (by simpa only [Fin.val_zero] using hM)
    rw [hEq]
    exact (measurable_pi_apply (⟨0, hM⟩ : Fin M)).comp measurable_fst
  have hMap : (fun p : (Fin M → ℝ) × (Fin (M + 1) → C(Time, ℝ)) ↦
      (if h : j.val < M then p.1 ⟨j.val, h⟩ else -∑ i : Fin M, p.1 i, p.2 j)) =
      proj0 ∘ Prod.map φ (fun q ↦ q ∘ τ) := by
    funext p
    apply Prod.ext
    · change (if h : j.val < M then p.1 ⟨j.val, h⟩ else -∑ i : Fin M, p.1 i) =
        if h : (0 : Fin (M + 1)).val < M then φ p.1 ⟨0, h⟩ else -∑ i : Fin M, φ p.1 i
      conv_rhs => rw [dite_eq_left (by simpa only [Fin.val_zero] using hM)]
      exact hφ_eq p.1
    · change p.2 j = p.2 (τ 0)
      simp [τ]
  rw [hMap, ← Measure.map_map hProj0M hProd.measurable, hProd.map_eq]
  rfl

/-- The lifted 3D increment of a single step of duration `t` on a pinned bridge of
duration `n * t`. -/
def bridgeStepIncrement (t : ℝ) {n : ℕ} (j : Fin n) (β : OAI.HardSphere.Bridge.Noise) :
    HalfIncrementPath :=
  fun a ↦ ⟨fun s ↦ Real.sqrt (2 * ((n : ℝ) * t)) * (β a (meshTime j s) - β a (meshTime j 0)),
    continuous_const.mul (((β a).continuous.comp (meshTime_continuous j)).sub continuous_const)⟩

theorem measurable_bridgeStepIncrement (t : ℝ) {n : ℕ} (j : Fin n) :
    Measurable (bridgeStepIncrement t j) := by
  apply measurable_pi_iff.mpr
  intro a
  have hC : Continuous (fun w : C(Time, ℝ) ↦
      (⟨fun s ↦ Real.sqrt (2 * ((n : ℝ) * t)) * (w (meshTime j s) - w (meshTime j 0)),
        continuous_const.mul ((w.continuous.comp (meshTime_continuous j)).sub continuous_const)⟩ :
          C(Time, ℝ))) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : C(Time, ℝ) × Time ↦
      Real.sqrt (2 * ((n : ℝ) * t)) * (p.1 (meshTime j p.2) - p.1 (meshTime j 0)))
    have h1 : Continuous (fun p : C(Time, ℝ) × Time ↦ p.1 (meshTime j p.2)) :=
      continuous_fst.eval ((meshTime_continuous j).comp continuous_snd)
    have h0 : Continuous (fun p : C(Time, ℝ) × Time ↦ p.1 (meshTime j 0)) :=
      (continuous_eval_const (meshTime j 0)).comp continuous_fst
    exact continuous_const.mul (h1.sub h0)
  exact hC.measurable.comp (measurable_pi_apply a)

private theorem klDiv_gaussianReal_step_le {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) :
    klDiv (gaussianReal 0 (2 * t * ((M : ℝ) / ((M + 1 : ℕ) : ℝ))).toNNReal)
      (gaussianReal 0 (2 * t).toNNReal) ≤ ENNReal.ofReal (Real.log (Real.sqrt 2)) := by
  let v1 := (2 * t * ((M : ℝ) / ((M + 1 : ℕ) : ℝ))).toNNReal
  let v2 := (2 * t).toNNReal
  have hm : (0 : ℝ) < M := by positivity
  have hm1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hv1 : 0 < v1 := Real.toNNReal_pos.mpr (by positivity)
  have hv2 : 0 < v2 := Real.toNNReal_pos.mpr (by positivity)
  let μ := gaussianReal 0 v1
  let ν := gaussianReal 0 v2
  let r (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal
    (Real.sqrt (((M + 1 : ℕ) : ℝ) / (M : ℝ)) * Real.exp (-(x ^ 2) / (4 * (M : ℝ) * t)))
  have hrM : Measurable r := by unfold r; fun_prop
  have hDens : μ = ν.withDensity r := by
    have hEq (x : ℝ) : gaussianPDF 0 v1 x = gaussianPDF 0 v2 x * r x := by
      change ENNReal.ofReal (gaussianPDFReal 0 v1 x) =
        ENNReal.ofReal (gaussianPDFReal 0 v2 x) * r x
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
      congr 1
      have hv1' : (v1 : ℝ) = 2 * t * ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) :=
        Real.coe_toNNReal _ (by positivity)
      have hv2' : (v2 : ℝ) = 2 * t := Real.coe_toNNReal _ (by positivity)
      simp only [gaussianPDFReal, sub_zero, hv1', hv2']
      have hpre : (Real.sqrt (2 * Real.pi * (2 * t * ((M : ℝ) / ((M + 1 : ℕ) : ℝ)))))⁻¹ =
          (Real.sqrt (2 * Real.pi * (2 * t)))⁻¹ * Real.sqrt (((M + 1 : ℕ) : ℝ) / (M : ℝ)) := by
        rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hm.ne', hm1.ne', ht.ne', Real.pi_ne_zero]
      have hexp : -(x ^ 2) / (2 * (2 * t * ((M : ℝ) / ((M + 1 : ℕ) : ℝ)))) =
          -(x ^ 2) / (2 * (2 * t)) + -(x ^ 2) / (4 * (M : ℝ) * t) := by
        have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
        field_simp [hm.ne', hm1.ne', ht.ne']
        rw [hcast]; ring
      rw [hpre, hexp, Real.exp_add]
      ring
    ext S hS
    rw [show μ = volume.withDensity (gaussianPDF 0 v1) from gaussianReal_of_var_ne_zero 0 hv1.ne',
      show ν = volume.withDensity (gaussianPDF 0 v2) from gaussianReal_of_var_ne_zero 0 hv2.ne',
      withDensity_apply _ hS, withDensity_apply _ hS,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 v2) hrM hS]
    exact setLIntegral_congr_fun hS (fun x _ ↦ hEq x)
  have hAc : μ ≪ ν := hDens ▸ withDensity_absolutelyContinuous ν r
  have hrBound (x : ℝ) : r x ≤ ENNReal.ofReal (Real.sqrt 2) := by
    apply ENNReal.ofReal_le_ofReal
    have hle : ((M + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hm]
      have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      push_cast; linarith
    calc
      Real.sqrt (((M + 1 : ℕ) : ℝ) / (M : ℝ)) * Real.exp (-(x ^ 2) / (4 * (M : ℝ) * t))
        ≤ Real.sqrt (((M + 1 : ℕ) : ℝ) / (M : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)))
            (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 2 := by rw [mul_one]; exact Real.sqrt_le_sqrt hle
  have hRn : μ.rnDeriv ν =ᵐ[ν] r := by
    rw [hDens]
    exact Measure.rnDeriv_withDensity ν hrM
  have hLlr : ∀ᵐ x ∂μ, llr μ ν x ≤ Real.log (Real.sqrt 2) := by
    filter_upwards [hAc.ae_le hRn] with x hx
    unfold llr
    rw [hx]
    have hpos : 0 < (r x).toReal := by
      rw [ENNReal.toReal_ofReal (by positivity)]
      positivity
    exact Real.log_le_log hpos ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top).mpr (hrBound x) |>.trans_eq (ENNReal.toReal_ofReal (Real.sqrt_nonneg _)))
  simpa only [integral_const, probReal_univ, one_smul] using
    klDiv_le_of_llr_le hAc (integrable_const (Real.log (Real.sqrt 2))) hLlr

/-- Every step increment of a pinned bridge of at least two steps has relative
entropy at most `3 * log (sqrt 2)` against the free increment law. -/
theorem klDiv_bridgeStepIncrement_le {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M) (j : Fin (M + 1)) :
    klDiv (OAI.HardSphere.Bridge.law.map (bridgeStepIncrement t j)) (freeHalfIncrementLaw t) ≤
      ENNReal.ofReal (3 * Real.log (Real.sqrt 2)) := by
  let vStep := (2 * t * ((M : ℝ) / ((M + 1 : ℕ) : ℝ))).toNNReal
  let F (p : ℝ × C(Time, ℝ)) : C(Time, ℝ) := p.1 • linearPath + Real.sqrt (2 * t) • p.2
  have hF : Measurable F := by unfold F; fun_prop
  let g (w : C(Time, ℝ)) : C(Time, ℝ) :=
    ⟨fun s ↦ Real.sqrt (2 * (((M + 1 : ℕ) : ℝ) * t)) * (w (meshTime j s) - w (meshTime j 0)),
      continuous_const.mul ((w.continuous.comp (meshTime_continuous j)).sub continuous_const)⟩
  have hCoord : bridgeLaw.map g = ((gaussianReal 0 vStep).prod bridgeLaw).map F := by
    rw [← bridgeStep_marginal_eq_zero ht hM j,
      Measure.map_map hF ((measurable_bridgeAllStepDisp t j).prodMk (measurable_bridgeStepPiece j))]
    congr 1
    funext w
    ext s
    simpa only [g, Function.comp_apply, F, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, linearPath, ContinuousMap.coe_mk, mul_comm (bridgeAllStepDisp t w j)] using
      bridge_step_reconstruct ht.le w j s
  have hCoordFree : freeIncrementCoordinateLaw t =
      ((gaussianReal 0 (2 * t).toNNReal).prod bridgeLaw).map F := by
    let s := Real.sqrt (2 * t)
    have hM' : MeasurePreserving (fun z : ℝ ↦ s * z) (gaussianReal 0 1) (gaussianReal 0 (2 * t).toNNReal) := by
      have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) s
      have hvar : (NNReal.mk (s ^ 2) (sq_nonneg _)) = (2 * t).toNNReal := by
        apply Subtype.ext
        change (Real.sqrt (2 * t)) ^ 2 = ((2 * t).toNNReal : ℝ)
        exact (Real.sq_sqrt (by positivity)).trans (Real.coe_toNNReal _ (by positivity)).symm
      refine ⟨by fun_prop, ?_⟩
      have hh := h.map_eq
      simp only [id_eq, mul_zero, mul_one, hvar] at hh
      exact hh
    have hU := hM'.prod (MeasurePreserving.id bridgeLaw)
    have hG : Measurable (fun p : ℝ × C(Time, ℝ) ↦ p.1 • linearPath + p.2) := by fun_prop
    have hS : Measurable (fun ω : C(Time, ℝ) ↦ s • ω) := by fun_prop
    have he : (fun ω : C(Time, ℝ) ↦ s • ω) ∘ (fun p : ℝ × C(Time, ℝ) ↦ p.1 • linearPath + p.2) =
        F ∘ Prod.map (fun z ↦ s * z) id := by
      funext p
      change s • (p.1 • linearPath + p.2) = (s * p.1) • linearPath + s • p.2
      rw [smul_add, smul_smul]
    change wiener.map (fun ω ↦ s • ω) = _
    rw [wiener_disintegration, Measure.map_map hS hG, he, ← Measure.map_map hF hU.measurable, hU.map_eq]
  have hKLCoord :
      klDiv (((gaussianReal 0 vStep).prod bridgeLaw).map F) (freeIncrementCoordinateLaw t) ≤
        ENNReal.ofReal (Real.log (Real.sqrt 2)) := by
    rw [hCoordFree]
    refine (klDiv_map_le _ _ hF).trans ?_
    refine (klDiv_prod_le_add _ _ _ _).trans ?_
    rw [klDiv_self, add_zero]
    exact klDiv_gaussianReal_step_le ht hM
  have hg : Measurable g := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : C(Time, ℝ) × Time ↦
      Real.sqrt (2 * (((M + 1 : ℕ) : ℝ) * t)) * (p.1 (meshTime j p.2) - p.1 (meshTime j 0)))
    have h1 : Continuous (fun p : C(Time, ℝ) × Time ↦ p.1 (meshTime j p.2)) :=
      continuous_fst.eval ((meshTime_continuous j).comp continuous_snd)
    have h0 : Continuous (fun p : C(Time, ℝ) × Time ↦ p.1 (meshTime j 0)) :=
      (continuous_eval_const (meshTime j 0)).comp continuous_fst
    exact continuous_const.mul (h1.sub h0)
  have hPi : OAI.HardSphere.Bridge.law.map (bridgeStepIncrement t j) =
      Measure.pi (fun _ : Fin 3 ↦ ((gaussianReal 0 vStep).prod bridgeLaw).map F) := by
    unfold OAI.HardSphere.Bridge.law bridgeStepIncrement
    change (Measure.pi (fun _ : Fin 3 ↦ bridgeLaw)).map (fun β a ↦ g (β a)) = _
    rw [Measure.pi_map_pi (fun _ ↦ hg.aemeasurable)]
    simp only [hCoord]
  rw [hPi, freeHalfIncrementLaw]
  let α := ((gaussianReal 0 vStep).prod bridgeLaw).map F
  let β := freeIncrementCoordinateLaw t
  let _ : IsProbabilityMeasure α :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hKLProd :
      klDiv (Measure.pi (fun _ : Fin 3 ↦ α)) (Measure.pi (fun _ : Fin 3 ↦ β)) ≤
      (3 : ℝ≥0∞) * klDiv α β := by
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ C(Time, ℝ)) 0
    let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ C(Time, ℝ)) 0
    let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ C(Time, ℝ)) 0
    have h3 : klDiv (Measure.pi fun _ : Fin 3 ↦ α) (Measure.pi fun _ : Fin 3 ↦ β) ≤
        klDiv (α.prod (Measure.pi fun _ : Fin 2 ↦ α)) (β.prod (Measure.pi fun _ : Fin 2 ↦ β)) := by
      have hA := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ α) 0).symm e0
      have hB := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ β) 0).symm e0
      rw [← hA.map_eq, ← hB.map_eq]
      exact klDiv_map_le _ _ e0.symm.measurable
    have h2 : klDiv (Measure.pi fun _ : Fin 2 ↦ α) (Measure.pi fun _ : Fin 2 ↦ β) ≤
        klDiv (α.prod (Measure.pi fun _ : Fin 1 ↦ α)) (β.prod (Measure.pi fun _ : Fin 1 ↦ β)) := by
      have hA := (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ α) 0).symm e1
      have hB := (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ β) 0).symm e1
      rw [← hA.map_eq, ← hB.map_eq]
      exact klDiv_map_le _ _ e1.symm.measurable
    have h1 : klDiv (Measure.pi fun _ : Fin 1 ↦ α) (Measure.pi fun _ : Fin 1 ↦ β) ≤ klDiv α β := by
      have hA := (measurePreserving_piFinSuccAbove (fun _ : Fin 1 ↦ α) 0).symm e2
      have hB := (measurePreserving_piFinSuccAbove (fun _ : Fin 1 ↦ β) 0).symm e2
      rw [← hA.map_eq, ← hB.map_eq]
      refine (klDiv_map_le _ _ e2.symm.measurable).trans ?_
      refine (klDiv_prod_le_add _ _ _ _).trans ?_
      have h0 : Measure.pi (fun _ : Fin 0 ↦ α) = Measure.pi (fun _ : Fin 0 ↦ β) := by
        rw [Measure.pi_of_empty, Measure.pi_of_empty]
      rw [h0, klDiv_self, add_zero]
    calc
      klDiv (Measure.pi fun _ : Fin 3 ↦ α) (Measure.pi fun _ : Fin 3 ↦ β)
        ≤ klDiv α β + klDiv (Measure.pi fun _ : Fin 2 ↦ α) (Measure.pi fun _ : Fin 2 ↦ β) :=
          h3.trans (klDiv_prod_le_add _ _ _ _)
      _ ≤ klDiv α β + (klDiv α β + klDiv (Measure.pi fun _ : Fin 1 ↦ α) (Measure.pi fun _ : Fin 1 ↦ β)) :=
          add_le_add le_rfl (h2.trans (klDiv_prod_le_add _ _ _ _))
      _ ≤ klDiv α β + (klDiv α β + klDiv α β) :=
          add_le_add le_rfl (add_le_add le_rfl h1)
      _ = (3 : ℝ≥0∞) * klDiv α β := by ring
  calc
    klDiv (Measure.pi fun _ : Fin 3 ↦ α) (Measure.pi fun _ : Fin 3 ↦ β)
      ≤ (3 : ℝ≥0∞) * klDiv α β := hKLProd
    _ ≤ (3 : ℝ≥0∞) * ENNReal.ofReal (Real.log (Real.sqrt 2)) :=
        mul_le_mul_of_nonneg_left hKLCoord zero_le
    _ = ENNReal.ofReal (3 * Real.log (Real.sqrt 2)) := by
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) from by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]

/-- The reversed step increment has the same entropy bound. -/
theorem klDiv_reverse_bridgeStepIncrement_le {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 0 < M)
    (j : Fin (M + 1)) :
    klDiv (OAI.HardSphere.Bridge.law.map (fun β ↦ reverseHalfIncrement (bridgeStepIncrement t j β)))
      (freeHalfIncrementLaw t) ≤ ENNReal.ofReal (3 * Real.log (Real.sqrt 2)) := by
  have hR := measurePreserving_reverseHalfIncrement t
  change klDiv (OAI.HardSphere.Bridge.law.map (reverseHalfIncrement ∘ bridgeStepIncrement t j)) _ ≤ _
  rw [← Measure.map_map hR.measurable (measurable_bridgeStepIncrement t j)]
  calc
    _ ≤ klDiv (OAI.HardSphere.Bridge.law.map (bridgeStepIncrement t j)) (freeHalfIncrementLaw t) := by
      have h := klDiv_map_le (OAI.HardSphere.Bridge.law.map (bridgeStepIncrement t j))
        (freeHalfIncrementLaw t) hR.measurable
      rwa [hR.map_eq] at h
    _ ≤ _ := klDiv_bridgeStepIncrement_le ht hM j

end
end BoseEinstein
