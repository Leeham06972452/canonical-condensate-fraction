import BoseEinstein.CoincidenceMoment

/-!
# Second moment of an averaged deletion likelihood

For a fixed environment and deleted label, accepted draws form a finite
weighted family. Its likelihood is centered at the total weight of that family.
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The likelihood of the mixture of accepted draws. The weights are the
original draw weights, restricted to the accepted family. -/
def averagedDeletionLikelihood (s : Finset D) (w : D → ℝ) (R : D → Ω → ℝ)
    (x : Ω) : ℝ :=
  ∑ d ∈ s, w d * R d x

/-- A normalized conditional selection of labels preserves mean one
for a fixed path. -/
theorem averagedDeletionLikelihood_mean_one (s : Finset D) (w : D → ℝ) (R : D → Ω → ℝ)
    (hSum : ∑ d ∈ s, w d = 1)
    (hInt : ∀ d ∈ s, Integrable (R d) μ)
    (hMean : ∀ d ∈ s, ∫ x, R d x ∂μ = 1) :
    (∫ x, averagedDeletionLikelihood s w R x ∂μ) = 1 := by
  simp only [averagedDeletionLikelihood]
  rw [integral_finsetSum _ (fun d hd ↦ (hInt d hd).const_mul _)]
  simp_rw [integral_const_mul]
  rw [← hSum]
  exact Finset.sum_congr rfl (fun d hd ↦ by rw [hMean d hd, mul_one])

/-- Taking two means over label choices and then forming the likelihood
overlap is equivalent to averaging the overlaps under independent choices. -/
theorem integral_averagedDeletionLikelihood_mul_eq {E : Type*}
    (s : Finset D) (w : D → ℝ) (R : D → Ω → ℝ)
    (t : Finset E) (v : E → ℝ) (T : E → Ω → ℝ)
    (hPair : ∀ d ∈ s, ∀ e ∈ t, Integrable (fun x ↦ R d x * T e x) μ) :
    (∫ x, averagedDeletionLikelihood s w R x * averagedDeletionLikelihood t v T x ∂μ) =
      ∑ d ∈ s, ∑ e ∈ t, (w d * v e) * ∫ x, R d x * T e x ∂μ := by
  have hExpand (x : Ω) :
      averagedDeletionLikelihood s w R x * averagedDeletionLikelihood t v T x =
        ∑ d ∈ s, ∑ e ∈ t, (w d * v e) * (R d x * T e x) := by
    unfold averagedDeletionLikelihood
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ ↦ by ring)
  have hTerm (d : D) (hd : d ∈ s) (e : E) (he : e ∈ t) :
      Integrable (fun x ↦ (w d * v e) * (R d x * T e x)) μ :=
    (hPair d hd e he).const_mul _
  simp_rw [hExpand]
  rw [integral_finsetSum _ (fun d hd ↦ integrable_finsetSum _ (hTerm d hd))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [integral_finsetSum _ (hTerm d hd)]
  simp only [integral_const_mul]

private theorem integral_centered_mul [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ)
    (hmf : ∫ x, f x ∂μ = 1) (hmg : ∫ x, g x ∂μ = 1) :
    (∫ x, (f x - 1) * (g x - 1) ∂μ) = (∫ x, f x * g x ∂μ) - 1 := by
  have hExpand :
      (fun x ↦ (f x - 1) * (g x - 1)) = (fun x ↦ (f x * g x - f x) - g x + 1) := by
    funext x
    ring
  have hSub : Integrable (fun x ↦ f x * g x - f x) μ := hfg.sub hf
  have hSub' : Integrable (fun x ↦ f x * g x - f x - g x) μ := hSub.sub hg
  rw [hExpand, integral_add hSub' (integrable_const (1 : ℝ)),
    integral_sub hSub hg, integral_sub hfg hf, hmf, hmg]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- The centered second moment is the average of the pairwise likelihood
overlaps minus one. The two sums represent independent draws sharing the
fixed deleted label. -/
theorem averagedDeletionLikelihood_secondMoment_eq [IsProbabilityMeasure μ]
    (s : Finset D) (w : D → ℝ) (R : D → Ω → ℝ)
    (hInt : ∀ d ∈ s, Integrable (R d) μ)
    (hMean : ∀ d ∈ s, ∫ x, R d x ∂μ = 1)
    (hPair : ∀ d ∈ s, ∀ e ∈ s, Integrable (fun x ↦ R d x * R e x) μ) :
    (∫ x, (averagedDeletionLikelihood s w R x - ∑ d ∈ s, w d) ^ 2 ∂μ) =
      ∑ d ∈ s, ∑ e ∈ s, (w d * w e) * ((∫ x, R d x * R e x ∂μ) - 1) := by
  have hCenter (x : Ω) :
      averagedDeletionLikelihood s w R x - ∑ d ∈ s, w d =
        ∑ d ∈ s, w d * (R d x - 1) := by
    rw [averagedDeletionLikelihood, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun d _ ↦ by ring)
  have hExpand (x : Ω) :
      (averagedDeletionLikelihood s w R x - ∑ d ∈ s, w d) ^ 2 =
        ∑ d ∈ s, ∑ e ∈ s, (w d * w e) * ((R d x - 1) * (R e x - 1)) := by
    rw [hCenter, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ ↦ by ring)
  have hCross (d : D) (hd : d ∈ s) (e : D) (he : e ∈ s) :
      Integrable (fun x ↦ (R d x - 1) * (R e x - 1)) μ := by
    convert (((hPair d hd e he).sub (hInt d hd)).sub (hInt e he)).add
      (integrable_const (1 : ℝ)) using 1
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hTerm (d : D) (hd : d ∈ s) (e : D) (he : e ∈ s) :
      Integrable (fun x ↦ (w d * w e) * ((R d x - 1) * (R e x - 1))) μ :=
    (hCross d hd e he).const_mul _
  simp_rw [hExpand]
  rw [integral_finsetSum _ (fun d hd ↦ integrable_finsetSum _ (hTerm d hd))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [integral_finsetSum _ (hTerm d hd)]
  apply Finset.sum_congr rfl
  intro e he
  rw [integral_const_mul, integral_centered_mul (hInt d hd) (hInt e he)
    (hPair d hd e he) (hMean d hd) (hMean e he)]

/-- A pairwise exponential bound transfers to the centered mixture. -/
theorem averagedDeletionLikelihood_secondMoment_le [IsProbabilityMeasure μ]
    (s : Finset D) (w : D → ℝ) (R : D → Ω → ℝ)
    (hWeight : ∀ d ∈ s, 0 ≤ w d)
    (hInt : ∀ d ∈ s, Integrable (R d) μ)
    (hMean : ∀ d ∈ s, ∫ x, R d x ∂μ = 1)
    (hPair : ∀ d ∈ s, ∀ e ∈ s, Integrable (fun x ↦ R d x * R e x) μ)
    (I : D → D → ℝ) {z : ℝ}
    (hOverlap : ∀ d ∈ s, ∀ e ∈ s, (∫ x, R d x * R e x ∂μ) ≤ Real.exp (z * I d e)) :
    (∫ x, (averagedDeletionLikelihood s w R x - ∑ d ∈ s, w d) ^ 2 ∂μ) ≤
      ∑ d ∈ s, ∑ e ∈ s, (w d * w e) * (Real.exp (z * I d e) - 1) := by
  rw [averagedDeletionLikelihood_secondMoment_eq s w R hInt hMean hPair]
  exact Finset.sum_le_sum (fun d hd ↦ Finset.sum_le_sum (fun e he ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hOverlap d hd e he) 1)
      (mul_nonneg (hWeight d hd) (hWeight e he))))

/-- The uniform exponential moment for path encounters gives the total
mass error for the averaged change of measure. -/
theorem averagedDeletionLikelihood_massError_le [IsProbabilityMeasure μ]
    (s : Finset D) (w : D → ℝ) (R : D → Ω → ℝ)
    (hWeight : ∀ d ∈ s, 0 ≤ w d)
    (hInt : ∀ d ∈ s, Integrable (R d) μ)
    (hMean : ∀ d ∈ s, ∫ x, R d x ∂μ = 1)
    (hPair : ∀ d ∈ s, ∀ e ∈ s, Integrable (fun x ↦ R d x * R e x) μ)
    (I : D → D → ℝ) {z κ C : ℝ} (hκ : 0 < κ) (hz₀ : 0 ≤ z) (hzκ : z ≤ κ)
    (hOverlap : ∀ d ∈ s, ∀ e ∈ s, (∫ x, R d x * R e x ∂μ) ≤ Real.exp (z * I d e))
    (hMoment : (∑ d ∈ s, ∑ e ∈ s, (w d * w e) * (Real.exp (κ * I d e) - 1)) ≤ C) :
    (∫ x, |averagedDeletionLikelihood s w R x - ∑ d ∈ s, w d| ∂μ) ≤
      Real.sqrt ((z / κ) * C) := by
  have hSquare : MemLp (averagedDeletionLikelihood s w R) 2 μ := by
    unfold averagedDeletionLikelihood
    apply memLp_finsetSum
    intro d hd
    apply MemLp.const_mul
    apply (memLp_two_iff_integrable_sq (hInt d hd).aestronglyMeasurable).mpr
    simpa only [pow_two] using hPair d hd d hd
  have hL2 : MemLp (fun x ↦ averagedDeletionLikelihood s w R x - ∑ d ∈ s, w d) 2 μ :=
    hSquare.sub (memLp_const _)
  apply (integral_abs_le_sqrt_secondMoment hL2).trans
  apply Real.sqrt_le_sqrt
  apply (averagedDeletionLikelihood_secondMoment_le s w R hWeight hInt hMean hPair I hOverlap).trans
  calc
    _ ≤ ∑ d ∈ s, ∑ e ∈ s, (w d * w e) * ((z / κ) * (Real.exp (κ * I d e) - 1)) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      exact mul_le_mul_of_nonneg_left (exp_mul_sub_one_le_scaled hκ hz₀ hzκ (I d e))
        (mul_nonneg (hWeight d hd) (hWeight e he))
    _ = (z / κ) * ∑ d ∈ s, ∑ e ∈ s, (w d * w e) * (Real.exp (κ * I d e) - 1) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_congr rfl (fun e _ ↦ by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left hMoment (div_nonneg hz₀ hκ.le)

/-- Averaging over the label choices turns the correlation penalty for
coincident labels into a penalty per site encounter. The overlap parameter
`I` is fixed when drawing labels for the two fixed paths. -/
theorem labelAveragedDeletionOverlap_le {L J : Type*} [MeasurableSpace L]
    {ν : Measure L} [IsProbabilityMeasure ν]
    (s : Finset J) (A : J → Set L) (hA : ∀ j, MeasurableSet (A j))
    {q G c : ℝ} (hq : 0 ≤ q) (hG : 1 ≤ G) {I : ℕ} (hCard : s.card ≤ I)
    (hJoint : ∀ t ⊆ s, ν.real (⋂ j ∈ t, A j) ≤ q ^ t.card)
    {C : L → ℝ} (hC : Integrable C ν)
    (hCount : AEStronglyMeasurable (fun x ↦ G ^ coincidenceCount s A x) ν)
    (hBound : ∀ᵐ x ∂ν, C x ≤ Real.exp (c * I) * G ^ coincidenceCount s A x) :
    (∫ x, C x ∂ν) ≤ Real.exp ((c + q * (G - 1)) * I) := by
  classical
  have hNonneg : 0 ≤ G := zero_le_one.trans hG
  have hPower : Integrable (fun x ↦ G ^ coincidenceCount s A x) ν := by
    refine (integrable_const (G ^ s.card)).mono' hCount ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (pow_nonneg hNonneg _)]
    apply pow_le_pow_right₀ hG
    exact Finset.card_filter_le _ _
  calc
    _ ≤ ∫ x, Real.exp (c * I) * G ^ coincidenceCount s A x ∂ν :=
      integral_mono_ae hC (hPower.const_mul _) hBound
    _ = Real.exp (c * I) * ∫ x, G ^ coincidenceCount s A x ∂ν :=
      integral_const_mul _ _
    _ ≤ Real.exp (c * I) * Real.exp (q * (G - 1) * (s.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (integral_pow_coincidenceCount_le s A hA hq hG hJoint)
        (Real.exp_pos _).le
    _ ≤ Real.exp (c * I) * Real.exp (q * (G - 1) * I) := by
      have hCard' : (s.card : ℝ) ≤ I := by exact_mod_cast hCard
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCard'
          (mul_nonneg hq (sub_nonneg.mpr hG)))) (Real.exp_pos _).le
    _ = Real.exp ((c + q * (G - 1)) * I) := by rw [add_mul, Real.exp_add]

end
end BoseEinstein
