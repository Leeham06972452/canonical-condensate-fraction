import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Short-cycle counts in terminal cubes

The ordered pairs of counted vertices split according to whether the two
vertices belong to a common cycle. The contribution from one cycle is
controlled by the cutoff on its number of vertices.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-- The ordered count of pairs of vertices assigned to different cycles. -/
def terminalDistinctCyclePairs {Γ : Type*} [DecidableEq Γ]
    (s : Finset Γ) (count : Γ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, count i * count j

/-- The same-cycle contribution includes the diagonal, and each of its first
vertices has at most `cutoff` choices for the second vertex. -/
theorem terminalShortCycleCount_sq_le {Γ : Type*} [DecidableEq Γ]
    (s : Finset Γ) (count : Γ → ℝ) (cutoff : ℝ)
    (hnonneg : ∀ i ∈ s, 0 ≤ count i) (hcutoff : ∀ i ∈ s, count i ≤ cutoff) :
    (∑ i ∈ s, count i) ^ 2 ≤
      terminalDistinctCyclePairs s count + cutoff * (∑ i ∈ s, count i) := by
  have hsplit (i : Γ) (hi : i ∈ s) :
      (∑ j ∈ s, count i * count j) =
        (∑ j ∈ s.erase i, count i * count j) + count i ^ 2 := by
    rw [pow_two, Finset.sum_erase_add _ _ hi]
  rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = terminalDistinctCyclePairs s count + ∑ i ∈ s, count i ^ 2 := by
      simp only [terminalDistinctCyclePairs, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi ↦ by rw [Finset.mul_sum]; exact hsplit i hi)
    _ ≤ _ := by
      apply add_le_add_right
      exact Finset.sum_le_sum (fun i hi ↦ by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hcutoff i hi) (hnonneg i hi))

/-- Convert a first moment and a two-distinct-cycle upper bound into a
centered second-moment bound for the normalized short-cycle count. -/
theorem terminalShortCycleMass_centeredSecondMoment_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (count distinct : Ω → ℝ) {cubeVol cutoff activity thermal : ℝ} (hvol : 0 < cubeVol)
    (hcount : Integrable count μ) (hcountSq : Integrable (fun ω ↦ count ω ^ 2) μ)
    (hdistinct : Integrable distinct μ)
    (hpoint : ∀ ω, count ω ^ 2 ≤ distinct ω + cutoff * count ω)
    (htwo : (∫ ω, distinct ω ∂μ) ≤ cubeVol ^ 2 * activity ^ 2) :
    (∫ ω, (count ω / cubeVol - thermal) ^ 2 ∂μ) ≤
      activity ^ 2 + (cutoff / cubeVol) * ((∫ ω, count ω ∂μ) / cubeVol) -
        2 * thermal * ((∫ ω, count ω ∂μ) / cubeVol) + thermal ^ 2 := by
  have hraw := (integral_mono hcountSq
    (hdistinct.add (hcount.const_mul cutoff)) hpoint).trans_eq
    (integral_add hdistinct (hcount.const_mul cutoff))
  rw [integral_const_mul] at hraw
  have hbound : (∫ ω, count ω ^ 2 ∂μ) ≤ cubeVol ^ 2 * activity ^ 2 +
      cutoff * (∫ ω, count ω ∂μ) := hraw.trans (add_le_add_left htwo _)
  have hsquare : (∫ ω, (count ω / cubeVol - thermal) ^ 2 ∂μ) =
      (∫ ω, count ω ^ 2 ∂μ) / cubeVol ^ 2 -
        2 * thermal * ((∫ ω, count ω ∂μ) / cubeVol) + thermal ^ 2 := by
    have heq (ω : Ω) : (count ω / cubeVol - thermal) ^ 2 =
        count ω ^ 2 / cubeVol ^ 2 - (2 * thermal) * (count ω / cubeVol) + thermal ^ 2 := by
      ring
    simp_rw [heq]
    have hA := hcountSq.div_const (cubeVol ^ 2)
    have hB := (hcount.div_const cubeVol).const_mul (2 * thermal)
    have hAdd := integral_add (hA.sub hB) (integrable_const (thermal ^ 2) (μ := μ))
    have hSub := integral_sub hA hB
    simp only [Pi.sub_apply] at hAdd hSub
    rw [hAdd, hSub, integral_const_mul, integral_div, integral_div,
      integral_const, probReal_univ, one_smul]
  rw [hsquare]
  have hdiv := (div_le_div_iff_of_pos_right (pow_pos hvol 2)).mpr hbound
  calc
    _ ≤ (cubeVol ^ 2 * activity ^ 2 + cutoff * (∫ ω, count ω ∂μ)) / cubeVol ^ 2 -
          2 * thermal * ((∫ ω, count ω ∂μ) / cubeVol) + thermal ^ 2 := by gcongr
    _ = _ := by field_simp

private theorem integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, |f ω| ∂μ) ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  let m := ∫ ω, |f ω| ∂μ
  have hm : 0 ≤ m := integral_nonneg (fun ω ↦ abs_nonneg (f ω))
  have hnorm : Integrable (fun ω ↦ |f ω|) μ := by simpa only [Real.norm_eq_abs] using hf.norm
  have hsq : 0 ≤ (∫ ω, (|f ω| - m) ^ 2 ∂μ) :=
    integral_nonneg (fun ω ↦ sq_nonneg _)
  have hexpand (ω : Ω) : (|f ω| - m) ^ 2 = f ω ^ 2 - (2 * m) * |f ω| + m ^ 2 := by
    rw [sub_sq, sq_abs]
    ring
  simp_rw [hexpand] at hsq
  have hB := hnorm.const_mul (2 * m)
  have hAdd := integral_add (hf2.sub hB) (integrable_const (m ^ 2) (μ := μ))
  have hSub := integral_sub hf2 hB
  simp only [Pi.sub_apply] at hAdd hSub
  rw [hAdd, hSub, integral_const_mul, integral_const, probReal_univ, one_smul] at hsq
  have hvar : m ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) := by change 0 ≤ _ - 2 * m * m + m ^ 2 at hsq; linarith
  exact (Real.le_sqrt hm (hvar.trans' (sq_nonneg m))).2 hvar

/-- Fixed-cutoff lower comparisons identify the first moment of the growing
short-cycle count whenever the removed-cycle upper bound has the same limit. -/
theorem tendsto_terminalShortCycleMass_firstMoment
    {ι : Type*} (l : Filter ι) (mean activity : ι → ℝ) (fixed : ℕ → ι → ℝ)
    (partialDensity : ℕ → ℝ) (thermal : ℝ)
    (hfixed : ∀ K, Tendsto (fixed K) l (𝓝 (partialDensity K)))
    (hpartial : Tendsto partialDensity atTop (𝓝 thermal))
    (hlower : ∀ K, ∀ᶠ i in l, fixed K i ≤ mean i)
    (hupper : ∀ᶠ i in l, mean i ≤ activity i)
    (hactivity : Tendsto activity l (𝓝 thermal)) :
    Tendsto mean l (𝓝 thermal) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hK : ∀ᶠ K in atTop, a < partialDensity K := hpartial.eventually (eventually_gt_nhds ha)
    obtain ⟨K, hK⟩ := eventually_atTop.1 hK
    exact ((hfixed K).eventually (eventually_gt_nhds (hK K le_rfl))).mp
      ((hlower K).mono (fun _ hlo hlt ↦ hlt.trans_le hlo))
  · intro a ha
    exact (hactivity.eventually (eventually_lt_nhds ha)).mp
      (hupper.mono (fun _ hle hlt ↦ hle.trans_lt hlt))

/-- First-moment convergence, the two-cycle activity bound, and a vanishing
ratio of cutoff to cube volume imply convergence in `L¹`. The law and the
space of configurations may vary with the scale. -/
theorem tendsto_terminalShortCycleMass_L1
    {ι : Type*} (l : Filter ι) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (count distinct : ∀ i, Ω i → ℝ) (cubeVol cutoff activity : ι → ℝ) (thermal : ℝ)
    (hvol : ∀ i, 0 < cubeVol i)
    (hcount : ∀ i, Integrable (count i) (μ i))
    (hcountSq : ∀ i, Integrable (fun ω ↦ count i ω ^ 2) (μ i))
    (hdistinct : ∀ i, Integrable (distinct i) (μ i))
    (hpoint : ∀ i ω, count i ω ^ 2 ≤ distinct i ω + cutoff i * count i ω)
    (htwo : ∀ i, (∫ ω, distinct i ω ∂μ i) ≤ cubeVol i ^ 2 * activity i ^ 2)
    (hmean : Tendsto (fun i ↦ (∫ ω, count i ω ∂μ i) / cubeVol i) l (𝓝 thermal))
    (hactivity : Tendsto activity l (𝓝 thermal))
    (hcutoff : Tendsto (fun i ↦ cutoff i / cubeVol i) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ ω, |count i ω / cubeVol i - thermal| ∂μ i) l (𝓝 0) := by
  let sqError i := ∫ ω, (count i ω / cubeVol i - thermal) ^ 2 ∂μ i
  have hupper := (((hactivity.pow 2).add (hcutoff.mul hmean)).sub
    ((tendsto_const_nhds (x := 2 * thermal)).mul hmean)).add
      (tendsto_const_nhds (x := thermal ^ 2))
  have hzero : thermal ^ 2 + 0 * thermal - 2 * thermal * thermal + thermal ^ 2 = 0 := by ring
  rw [hzero] at hupper
  have hsq : Tendsto sqError l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun i ↦ integral_nonneg (fun ω ↦ sq_nonneg _))
      (fun i ↦ terminalShortCycleMass_centeredSecondMoment_le (μ i) (count i) (distinct i)
        (hvol i) (hcount i) (hcountSq i) (hdistinct i) (hpoint i) (htwo i))
  have hsqrt : Tendsto (fun i ↦ Real.sqrt (sqError i)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
    (fun i ↦ integral_nonneg (fun ω ↦ abs_nonneg _)) ?_
  intro i
  have hfun : Integrable (fun ω ↦ count i ω / cubeVol i - thermal) (μ i) :=
    (hcount i).div_const _ |>.sub (integrable_const _)
  have hfun2 : Integrable (fun ω ↦ (count i ω / cubeVol i - thermal) ^ 2) (μ i) := by
    have heq (ω : Ω i) : (count i ω / cubeVol i - thermal) ^ 2 =
        count i ω ^ 2 / cubeVol i ^ 2 - (2 * thermal) * (count i ω / cubeVol i) + thermal ^ 2 := by
      ring
    simp_rw [heq]
    exact (((hcountSq i).div_const _).sub (((hcount i).div_const _).const_mul _)).add
      (integrable_const _)
  exact integral_abs_le_sqrt_integral_sq (μ i) _ hfun hfun2

end
end BoseEinstein
