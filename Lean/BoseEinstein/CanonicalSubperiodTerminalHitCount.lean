import BoseEinstein.CanonicalSubperiodTerminalPhysicalSampler

/-! # Joint and conditional counts in a physical terminal cube -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)

local notation "Pos" => Torus b.side
local notation "E[" c "]" => CanonicalSubperiodPairCellFibre b j c

/-- The physical hits of one cube by compact pairs based at its home site. -/
def canonicalSubperiodPairCellHitCount {m : ℕ} (hm : 0 < m) (c : CanonicalSubperiodPairCellCode b j m)
    (site : Child m) (Q : Set Pos) (p : E[c] × (c.1 → Pos)) : ℝ :=
  ∑ a : c.1, if torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j p.1.1 a.val 0) = site ∧
    p.2 a ∈ Q then 1 else 0

local notation "hits" => canonicalSubperiodPairCellHitCount b j

theorem measurable_canonicalSubperiodPairCellHitCount {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (site : Child m) {Q : Set Pos} (hQ : MeasurableSet Q) :
    Measurable (hits hm c site Q) := by
  refine Finset.measurable_sum _ fun a _ ↦ ?_
  have hHome : Measurable fun p : E[c] × (c.1 → Pos) ↦
      torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j p.1.1 a.val 0) :=
    (measurable_torusRouteHome b.side hm).comp
      ((measurable_canonicalSubperiodPhysicalPairAnchor b j a.val 0).comp measurable_fst.fst)
  exact measurable_const.ite ((measurableSet_eq_fun hHome measurable_const).inter
    (((measurable_pi_apply a).comp measurable_snd) hQ)) measurable_const

theorem canonicalSubperiodPairCellHitCount_mem_Icc {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (site : Child m) (Q : Set Pos) (p : E[c] × (c.1 → Pos)) :
    hits hm c site Q p ∈ Icc (0 : ℝ) c.1.card := by
  refine ⟨Finset.sum_nonneg fun a _ ↦ by split <;> norm_num, ?_⟩
  calc
    _ ≤ ∑ _ : c.1, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ by split <;> norm_num
    _ = _ := by simp

set_option maxHeartbeats 700000 in
/-- The measure on the retained positions gives an exact sum of the hit probabilities. -/
theorem integral_canonicalSubperiodPairCellHitCount {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (site : Child m) {Q : Set Pos} (hQ : MeasurableSet Q)
    (e : E[c]) (μ : Measure (c.1 → Pos)) [IsFiniteMeasure μ] :
    (∫ u, hits hm c site Q (e, u) ∂μ) = ∑ a : c.1,
      if torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j e.1 a.val 0) = site
      then μ.real {u | u a ∈ Q} else 0 := by
  let home (a : c.1) := torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j e.1 a.val 0)
  let A (a : c.1) : Set (c.1 → Pos) := {u | home a = site ∧ u a ∈ Q}
  have hA (a : c.1) : MeasurableSet (A a) := (MeasurableSet.const _).inter ((measurable_pi_apply a) hQ)
  have hEq (a : c.1) (u : c.1 → Pos) :
      (if home a = site ∧ u a ∈ Q then (1 : ℝ) else 0) = (A a).indicator 1 u := by
    simp [A, Set.indicator]
  change (∫ u, ∑ a : c.1, if home a = site ∧ u a ∈ Q then (1 : ℝ) else 0 ∂μ) = _
  simp_rw [hEq]
  rw [integral_finsetSum (μ := μ) (f := fun a ↦ (A a).indicator (1 : (c.1 → Pos) → ℝ)) Finset.univ
    (fun a _ ↦ (integrable_const (1 : ℝ)).indicator (hA a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_indicator (hA a)]
  change (∫ _ in A a, (1 : ℝ) ∂μ) = if home a = site then μ.real {u | u a ∈ Q} else 0
  rw [integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply_univ]
  by_cases h : home a = site
  · have hh : A a = {u | u a ∈ Q} := by ext u; simp [A, h]
    simp only [hh, h, ite_true]
  · have hh : A a = ∅ := by ext u; simp [A, h]
    simp only [hh, h, ite_false, measureReal_empty]

omit b j in
/-- Absolute deviations contract when an observable is averaged over a conditional kernel. -/
theorem integral_abs_kernelMean_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) [SFinite ν] (κ : Kernel A B) [IsMarkovKernel κ]
    {f : A × B → ℝ} (hf : StronglyMeasurable f) (hI : Integrable f (ν ⊗ₘ κ)) :
    (∫ e, |∫ u, f (e, u) ∂κ e| ∂ν) ≤ ∫ p, |f p| ∂(ν ⊗ₘ κ) := by
  rw [Measure.integral_compProd hI.abs]
  have hMean : Integrable (fun e ↦ ∫ u, |f (e, u)| ∂κ e) ν := by
    simpa only [Real.norm_eq_abs] using ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hI).2
  have hBound (e : A) : |∫ u, f (e, u) ∂κ e| ≤ ∫ u, |f (e, u)| ∂κ e := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := κ e) (fun u ↦ f (e, u))
  let g (e : A) (u : B) : ℝ := f (e, u)
  have hg : StronglyMeasurable (Function.uncurry g) := hf
  have hMeanMeas : StronglyMeasurable (fun e ↦ ∫ u, f (e, u) ∂κ e) :=
    hg.integral_kernel_prod_right
  have hMeanAbs : Integrable (fun e ↦ |∫ u, f (e, u) ∂κ e|) ν := hMean.mono_nonneg
    hMeanMeas.measurable.abs.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (Filter.Eventually.of_forall hBound)
  exact integral_mono_ae hMeanAbs hMean (Filter.Eventually.of_forall hBound)

end
end BoseEinstein
