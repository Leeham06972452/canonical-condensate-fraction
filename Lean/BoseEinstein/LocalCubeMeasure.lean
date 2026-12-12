import BoseEinstein.LocalCubeGridLines

/-!
# Probability measures on grid cubes
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The closed cube with a prescribed lower corner and side length. -/
def localClosedCube (o : Fin 3 → ℝ) (l : ℝ) : Set (Fin 3 → ℝ) :=
  univ.pi (fun j ↦ Icc (o j) (o j + l))

theorem isCompact_localClosedCube (o : Fin 3 → ℝ) (l : ℝ) :
    IsCompact (localClosedCube o l) :=
  isCompact_univ_pi (fun _ ↦ isCompact_Icc)

theorem volume_localClosedCube (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    volume (localClosedCube o l) = ENNReal.ofReal (l ^ 3) := by
  change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (localClosedCube o l) = _
  rw [localClosedCube, Measure.pi_pi]
  simp only [Real.volume_Icc, add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hl]

/-- The probability measure given by uniform selection in an interval. -/
def localIntervalProbability (a l : ℝ) : Measure ℝ :=
  (ENNReal.ofReal l)⁻¹ • (volume : Measure ℝ).restrict (Icc a (a + l))

theorem isProbabilityMeasure_localInterval (a : ℝ) {l : ℝ} (hl : 0 < l) :
    IsProbabilityMeasure (localIntervalProbability a l) := by
  constructor
  rw [localIntervalProbability, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    add_sub_cancel_left, smul_eq_mul, ENNReal.inv_mul_cancel (by simpa using hl) ENNReal.ofReal_ne_top]

/-- The probability measure given by independent uniform coordinates in a cube. -/
def localCubeProbability (o : Fin 3 → ℝ) (l : ℝ) : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun j ↦ localIntervalProbability (o j) l)

theorem localCubeProbability_eq (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) :
    localCubeProbability o l =
      ((ENNReal.ofReal l)⁻¹ ^ 3) • (volume : Measure (Fin 3 → ℝ)).restrict (localClosedCube o l) := by
  let hProbability (j : Fin 3) : IsProbabilityMeasure (localIntervalProbability (o j) l) :=
    isProbabilityMeasure_localInterval (o j) hl
  change Measure.pi (fun j ↦ localIntervalProbability (o j) l) =
    _ • (Measure.pi (fun _ ↦ (volume : Measure ℝ))).restrict (localClosedCube o l)
  rw [localClosedCube, Measure.restrict_pi_pi]
  refine Measure.pi_eq (fun s _ ↦ ?_)
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [localIntervalProbability, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem integral_localCubeProbability {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (f : (Fin 3 → ℝ) → F) :
    (∫ x, f x ∂localCubeProbability o l) = (l ^ 3)⁻¹ • ∫ x in localClosedCube o l, f x := by
  rw [localCubeProbability_eq o hl, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hl.le, inv_pow]

/-- Choosing each coordinate from one of two independent product samples preserves their law. -/
theorem measurePreserving_coordinate_choice {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ if p i then z.1 i else z.2 i)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p
  let μ₁ := Measure.pi (fun j : Subtype p ↦ μ j)
  let μ₂ := Measure.pi (fun j : {j // ¬p j} ↦ μ j)
  have he : MeasurePreserving e (Measure.pi μ) (μ₁.prod μ₂) :=
    measurePreserving_piEquivPiSubtypeProd μ p
  have hL : MeasurePreserving (Prod.fst ∘ e) (Measure.pi μ) μ₁ := measurePreserving_fst.comp he
  have hR : MeasurePreserving (Prod.snd ∘ e) (Measure.pi μ) μ₂ := measurePreserving_snd.comp he
  have hPair : MeasurePreserving (Prod.map (Prod.fst ∘ e) (Prod.snd ∘ e))
      ((Measure.pi μ).prod (Measure.pi μ)) (μ₁.prod μ₂) := by
    refine ⟨hL.measurable.prodMap hR.measurable, ?_⟩
    rw [← Measure.map_prod_map _ _ hL.measurable hR.measurable, hL.map_eq, hR.map_eq]
  have h := (he.symm e).comp hPair
  convert h using 1
  ext z i
  change (if p i then z.1 i else z.2 i) = (if h : p i then z.1 (⟨i, h⟩ : Subtype p) else
    z.2 (⟨i, h⟩ : {j // ¬p j}))
  by_cases hi : p i <;> simp [hi]

/-- Resampling a single coordinate from its marginal preserves the product law. -/
theorem measurePreserving_coordinate_resample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (j : ι) :
    MeasurePreserving (fun z : (ι → ℝ) × ℝ ↦ Function.update z.1 j z.2)
      ((Measure.pi μ).prod (μ j)) (Measure.pi μ) := by
  let R (z : (ι → ℝ) × ℝ) := Function.update z.1 j z.2
  have hR : Measurable R := Measurable.of_eval (fun i ↦ by
    by_cases h : i = j
    · subst i
      simpa only [R, Function.update_self] using (measurable_snd : Measurable (Prod.snd : (ι → ℝ) × ℝ → ℝ))
    · have hm : Measurable (fun z : (ι → ℝ) × ℝ ↦ z.1 i) := (measurable_pi_apply i).comp measurable_fst
      simpa only [R, Function.update_of_ne h] using hm)
  refine ⟨hR, (Measure.pi_eq (fun s hs ↦ ?_)).symm⟩
  let r := Function.update s j Set.univ
  have hpre : R ⁻¹' (univ.pi s) = (univ.pi r) ×ˢ s j := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_univ_pi, prodMk_mem_set_prod_eq]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hi : i = j
        · subst i
          simp [r]
        · simpa only [R, r, Function.update_of_ne hi] using h i
      · simpa only [R, Function.update_self] using h j
    · rintro ⟨hx, hy⟩ i
      by_cases hi : i = j
      · subst i
        simpa only [R, Function.update_self] using hy
      · simpa only [R, r, Function.update_of_ne hi] using hx i
  rw [Measure.map_apply hR (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi]
  have hProd : (∏ i, μ i (r i)) = ∏ i ∈ Finset.univ.erase j, μ i (s i) := by
    have hj : μ j (r j) = 1 := by simp [r]
    rw [← Finset.prod_erase_mul Finset.univ (fun i ↦ μ i (r i)) (Finset.mem_univ j), hj, mul_one]
    exact Finset.prod_congr rfl (fun i hi ↦ by
      change μ i (Function.update s j univ i) = μ i (s i)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [hProd, Finset.prod_erase_mul Finset.univ (fun i ↦ μ i (s i)) (Finset.mem_univ j)]

/-- A real integrand on a probability space has squared mean bounded by its second moment. -/
theorem sq_integral_le_integral_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Integrable f μ) (hf₂ : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let m := ∫ x, f x ∂μ
  have hSub : Integrable (fun x ↦ f x ^ 2 - (2 * m) * f x) μ := hf₂.sub (hf.const_mul (2 * m))
  have h : 0 ≤ ∫ x, f x ^ 2 - (2 * m) * f x + m ^ 2 ∂μ := integral_nonneg (fun x ↦ by
    calc
      0 ≤ (f x - m) ^ 2 := sq_nonneg _
      _ = _ := by ring)
  rw [integral_add hSub (integrable_const (m ^ 2)),
    integral_sub hf₂ (show Integrable (fun x ↦ (2 * m) * f x) μ from hf.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ,
    one_smul] at h
  change 0 ≤ (∫ x, f x ^ 2 ∂μ) - (2 * m) * m + m ^ 2 at h
  linarith

end
end BoseEinstein
