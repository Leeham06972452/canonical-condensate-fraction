import BoseEinstein.MarkedSegmentCanonicalDominationCut
import BoseEinstein.CanonicalMarkedColdHeatMass
import BoseEinstein.CanonicalColdGramStringMarginal

/-! # All-degree allocations of cold Gram strings to bath labels -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory OAI.HardSphere
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The starting bath marginal of a string of the specified length.
Length zero leaves its bath position unchanged and contributes one. -/
def coldStringRow (μ : Measure X) (U : X × X → ℝ≥0∞) (x : X) : ℕ → ℝ≥0∞
  | 0 => 1
  | n + 1 => ∫⁻ y, kernelPower μ U n (x, y) ∂μ

/-- The terminal bath marginal of a string of the specified length. -/
def coldStringCol (μ : Measure X) (U : X × X → ℝ≥0∞) (y : X) : ℕ → ℝ≥0∞
  | 0 => 1
  | n + 1 => ∫⁻ x, kernelPower μ U n (x, y) ∂μ

theorem measurable_coldStringRow (μ : Measure X) [SFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (n : ℕ) :
    Measurable (fun x ↦ coldStringRow μ U x n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact (measurable_kernelPower μ hU n).lintegral_prod_right'

theorem measurable_coldStringCol (μ : Measure X) [SFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (n : ℕ) :
    Measurable (fun y ↦ coldStringCol μ U y n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact (measurable_kernelPower μ hU n).lintegral_prod_left'

/-- Keep the starting endpoint of a positive-length string on its
original flat vertex array. -/
theorem lintegral_gramStringWeight_start_test (μ : Measure X) [SigmaFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (n : ℕ)
    {F : X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : Fin (n + 2) → X, F (z 0) * (∏ i : Fin (n + 1), U (z i.castSucc, z i.succ))
      ∂Measure.pi (fun _ : Fin (n + 2) ↦ μ)) =
      ∫⁻ x, F x * coldStringRow μ U x (n + 1) ∂μ := by
  have hV := measurable_kernelPower μ hU n
  have hTest := lintegral_gramStringWeight_endpoint_test μ U hU n (hF.comp measurable_fst)
  simp only [Function.comp_apply] at hTest
  rw [hTest, lintegral_prod (fun p : X × X ↦ F p.1 * kernelPower μ U n p)
    ((hF.comp measurable_fst).mul hV).aemeasurable]
  apply lintegral_congr
  intro x
  exact lintegral_const_mul (F x) (hV.comp (measurable_const.prodMk measurable_id))

/-- Keep the terminal endpoint of a positive-length string on its
original flat vertex array. -/
theorem lintegral_gramStringWeight_terminal_test (μ : Measure X) [SigmaFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (n : ℕ)
    {F : X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : Fin (n + 2) → X, F (z (Fin.last (n + 1))) *
      (∏ i : Fin (n + 1), U (z i.castSucc, z i.succ)) ∂Measure.pi (fun _ : Fin (n + 2) ↦ μ)) =
      ∫⁻ x, F x * coldStringCol μ U x (n + 1) ∂μ := by
  have hV := measurable_kernelPower μ hU n
  have hTest := lintegral_gramStringWeight_endpoint_test μ U hU n (hF.comp measurable_snd)
  simp only [Function.comp_apply] at hTest
  rw [hTest, lintegral_prod_symm' (fun p : X × X ↦ F p.2 * kernelPower μ U n p)
    ((hF.comp measurable_snd).mul hV)]
  apply lintegral_congr
  intro y
  exact lintegral_const_mul (F y) (hV.comp (measurable_id.prodMk measurable_const))

/-- The all-length allocation includes at most one string per bath label.
Any degree restriction can be imposed on `A`. -/
theorem sum_coldStringAllocations_le_prod {ι : Type*} [Fintype ι] (k : ℕ)
    (A : Finset (ι → Fin (k + 1))) (L : ι → ℕ → ℝ≥0∞)
    (hzero : ∀ i, L i 0 = 1) (f : ι → ℝ≥0∞)
    (hf : ∀ i, (∑ j : Fin k, L i (j.val + 1)) ≤ f i) :
    (∑ ℓ ∈ A, ∏ i, L i (ℓ i).val) ≤ ∏ i, (1 + f i) := by
  classical
  calc
    _ ≤ ∑ ℓ : ι → Fin (k + 1), ∏ i, L i (ℓ i).val :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ A)
    _ = ∏ i, ∑ j : Fin (k + 1), L i j.val :=
      (Fintype.prod_sum (fun i (j : Fin (k + 1)) ↦ L i j.val)).symm
    _ ≤ _ := Finset.prod_le_prod fun i _ ↦ by
      rw [Fin.sum_univ_succ]
      change L i 0 + (∑ j : Fin k, L i (j.val + 1)) ≤ 1 + f i
      rw [hzero i]
      exact add_le_add le_rfl (hf i)

private theorem sum_coldStringRow_le (μ : Measure X) [SFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (k : ℕ) (x : X) :
    (∑ j : Fin k, coldStringRow μ U x (j.val + 1)) ≤
      ∫⁻ y, stringKernel μ U (x, y) ∂μ := by
  simp only [coldStringRow, stringKernel]
  have hm (j : ℕ) : Measurable (fun y ↦ kernelPower μ U j (x, y)) :=
    (measurable_kernelPower μ hU j).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_tsum (fun j ↦ (hm j).aemeasurable),
    Fin.sum_univ_eq_sum_range (fun j ↦ ∫⁻ y, kernelPower μ U j (x, y) ∂μ)]
  exact ENNReal.sum_le_tsum _

private theorem sum_coldStringCol_le (μ : Measure X) [SFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (k : ℕ) (y : X) :
    (∑ j : Fin k, coldStringCol μ U y (j.val + 1)) ≤
      ∫⁻ x, stringKernel μ U (x, y) ∂μ := by
  simp only [coldStringCol, stringKernel]
  have hm (j : ℕ) : Measurable (fun x ↦ kernelPower μ U j (x, y)) :=
    (measurable_kernelPower μ hU j).comp (measurable_id.prodMk measurable_const)
  rw [lintegral_tsum (fun j ↦ (hm j).aemeasurable),
    Fin.sum_univ_eq_sum_range (fun j ↦ ∫⁻ x, kernelPower μ U j (x, y) ∂μ)]
  exact ENNReal.sum_le_tsum _

/-- Either common choice of surviving bath endpoint gives the same
all-degree string allocation bound. The finite set may enforce that the
sum of the string lengths equals the degree left over after the rings. -/
theorem sum_coldStringAllocations_le_cutExp (μ : Measure X) [SFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) {ι : Type*} [Fintype ι] (k : ℕ)
    (A : Finset (ι → Fin (k + 1))) (x : ι → X) {ψ : X → ℝ} {t : ℝ}
    (hψ : ∀ z, 0 ≤ t * ψ z)
    (hrow : ∀ z, (∫⁻ y, stringKernel μ U (z, y) ∂μ) ≤ ENNReal.ofReal (t * ψ z))
    (hcol : ∀ z, (∫⁻ y, stringKernel μ U (y, z) ∂μ) ≤ ENNReal.ofReal (t * ψ z)) :
    ((∑ ℓ ∈ A, ∏ i, coldStringRow μ U (x i) (ℓ i).val) ≤
      ENNReal.ofReal (Real.exp (t * ∑ i, ψ (x i)))) ∧
    ((∑ ℓ ∈ A, ∏ i, coldStringCol μ U (x i) (ℓ i).val) ≤
      ENNReal.ofReal (Real.exp (t * ∑ i, ψ (x i)))) := by
  have hExp : (∏ i, (1 + ENNReal.ofReal (t * ψ (x i)))) ≤
      ENNReal.ofReal (Real.exp (t * ∑ i, ψ (x i))) := by
    rw [Finset.mul_sum]
    exact prod_one_add_ofReal_le_exp_sum (fun i ↦ t * ψ (x i)) (fun i ↦ hψ (x i))
  exact ⟨(sum_coldStringAllocations_le_prod k A (fun i ↦ coldStringRow μ U (x i)) (fun _ ↦ rfl)
    (fun i ↦ ENNReal.ofReal (t * ψ (x i))) (fun i ↦ (sum_coldStringRow_le μ hU k (x i)).trans
      (hrow (x i)))).trans hExp,
    (sum_coldStringAllocations_le_prod k A (fun i ↦ coldStringCol μ U (x i)) (fun _ ↦ rfl)
    (fun i ↦ ENNReal.ofReal (t * ψ (x i))) (fun i ↦ (sum_coldStringCol_le μ hU k (x i)).trans
      (hcol (x i)))).trans hExp⟩

/-- Apply the all-degree allocation bound on the canonical cut of the
remaining sector. The same shifted partition factor multiplies either
choice of bath diagonal. -/
theorem canonicalCut_coldStringAllocations_le_shifted
    (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    (A : Finset (Fin b.particles → Fin (k + 1)))
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {ψ : Torus b.side → ℝ} {t : ℝ} (hψ : ∀ z, 0 ≤ t * ψ z)
    (hrow : ∀ z, (∫⁻ y, stringKernel volume U (z, y)) ≤ ENNReal.ofReal (t * ψ z))
    (hcol : ∀ z, (∫⁻ y, stringKernel volume U (y, z)) ≤ ENNReal.ofReal (t * ψ z))
    {ρ B : ℝ≥0∞}
    (hCut : ρ * (∫⁻ x, ENNReal.ofReal (Real.exp (t * cutFieldSum b ψ x))
      ∂canonicalCutLaw b v T) ≤ B) :
    (ρ * (∫⁻ x, ∑ ℓ ∈ A, ∏ i, coldStringRow volume U (x i) (ℓ i).val
      ∂canonicalCutLaw b v T) ≤ B) ∧
    (ρ * (∫⁻ x, ∑ ℓ ∈ A, ∏ i, coldStringCol volume U (x i) (ℓ i).val
      ∂canonicalCutLaw b v T) ≤ B) := by
  exact ⟨(mul_le_mul' le_rfl (lintegral_mono fun x ↦
    (sum_coldStringAllocations_le_cutExp volume hU k A x hψ hrow hcol).1)).trans hCut,
    (mul_le_mul' le_rfl (lintegral_mono fun x ↦
    (sum_coldStringAllocations_le_cutExp volume hU k A x hψ hrow hcol).2)).trans hCut⟩

private theorem lintegral_ringWeightedStringAllocations_le
    {ι Ω : Type*} [Fintype ι] (ν : Measure (ι → X)) {k : ℕ}
    (R : Finset Ω) (w : Ω → ℝ≥0∞) (A : Ω → Finset (ι → Fin (k + 1)))
    (L : X → ℕ → ℝ≥0∞) (hL : ∀ n, Measurable (fun x ↦ L x n)) {ρ B : ℝ≥0∞}
    (hCut : ∀ r ∈ R, ρ * (∫⁻ x, ∑ ℓ ∈ A r, ∏ i, L (x i) (ℓ i).val ∂ν) ≤ B) :
    ρ * (∫⁻ x, ∑ r ∈ R, w r * (∑ ℓ ∈ A r, ∏ i, L (x i) (ℓ i).val) ∂ν) ≤
      (∑ r ∈ R, w r) * B := by
  let F (r : Ω) (x : ι → X) := ∑ ℓ ∈ A r, ∏ i, L (x i) (ℓ i).val
  have hF (r : Ω) : Measurable (F r) := Finset.measurable_fun_sum _ fun ℓ _ ↦
    Finset.measurable_fun_prod _ fun i _ ↦ (hL (ℓ i).val).comp (measurable_pi_apply i)
  change ρ * (∫⁻ x, ∑ r ∈ R, w r * F r x ∂ν) ≤ _
  rw [lintegral_finsetSum _ (fun r _ ↦ (hF r).const_mul _), Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r hr
  rw [lintegral_const_mul _ (hF r), mul_left_comm]
  exact mul_le_mul' le_rfl (hCut r hr)

/-- At fixed total degree, the ring data may restrict the remaining
string lengths. The summed ring mass factors out of the shifted cut
bound on either bath diagonal. -/
theorem canonicalCut_coldStringAllocations_ringWeighted_le_shifted
    (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    {Ω : Type*} (R : Finset Ω) (w : Ω → ℝ≥0∞)
    (A : Ω → Finset (Fin b.particles → Fin (k + 1)))
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {ψ : Torus b.side → ℝ} {t : ℝ} (hψ : ∀ z, 0 ≤ t * ψ z)
    (hrow : ∀ z, (∫⁻ y, stringKernel volume U (z, y)) ≤ ENNReal.ofReal (t * ψ z))
    (hcol : ∀ z, (∫⁻ y, stringKernel volume U (y, z)) ≤ ENNReal.ofReal (t * ψ z))
    {ρ B : ℝ≥0∞}
    (hCut : ρ * (∫⁻ x, ENNReal.ofReal (Real.exp (t * cutFieldSum b ψ x))
      ∂canonicalCutLaw b v T) ≤ B) :
    (ρ * (∫⁻ x, ∑ r ∈ R, w r * (∑ ℓ ∈ A r, ∏ i, coldStringRow volume U (x i) (ℓ i).val)
      ∂canonicalCutLaw b v T) ≤ (∑ r ∈ R, w r) * B) ∧
    (ρ * (∫⁻ x, ∑ r ∈ R, w r * (∑ ℓ ∈ A r, ∏ i, coldStringCol volume U (x i) (ℓ i).val)
      ∂canonicalCutLaw b v T) ≤ (∑ r ∈ R, w r) * B) := by
  have hAlloc (r : Ω) := canonicalCut_coldStringAllocations_le_shifted b v T k (A r)
    hU hψ hrow hcol hCut
  exact ⟨lintegral_ringWeightedStringAllocations_le (canonicalCutLaw b v T) R w A
    (coldStringRow volume U) (measurable_coldStringRow volume hU) (fun r _ ↦ (hAlloc r).1),
    lintegral_ringWeightedStringAllocations_le (canonicalCutLaw b v T) R w A
    (coldStringCol volume U) (measurable_coldStringCol volume hU) (fun r _ ↦ (hAlloc r).2)⟩

/-- One-edge bounds suffice for every degree. The half cap sums all
positive lengths while retaining the localized cut profile. -/
theorem canonicalCut_coldStringAllocations_le_shifted_of_edge
    (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    (A : Finset (Fin b.particles → Fin (k + 1)))
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {ψ : Torus b.side → ℝ} {q : ℝ} (hψ : ∀ z, 0 ≤ ψ z) (hq : 0 ≤ q)
    (hSmall : ∀ z, q * ψ z ≤ 1 / 2)
    (hrow : ∀ z, (∫⁻ y, U (z, y)) ≤ ENNReal.ofReal (q * ψ z))
    (hcol : ∀ z, (∫⁻ y, U (y, z)) ≤ ENNReal.ofReal (q * ψ z))
    {ρ B : ℝ≥0∞}
    (hCut : ρ * (∫⁻ x, ENNReal.ofReal (Real.exp ((2 * q) * cutFieldSum b ψ x))
      ∂canonicalCutLaw b v T) ≤ B) :
    (ρ * (∫⁻ x, ∑ ℓ ∈ A, ∏ i, coldStringRow volume U (x i) (ℓ i).val
      ∂canonicalCutLaw b v T) ≤ B) ∧
    (ρ * (∫⁻ x, ∑ ℓ ∈ A, ∏ i, coldStringCol volume U (x i) (ℓ i).val
      ∂canonicalCutLaw b v T) ≤ B) := by
  have hf (z : Torus b.side) : ENNReal.ofReal (q * ψ z) ≤ ENNReal.ofReal (1 / 2) :=
    ENNReal.ofReal_le_ofReal (hSmall z)
  have hDouble (z : Torus b.side) : (1 - ENNReal.ofReal (1 / 2))⁻¹ * ENNReal.ofReal (q * ψ z) =
      ENNReal.ofReal ((2 * q) * ψ z) := by
    have hHalf : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [hHalf, ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (1 / 2 : ℝ)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by norm_num : 0 ≤ (1 / 2 : ℝ)))]
    congr 1
    ring
  exact canonicalCut_coldStringAllocations_le_shifted b v T k A hU
    (fun z ↦ mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq) (hψ z))
    (fun z ↦ (row_stringKernel_le volume hU hrow hf z).trans_eq (hDouble z))
    (fun z ↦ (column_stringKernel_le volume hU hcol hf z).trans_eq (hDouble z)) hCut

/-- Geometric summation of strings for the physical heat Gram edges.
The original squared profile is replaced by its square root on the
bath cut, while a charge of at most one half gives the factor two. -/
theorem canonicalCut_coldHeatStringAllocations_le_shifted
    (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    (A : Finset (Fin b.particles → Fin (k + 1)))
    {h : ℝ} (hh : 0 < h) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ)
    (hψB : ∀ x, ψ x ≤ 1) {q : ℝ} (hq : 0 ≤ q) (hqSmall : q ≤ 1 / 2)
    {ρ B : ℝ≥0∞}
    (hCut : ρ * (∫⁻ x, ENNReal.ofReal (Real.exp ((2 * q) *
      cutFieldSum b (fun z ↦ Real.sqrt (ψ z)) x)) ∂canonicalCutLaw b v T) ≤ B) :
    let U (p : Torus b.side × Torus b.side) :=
      ENNReal.ofReal q * ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)
    (ρ * (∫⁻ x, ∑ ℓ ∈ A, ∏ i, coldStringRow volume U (x i) (ℓ i).val
      ∂canonicalCutLaw b v T) ≤ B) ∧
    (ρ * (∫⁻ x, ∑ ℓ ∈ A, ∏ i, coldStringCol volume U (x i) (ℓ i).val
      ∂canonicalCutLaw b v T) ≤ B) := by
  intro U
  have hK : Measurable (fun p : Torus b.side × Torus b.side ↦
      ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ p.1 p.2)) := by
    simp_rw [ofReal_coldLocalizedHeatKernel b.side hh]
    exact (((Real.continuous_sqrt.measurable.comp (hψ.comp measurable_fst)).ennreal_ofReal).mul
      (measurable_freeTorusHeatKernel b.side (h + h))).mul
      ((Real.continuous_sqrt.measurable.comp (hψ.comp measurable_snd)).ennreal_ofReal)
  have hU : Measurable U := hK.const_mul _
  have hRow (z : Torus b.side) : (∫⁻ y, U (z, y)) ≤ ENNReal.ofReal (q * Real.sqrt (ψ z)) := by
    change (∫⁻ y, ENNReal.ofReal q * ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ z y)) ≤ _
    have hSlice : Measurable (fun y ↦ ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ z y)) :=
      hK.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hSlice, ENNReal.ofReal_mul hq]
    exact mul_le_mul' le_rfl (lintegral_coldLocalizedHeatKernel_row_le b.side hh ψ hψB z)
  have hCol (z : Torus b.side) : (∫⁻ y, U (y, z)) ≤ ENNReal.ofReal (q * Real.sqrt (ψ z)) := by
    change (∫⁻ y, ENNReal.ofReal q * ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ y z)) ≤ _
    have hSlice : Measurable (fun y ↦ ENNReal.ofReal (coldLocalizedHeatKernel b.side h ψ y z)) :=
      hK.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hSlice, ENNReal.ofReal_mul hq]
    exact mul_le_mul' le_rfl (lintegral_coldLocalizedHeatKernel_col_le b.side hh ψ hψB z)
  have hf (z : Torus b.side) : q * Real.sqrt (ψ z) ≤ 1 / 2 := by
    have hs := Real.sqrt_le_sqrt (hψB z)
    rw [Real.sqrt_one] at hs
    exact (mul_le_of_le_one_right hq hs).trans hqSmall
  exact canonicalCut_coldStringAllocations_le_shifted_of_edge b v T k A hU
    (fun _ ↦ Real.sqrt_nonneg _) hq hf hRow hCol hCut

end
end BoseEinstein.MarkedSegment
