import Mathlib

/-!
# Growth of sparse lists of fine sites

An integer grid covers a box of radius `ka` by at most `(2k+1)^3` cells
of side `a`. This turns a local sparse-growth bound into a uniform count
in coarse cubes and in the balls used to estimate Gaussian shells.
-/

namespace BoseEinstein

open Filter Finset
open scoped Classical ENNReal Topology

noncomputable section

namespace SparseSiteGeometry

abbrev Point := Fin 3 → ℝ

/-- Closed coordinate box with the indicated center and radius. -/
def box (p : Point) (a : ℝ) : Set Point :=
  {x | ∀ i, |x i - p i| ≤ a}

variable {ι : Type*}

/-- The fine-site count grows with exponent `ν` up to radius `4K`. -/
def Growth (S : Finset ι) (z : ι → Point) (r K C ν : ℝ) : Prop :=
  ∀ p a, r ≤ a → a ≤ 4 * K →
    ((S.filter (fun i ↦ z i ∈ box p a)).card : ℝ) ≤ C * (a / r) ^ ν

private def gridIndex (p : Point) (a : ℝ) (x : Point) : Fin 3 → ℤ :=
  fun j ↦ ⌊(x j - p j) / a⌋

private def gridCorner (p : Point) (a : ℝ) (q : Fin 3 → ℤ) : Point :=
  fun j ↦ p j + a * (q j : ℝ)

private def window (k : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ ↦ Finset.Icc (-(k : ℤ)) k)

private theorem card_window (k : ℕ) : (window k).card = (2 * k + 1) ^ 3 := by
  have h : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
    rw [Int.card_Icc]
    omega
  rw [window, Fintype.card_piFinset]
  simp [h]

private theorem gridIndex_mem_window {p x : Point} {a : ℝ} (ha : 0 < a)
    {k : ℕ} (hx : x ∈ box p (k * a)) : gridIndex p a x ∈ window k := by
  refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · apply Int.le_floor.mpr
    push_cast
    exact (le_div_iff₀ ha).mpr (by simpa only [neg_mul] using (abs_le.mp (hx j)).1)
  · by_contra! h
    have hk : (k : ℤ) + 1 ≤ gridIndex p a x j := by omega
    have hle : (k : ℝ) + 1 ≤ (x j - p j) / a := by
      have hcast : (k : ℝ) + 1 ≤ (gridIndex p a x j : ℝ) := by exact_mod_cast hk
      exact hcast.trans (Int.floor_le _)
    have hhi : (x j - p j) / a ≤ k :=
      (div_le_iff₀ ha).mpr (abs_le.mp (hx j)).2
    linarith

private theorem mem_box_gridCorner {p x : Point} {a : ℝ} (ha : 0 < a) :
    x ∈ box (gridCorner p a (gridIndex p a x)) a := by
  intro j
  have h₁ := (le_div_iff₀ ha).mp (Int.floor_le ((x j - p j) / a))
  have h₂ := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one ((x j - p j) / a))
  change |x j - (p j + a * (⌊(x j - p j) / a⌋ : ℤ))| ≤ a
  exact abs_le.mpr ⟨by nlinarith only [h₁, ha], by nlinarith only [h₂]⟩

/-- A side-length `a` cover of a larger box, expressed as a bound on the
number of labeled sites it contains. -/
theorem card_filter_box_le (S : Finset ι) (z : ι → Point) (p : Point)
    {a R B : ℝ} (ha : 0 < a) (k : ℕ) (hR : R ≤ k * a)
    (hB : ∀ c, ((S.filter (fun i ↦ z i ∈ box c a)).card : ℝ) ≤ B) :
    ((S.filter (fun i ↦ z i ∈ box p R)).card : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 3 * B := by
  classical
  let T := S.filter (fun i ↦ z i ∈ box p R)
  let g := gridIndex p a ∘ z
  have hg : ∀ i ∈ T, g i ∈ window k := by
    intro i hi
    exact gridIndex_mem_window ha (fun j ↦ ((mem_filter.mp hi).2 j).trans hR)
  have hCard (q : Fin 3 → ℤ) : ((T.filter (fun i ↦ g i = q)).card : ℝ) ≤ B := by
    calc
      _ ≤ ((S.filter (fun i ↦ z i ∈ box (gridCorner p a q) a)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun i hi ↦ by
          obtain ⟨hiT, hiq⟩ := mem_filter.mp hi
          refine mem_filter.mpr ⟨(mem_filter.mp hiT).1, ?_⟩
          rw [← hiq]
          exact mem_box_gridCorner ha)
      _ ≤ B := hB _
  change (T.card : ℝ) ≤ _
  calc
    (T.card : ℝ) = ∑ q ∈ window k, ((T.filter (fun i ↦ g i = q)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := g) hg
    _ ≤ ∑ _q ∈ window k, B := Finset.sum_le_sum (fun q _ ↦ hCard q)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_window, Nat.cast_pow]

/-- At diffusion scale `a`, a radius-`ka` box holds at most a cubic
covering factor times the sparse count at scale `a`. -/
theorem card_filter_box_le_of_growth {S : Finset ι} {z : ι → Point}
    {r K C ν a R : ℝ} (hr : 0 < r) (hGrowth : Growth S z r K C ν)
    (p : Point) (k : ℕ) (hra : r ≤ a) (haK : a ≤ 4 * K) (hR : R ≤ k * a) :
    ((S.filter (fun i ↦ z i ∈ box p R)).card : ℝ) ≤
      ((2 * k + 1 : ℕ) : ℝ) ^ 3 * (C * (a / r) ^ ν) :=
  card_filter_box_le S z p (hr.trans_le hra) k hR (fun c ↦ hGrowth c a hra haK)

/-- In a balanced list there are `m` sites in each of `h` coarse cubes.
For cubes bounded in units of the healing length, the relative size
`nr/(hK)` is bounded by a constant times `(r/K)^(1-ν)`. -/
theorem balanced_count_mul_side_le {S : Finset ι} {z : ι → Point} {r K C ν : ℝ}
    (hr : 0 < r) (hrK : r ≤ K) (hGrowth : Growth S z r K C ν)
    {h m k : ℕ} (p : Fin h → Point) (R : ℝ) (hR : R ≤ k * K)
    (hPositive : 0 < h) (hTotal : S.card = h * m)
    (hCount : ∀ i, m ≤ (S.filter (fun j ↦ z j ∈ box (p i) R)).card) :
    (S.card : ℝ) * r ≤
      (((2 * k + 1 : ℕ) : ℝ) ^ 3 * C) * (r / K) ^ (1 - ν) * (h * K) := by
  have hK := hr.trans_le hrK
  have hm : (m : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 3 * (C * (K / r) ^ ν) := by
    refine le_trans ?_ (card_filter_box_le_of_growth hr hGrowth (p ⟨0, hPositive⟩) k hrK ?_ hR)
    · exact_mod_cast hCount ⟨0, hPositive⟩
    · linarith
  have hPower : (K / r) ^ ν * r = (r / K) ^ (1 - ν) * K := by
    have hInv : (r / K) ^ ν = ((K / r) ^ ν)⁻¹ := by
      rw [← Real.inv_rpow (div_nonneg hK.le hr.le), inv_div]
    rw [Real.rpow_sub (div_pos hr hK), Real.rpow_one, hInv]
    field_simp [hr.ne', hK.ne', ne_of_gt (Real.rpow_pos_of_pos (div_pos hK hr) ν)]
  rw [hTotal, Nat.cast_mul]
  calc
    (h : ℝ) * m * r ≤ (h : ℝ) * (((2 * k + 1 : ℕ) : ℝ) ^ 3 * (C * (K / r) ^ ν)) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) hr.le
    _ = (((2 * k + 1 : ℕ) : ℝ) ^ 3 * C) * ((K / r) ^ ν * r) * h := by ring
    _ = _ := by rw [hPower]; ring

/-- The relative prefactor in the growth estimate vanishes at fixed fine side. -/
theorem tendsto_balanced_count_factor_atTop (r A : ℝ) {ν : ℝ} (hν : ν < 1) :
    Tendsto (fun K : ℝ ↦ A * (r / K) ^ (1 - ν)) atTop (𝓝 0) := by
  have hPos : 0 < 1 - ν := sub_pos.mpr hν
  have hRatio : Tendsto (fun K : ℝ ↦ r / K) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun K : ℝ ↦ K⁻¹) atTop (𝓝 0)).const_mul r
  have h := ((Real.continuousAt_rpow_const 0 (1 - ν) (Or.inr hPos.le)).tendsto.comp hRatio).const_mul A
  simpa only [Function.comp_def, Real.zero_rpow hPos.ne', mul_zero] using h

/-- A bound on the sum of densities in common translates of the anchor
boxes extends to individual shifts of size at most `ka`. The loss is
the number of offsets in the covering grid, regardless of how many
anchor boxes there are. -/
theorem sum_le_of_common_translate_bound (S : Finset ι)
    (p x : ι → Point) (v : Point) {a : ℝ} (ha : 0 < a) (k : ℕ)
    (hx : ∀ i ∈ S, x i ∈ box (p i + v) (k * a)) (f : Point → ℝ≥0∞) (M : ℝ≥0∞)
    (hBound : ∀ (t : Point) (y : ι → Point), (∀ i ∈ S, y i ∈ box (p i + t) a) →
      (∑ i ∈ S, f (y i)) ≤ M) :
    (∑ i ∈ S, f (x i)) ≤ (((2 * k + 1 : ℕ) : ℝ≥0∞) ^ 3) * M := by
  let g (i : ι) := gridIndex (p i + v) a (x i)
  have hg (i : ι) (hi : i ∈ S) : g i ∈ window k := gridIndex_mem_window ha (hx i hi)
  have hPart (q : Fin 3 → ℤ) : (∑ i ∈ S.filter (fun i ↦ g i = q), f (x i)) ≤ M := by
    let T := S.filter (fun i ↦ g i = q)
    let t := gridCorner v a q
    let y (i : ι) := if i ∈ T then x i else p i + t
    have hY (i : ι) (_hi : i ∈ S) : y i ∈ box (p i + t) a := by
      by_cases hi : i ∈ T
      · have hiq : g i = q := (mem_filter.mp hi).2
        have hCorner : gridCorner (p i + v) a q = p i + t := by
          funext j
          change p i j + v j + a * (q j : ℝ) = p i j + (v j + a * (q j : ℝ))
          ring
        have h := mem_box_gridCorner (p := p i + v) (x := x i) ha
        change x i ∈ box (gridCorner (p i + v) a (g i)) a at h
        simpa only [hiq, hCorner, y, ite_eq_left hi] using h
      · simp [y, hi, box, ha.le]
    calc
      _ = ∑ i ∈ T, f (y i) :=
        Finset.sum_congr rfl (fun i hi ↦ by simp only [y, ite_eq_left hi])
      _ ≤ ∑ i ∈ S, f (y i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ bot_le)
      _ ≤ M := hBound t y hY
  calc
    _ = ∑ q ∈ window k, ∑ i ∈ S.filter (fun i ↦ g i = q), f (x i) :=
      (Finset.sum_fiberwise_of_maps_to hg (fun i ↦ f (x i))).symm
    _ ≤ ∑ _q ∈ window k, M := Finset.sum_le_sum fun q _ ↦ hPart q
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_window, Nat.cast_pow]

open MeasureTheory in
/-- Integrating against a common displacement costs only its measure and
the covering factor for the individual shifts. Restricting the displacement
measure to a small ball gives the per-bin probe volume factor. -/
theorem sum_lintegral_le_of_common_translate_bound (S : Finset ι)
    (p z : ι → Point) {a : ℝ} (ha : 0 < a) (k : ℕ)
    (hz : ∀ i ∈ S, z i ∈ box (p i) (k * a))
    (f : Point → ℝ≥0∞) (hf : Measurable f) (μ : Measure Point) (M : ℝ≥0∞)
    (hBound : ∀ (t : Point) (y : ι → Point), (∀ i ∈ S, y i ∈ box (p i + t) a) →
      (∑ i ∈ S, f (y i)) ≤ M) :
    (∑ i ∈ S, ∫⁻ t, f (z i + t) ∂μ) ≤ (((2 * k + 1 : ℕ) : ℝ≥0∞) ^ 3) * M * μ Set.univ := by
  have hfShift (i : ι) : Measurable (fun t ↦ f (z i + t)) :=
    hf.comp (measurable_const.add measurable_id)
  rw [← lintegral_finsetSum S (fun i _ ↦ hfShift i)]
  have hPoint (t : Point) (i : ι) (hi : i ∈ S) : z i + t ∈ box (p i + t) (k * a) := by
    intro j
    have heq : (z i + t) j - (p i + t) j = z i j - p i j := by
      change z i j + t j - (p i j + t j) = z i j - p i j
      ring
    rw [heq]
    exact hz i hi j
  have h := lintegral_mono (μ := μ) (fun t ↦
    sum_le_of_common_translate_bound S p (fun i ↦ z i + t) t ha k (hPoint t) f M hBound)
  simpa only [lintegral_const] using h

end SparseSiteGeometry

end
end BoseEinstein
