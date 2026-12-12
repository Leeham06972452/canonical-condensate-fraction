import BoseEinstein.LocalNeumannRectangleBessel
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Density of the cosine modes on a Cartesian rectangle

The span of the cosine products contains the constants and is stable under
multiplication by one-coordinate cosines. The first cosine in each
coordinate separates points, so Stone-Weierstrass gives uniform density.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def unnormalizedRectangleMode (o : ι → ℝ) (l : ℝ) (k : ι → ℕ)
    (x : ι → ℝ) : ℝ := ∏ i, localNeumannCosine (o i) l (k i) (x i)

private def rectangleCosine (o : ι → ℝ) (l : ℝ) (k : (ι → ℕ)) :
    C(localNeumannRectangle o l, ℂ) :=
  ⟨fun x ↦ unnormalizedRectangleMode o l k x.val, by
    apply Complex.continuous_ofReal.comp
    unfold unnormalizedRectangleMode
    exact continuous_finsetProd _ (fun j _ ↦ (continuous_localNeumannCosine (o j) l (k j)).comp
      ((continuous_apply j).comp continuous_subtype_val))⟩

private def coordinateCosine (o : ι → ℝ) (l : ℝ) (j : ι) (m : ℕ) :
    C(localNeumannRectangle o l, ℂ) :=
  ⟨fun x ↦ localNeumannCosine (o j) l m (x.val j),
    Complex.continuous_ofReal.comp ((continuous_localNeumannCosine (o j) l m).comp
      ((continuous_apply j).comp continuous_subtype_val))⟩

private theorem unnormalizedRectangleMode_split (o : ι → ℝ) (l : ℝ) (k : (ι → ℕ))
    (x : ι → ℝ) (j : ι) (n : ℕ) :
    unnormalizedRectangleMode o l (Function.update k j n) x =
      (∏ i ∈ Finset.univ.erase j, localNeumannCosine (o i) l (k i) (x i)) *
        localNeumannCosine (o j) l n (x j) := by
  rw [unnormalizedRectangleMode, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem localNeumannCosine_mul (a l : ℝ) (m n : ℕ) (t : ℝ) :
    localNeumannCosine a l m t * localNeumannCosine a l n t =
      (2 : ℝ)⁻¹ * (localNeumannCosine a l (m + n) t +
        localNeumannCosine a l (m - n + (n - m)) t) := by
  let θ (r : ℕ) := Real.pi * (r : ℝ) / l * (t - a)
  change Real.cos (θ m) * Real.cos (θ n) =
    (2 : ℝ)⁻¹ * (Real.cos (θ (m + n)) + Real.cos (θ (m - n + (n - m))))
  have hAdd : θ (m + n) = θ m + θ n := by dsimp [θ]; push_cast; ring
  rw [hAdd, Real.cos_add]
  rcases le_total n m with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    have hSub : θ (m - n) = θ m - θ n := by dsimp [θ]; rw [Nat.cast_sub h]; ring
    rw [hSub, Real.cos_sub]
    ring
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    have hSub : θ (n - m) = θ n - θ m := by dsimp [θ]; rw [Nat.cast_sub h]; ring
    rw [hSub, Real.cos_sub]
    ring

private theorem coordinateCosine_mul_rectangleCosine (o : ι → ℝ) (l : ℝ)
    (j : ι) (m : ℕ) (k : (ι → ℕ)) :
    coordinateCosine o l j m * rectangleCosine o l k =
      (2 : ℂ)⁻¹ • (rectangleCosine o l (Function.update k j (m + k j)) +
        rectangleCosine o l (Function.update k j (m - k j + (k j - m)))) := by
  ext x
  have hk := unnormalizedRectangleMode_split o l k x.val j (k j)
  rw [Function.update_eq_self] at hk
  have h : localNeumannCosine (o j) l m (x.val j) * unnormalizedRectangleMode o l k x.val =
      (2 : ℝ)⁻¹ * (unnormalizedRectangleMode o l (Function.update k j (m + k j)) x.val +
        unnormalizedRectangleMode o l (Function.update k j (m - k j + (k j - m))) x.val) := by
    rw [hk, unnormalizedRectangleMode_split, unnormalizedRectangleMode_split, ← mul_add]
    rw [mul_left_comm, localNeumannCosine_mul]
    ring
  change (localNeumannCosine (o j) l m (x.val j) : ℂ) * (unnormalizedRectangleMode o l k x.val : ℂ) =
    (2 : ℂ)⁻¹ * ((unnormalizedRectangleMode o l (Function.update k j (m + k j)) x.val : ℂ) +
      (unnormalizedRectangleMode o l (Function.update k j (m - k j + (k j - m))) x.val : ℂ))
  simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_ofNat]
    using congrArg Complex.ofReal h

private def rectangleCosineSpan (o : ι → ℝ) (l : ℝ) :
    Submodule ℂ C(localNeumannRectangle o l, ℂ) :=
  Submodule.span ℂ (range (rectangleCosine o l))

omit [DecidableEq ι] in
private theorem rectangleCosine_mem_span (o : ι → ℝ) (l : ℝ) (k : (ι → ℕ)) :
    rectangleCosine o l k ∈ rectangleCosineSpan o l :=
  Submodule.subset_span (mem_range_self k)

omit [DecidableEq ι] in
private theorem one_mem_rectangleCosineSpan (o : ι → ℝ) (l : ℝ) :
    1 ∈ rectangleCosineSpan o l := by
  have h : rectangleCosine o l (fun _ ↦ 0) = 1 := by
    ext x
    simp [rectangleCosine, unnormalizedRectangleMode, localNeumannCosine]
  rw [← h]
  exact rectangleCosine_mem_span o l _

private theorem coordinateCosine_mul_mem_span (o : ι → ℝ) (l : ℝ)
    (j : ι) (m : ℕ) {f : C(localNeumannRectangle o l, ℂ)} (hf : f ∈ rectangleCosineSpan o l) :
    coordinateCosine o l j m * f ∈ rectangleCosineSpan o l := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    rw [coordinateCosine_mul_rectangleCosine]
    exact (rectangleCosineSpan o l).smul_mem _ ((rectangleCosineSpan o l).add_mem
      (rectangleCosine_mem_span o l _) (rectangleCosine_mem_span o l _))
  | zero => simp
  | add f g _ _ hf hg =>
    rw [mul_add]
    exact (rectangleCosineSpan o l).add_mem hf hg
  | smul c f _ hf =>
    rw [mul_smul_comm]
    exact (rectangleCosineSpan o l).smul_mem c hf

omit [DecidableEq ι] in
private theorem star_mem_rectangleCosineSpan (o : ι → ℝ) (l : ℝ)
    {f : C(localNeumannRectangle o l, ℂ)} (hf : f ∈ rectangleCosineSpan o l) :
    star f ∈ rectangleCosineSpan o l := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    have h : star (rectangleCosine o l k) = rectangleCosine o l k := by
      ext x
      exact Complex.conj_ofReal _
    rw [h]
    exact rectangleCosine_mem_span o l k
  | zero => simp
  | add f g _ _ hf hg =>
    rw [star_add]
    exact (rectangleCosineSpan o l).add_mem hf hg
  | smul c f _ hf =>
    rw [star_smul]
    exact (rectangleCosineSpan o l).smul_mem (star c) hf

private def rectangleCosineMultipliers (o : ι → ℝ) (l : ℝ) :
    StarSubalgebra ℂ C(localNeumannRectangle o l, ℂ) where
  carrier := {f | ∀ g ∈ rectangleCosineSpan o l, f * g ∈ rectangleCosineSpan o l}
  mul_mem' := fun hf hg u hu ↦ by rw [mul_assoc]; exact hf _ (hg _ hu)
  one_mem' := fun u hu ↦ by simpa only [one_mul] using hu
  add_mem' := fun hf hg u hu ↦ by rw [add_mul]; exact (rectangleCosineSpan o l).add_mem (hf u hu) (hg u hu)
  zero_mem' := fun u _ ↦ by simp
  algebraMap_mem' := fun c u hu ↦ by
    rw [← Algebra.smul_def]
    exact (rectangleCosineSpan o l).smul_mem c hu
  star_mem' := fun hf u hu ↦ by
    have h := star_mem_rectangleCosineSpan o l (hf (star u) (star_mem_rectangleCosineSpan o l hu))
    simpa only [star_mul, star_star, mul_comm] using h

private theorem rectangleCosineMultipliers_separates (o : ι → ℝ) {l : ℝ} (hl : 0 < l) :
    (rectangleCosineMultipliers o l).SeparatesPoints := by
  intro x y hxy
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (fun h ↦ hxy (Subtype.ext h))
  refine ⟨coordinateCosine o l j 1,
    ⟨coordinateCosine o l j 1, fun _ hu ↦ coordinateCosine_mul_mem_span o l j 1 hu, rfl⟩, ?_⟩
  intro he
  have hCos := Complex.ofReal_injective he
  let w := Real.pi / l
  have hw : 0 < w := div_pos Real.pi_pos hl
  change localNeumannCosine (o j) l 1 (x.val j) =
    localNeumannCosine (o j) l 1 (y.val j) at hCos
  simp only [localNeumannCosine, Nat.cast_one, mul_one, ← show w = Real.pi / l from rfl] at hCos
  have hMem (z : localNeumannRectangle o l) : w * (z.val j - o j) ∈ Icc 0 Real.pi := by
    have hz := (mem_univ_pi.1 z.property) j
    refine ⟨mul_nonneg hw.le (sub_nonneg.mpr hz.1), ?_⟩
    have ht : z.val j - o j ≤ l := by linarith [hz.2]
    exact (mul_le_mul_of_nonneg_left ht hw.le).trans_eq (div_mul_cancel₀ _ hl.ne')
  have hEq := Real.strictAntiOn_cos.injOn (hMem x) (hMem y) hCos
  apply hj
  exact sub_left_inj.mp (mul_left_cancel₀ hw.ne' hEq)

/-- The complex span of the rectangle's cosine products is uniformly dense. -/
private theorem dense_rectangleCosineSpan (o : ι → ℝ) {l : ℝ} (hl : 0 < l) :
    Dense (rectangleCosineSpan o l : Set C(localNeumannRectangle o l, ℂ)) := by
  let : CompactSpace (localNeumannRectangle o l) := isCompact_iff_compactSpace.1 (isCompact_univ_pi (fun _ ↦ isCompact_Icc))
  have hD := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (rectangleCosineMultipliers o l) (rectangleCosineMultipliers_separates o hl)
  have hM : Dense (rectangleCosineMultipliers o l : Set C(localNeumannRectangle o l, ℂ)) := by
    rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, hD]
    rfl
  refine hM.mono (fun f hf ↦ ?_)
  change f ∈ rectangleCosineSpan o l
  have h : f * 1 ∈ rectangleCosineSpan o l := hf 1 (one_mem_rectangleCosineSpan o l)
  simpa only [mul_one] using h

set_option maxHeartbeats 700000 in
private theorem dense_range_span_localNeumannRectangleModeL2 (o : ι → ℝ) {l : ℝ} (hl : 0 < l) :
    Dense (Submodule.span ℂ (range (localNeumannRectangleModeL2 o l)) :
      Set (Lp ℂ 2 (localNeumannRectangleMeasure o l))) := by
  let R := localNeumannRectangle o l
  have hR : IsCompact R := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  let : CompactSpace R := isCompact_iff_compactSpace.1 hR
  let μ := (volume : Measure (ι → ℝ)).comap (Subtype.val : R → (ι → ℝ))
  have hm : MeasurableEmbedding (Subtype.val : R → (ι → ℝ)) := MeasurableEmbedding.subtype_coe hR.measurableSet
  let : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure (ι → ℝ)).comap (Subtype.val : R → (ι → ℝ))) univ < ⊤
    rw [Measure.comap_apply _ hm.injective (fun s hs ↦ hm.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      image_univ, Subtype.range_coe]
    exact hR.measure_lt_top⟩
  let W := Lp ℂ 2 μ
  let P : Lp ℂ 2 (localNeumannRectangleMeasure o l) →ₗᵢ[ℂ] W :=
    Lp.compMeasurePreservingₗᵢ ℂ (Subtype.val : R → (ι → ℝ)) (measurePreserving_subtype_coe hR.measurableSet)
  let T : C(R, ℂ) →L[ℂ] W := ContinuousMap.toLp 2 μ ℂ
  let U := Submodule.span ℂ (range (localNeumannRectangleModeL2 o l))
  let D := rectangleCosineSpan o l
  have hP (k : ι → ℕ) : ∃ c : ℂ, c ≠ 0 ∧ P (localNeumannRectangleModeL2 o l k) = c • T (rectangleCosine o l k) := by
    let a := ∏ j, (Real.sqrt (localNeumannCosineNormSq l (k j)))⁻¹
    have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
      inv_ne_zero (Real.sqrt_pos.2 (localNeumannCosineNormSq_pos hl (k j))).ne'
    refine ⟨(a : ℂ), Complex.ofReal_ne_zero.2 ha, ?_⟩
    apply Lp.ext
    have h₁ : (P (localNeumannRectangleModeL2 o l k) : R → ℂ) =ᵐ[μ]
        fun x ↦ localNeumannRectangleModeL2 o l k x.val :=
      Lp.coeFn_compMeasurePreserving (localNeumannRectangleModeL2 o l k)
        (measurePreserving_subtype_coe (μa := volume) hR.measurableSet)
    have h₂ := (measurePreserving_subtype_coe (μa := volume) hR.measurableSet).quasiMeasurePreserving.ae
      (ae_localNeumannRectangleModeL2 o l k)
    filter_upwards [h₁, h₂, ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (rectangleCosine o l k),
      Lp.coeFn_smul (a : ℂ) (T (rectangleCosine o l k))] with x hx₁ hx₂ hx₃ hx₄
    change (P (localNeumannRectangleModeL2 o l k) : R → ℂ) x = _
    rw [hx₄]
    change _ = (a : ℂ) * T (rectangleCosine o l k) x
    rw [hx₃, hx₁, hx₂]
    simp only [localNeumannRectangleMode, normalizedLocalNeumannCosine, Finset.prod_mul_distrib,
      Complex.ofReal_mul, a, rectangleCosine, unnormalizedRectangleMode, ContinuousMap.coe_mk]
  have hGen (k : ι → ℕ) : T (rectangleCosine o l k) ∈ Submodule.map P.toLinearMap U := by
    obtain ⟨c, hc, he⟩ := hP k
    have hm : P (localNeumannRectangleModeL2 o l k) ∈ Submodule.map P.toLinearMap U :=
      ⟨_, Submodule.subset_span (mem_range_self k), rfl⟩
    rw [he] at hm
    have hh := (Submodule.map P.toLinearMap U).smul_mem c⁻¹ hm
    rwa [inv_smul_smul₀ hc] at hh
  have hInc (g : C(R, ℂ)) (hg : g ∈ D) : T g ∈ Submodule.map P.toLinearMap U := by
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨k, rfl⟩ := hg; exact hGen k
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add g h _ _ hg hh => rw [map_add]; exact Submodule.add_mem _ hg hh
    | smul c g _ hg => rw [map_smul]; exact Submodule.smul_mem _ c hg
  have hD : DenseRange (Subtype.val : D → C(R, ℂ)) := by
    change Dense (range (Subtype.val : D → C(R, ℂ)))
    rw [Subtype.range_coe]
    exact dense_rectangleCosineSpan o hl
  have hTd : DenseRange T := ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  have hDense : Dense (P '' (U : Set (Lp ℂ 2 (localNeumannRectangleMeasure o l)))) := by
    exact (hTd.comp hD T.continuous).mono (by
      rintro w ⟨g, rfl⟩
      exact hInc g g.property)
  rw [dense_iff_closure_eq, P.isometry.isEmbedding.isInducing.closure_eq_preimage_closure_image,
    hDense.closure_eq, preimage_univ]

/-- The actual Lebesgue `L²` space of a Cartesian rectangle has the complete
orthonormal basis of normalized product cosine modes. -/
def localNeumannRectangleHilbertBasis (o : ι → ℝ) {l : ℝ} (hl : 0 < l) :
    HilbertBasis (ι → ℕ) ℂ (Lp ℂ 2 (localNeumannRectangleMeasure o l)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_localNeumannRectangleModeL2 o hl)
    (Submodule.topologicalClosure_eq_top_iff.mp (by
      have h := (dense_range_span_localNeumannRectangleModeL2 o hl).closure_eq
      rw [← Submodule.topologicalClosure_coe] at h
      exact SetLike.coe_injective h))

@[simp] theorem localNeumannRectangleHilbertBasis_apply (o : ι → ℝ) {l : ℝ} (hl : 0 < l) (k : ι → ℕ) :
    localNeumannRectangleHilbertBasis o hl k = localNeumannRectangleModeL2 o l k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k

end

end BoseEinstein



