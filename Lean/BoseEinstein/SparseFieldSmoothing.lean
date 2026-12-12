import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Summing the sparse-field smoothing estimate

The coarse mass estimate is applied to the layers of the cube multiplicities.
Within each layer a coarse cube is used once. The volume term is counted once
per probe, while the excess energy term is counted once per layer.
-/

namespace BoseEinstein

open MeasureTheory Set Function
open scoped ENNReal BigOperators

noncomputable section

/-- Sum a coarse count estimate over a family of cubes with bounded multiplicity. -/
theorem sparseField_sum_cubeMass_le {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (cube : I → C) (mass : C → ℝ≥0∞) (overlap : ℕ) (cellVolume energy : ℝ≥0∞)
    (hOverlap : ∀ c : C, ((Finset.univ : Finset I).filter (fun i ↦ cube i = c)).card ≤ overlap)
    (hCoarse : ∀ s : Finset C, s.card ≤ Fintype.card I →
      (∑ c ∈ s, mass c) ≤ (s.card : ℝ≥0∞) * cellVolume + energy) :
    (∑ i, mass (cube i)) ≤ (Fintype.card I : ℝ≥0∞) * cellVolume +
      (overlap : ℝ≥0∞) * energy := by
  classical
  let load (c : C) := ((Finset.univ : Finset I).filter (fun i ↦ cube i = c)).card
  let layer (k : ℕ) := (Finset.univ : Finset C).filter (fun c ↦ k < load c)
  have hLayer (k : ℕ) : (layer k).card ≤ Fintype.card I := by
    have hSubset : layer k ⊆ (Finset.univ : Finset I).image cube := by
      intro c hc
      have hpos : 0 < load c := Nat.zero_le k |>.trans_lt (Finset.mem_filter.mp hc).2
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    exact (Finset.card_le_card hSubset).trans
      (by simpa only [Finset.card_univ] using Finset.card_image_le (s := Finset.univ) (f := cube))
  have hLayers (weight : C → ℝ≥0∞) :
      (∑ k ∈ Finset.range overlap, ∑ c ∈ layer k, weight c) = ∑ i, weight (cube i) := by
    calc
      _ = ∑ k ∈ Finset.range overlap, ∑ c : C, if k < load c then weight c else 0 := by
        simp only [layer, Finset.sum_filter]
      _ = ∑ c : C, ∑ k ∈ Finset.range overlap, if k < load c then weight c else 0 :=
        Finset.sum_comm
      _ = ∑ c : C, ∑ i ∈ Finset.univ.filter (fun i ↦ cube i = c), weight (cube i) := by
        apply Finset.sum_congr rfl
        intro c _
        have hRange : (Finset.range overlap).filter (fun k ↦ k < load c) =
            Finset.range (load c) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨And.right, fun hk ↦ ⟨hk.trans_le (hOverlap c), hk⟩⟩
        rw [← Finset.sum_filter, hRange, Finset.sum_const, Finset.card_range]
        symm
        calc
          _ = ∑ _i ∈ Finset.univ.filter (fun i ↦ cube i = c), weight c := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [(Finset.mem_filter.mp hi).2]
          _ = _ := by rw [Finset.sum_const]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  calc
    _ = ∑ k ∈ Finset.range overlap, ∑ c ∈ layer k, mass c := (hLayers mass).symm
    _ ≤ ∑ k ∈ Finset.range overlap, ((∑ _c ∈ layer k, cellVolume) + energy) := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [Finset.sum_const, nsmul_eq_mul] using hCoarse (layer k) (hLayer k)
    _ = (∑ _i : I, cellVolume) + (overlap : ℝ≥0∞) * energy := by
      rw [Finset.sum_add_distrib, hLayers (fun _ ↦ cellVolume)]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- A partition into measurable cells reduces one spatial convolution to its
cell masses, using a uniform kernel bound on each cell. -/
theorem sparseField_lintegral_kernel_le_cells {X C : Type*} [MeasurableSpace X] [Fintype C]
    (μ : Measure X) (Q : C → Set X) (hQ : ∀ c, MeasurableSet (Q c))
    (hDisjoint : Pairwise (Disjoint on Q)) (hCover : ⋃ c, Q c = univ)
    (density kernel : X → ℝ≥0∞) (hDensity : Measurable density) (bound : C → ℝ≥0∞)
    (hKernel : ∀ c y, y ∈ Q c → kernel y ≤ bound c) :
    (∫⁻ y, kernel y * density y ∂μ) ≤
      ∑ c, bound c * ∫⁻ y in Q c, density y ∂μ := by
  calc
    _ = ∫⁻ y in ⋃ c, Q c, kernel y * density y ∂μ := by
      rw [hCover, Measure.restrict_univ]
    _ = ∑ c, ∫⁻ y in Q c, kernel y * density y ∂μ := by
      rw [lintegral_iUnion hQ hDisjoint, tsum_fintype]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      rw [← lintegral_const_mul _ hDensity]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hQ c)] with y hy
      exact mul_le_mul' (hKernel c y hy) le_rfl

private theorem sparseField_sum_offsetMass_le {I C M : Type*}
    [Fintype I] [Fintype C] [Fintype M] [DecidableEq C]
    (mass : C → ℝ≥0∞) (cube : I → M ≃ C) (bound : M → ℝ≥0∞)
    (overlap : ℕ) (cellVolume energy : ℝ≥0∞)
    (hOverlap : ∀ m c, ((Finset.univ : Finset I).filter (fun i ↦ cube i m = c)).card ≤ overlap)
    (hCoarse : ∀ s : Finset C, s.card ≤ Fintype.card I →
      (∑ c ∈ s, mass c) ≤ (s.card : ℝ≥0∞) * cellVolume + energy) :
    (∑ i, ∑ m, bound m * mass (cube i m)) ≤
      (∑ m, bound m) * ((Fintype.card I : ℝ≥0∞) * cellVolume + (overlap : ℝ≥0∞) * energy) := by
  calc
    _ = ∑ m, bound m * ∑ i, mass (cube i m) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun m _ ↦ mul_le_mul' le_rfl
        (sparseField_sum_cubeMass_le (fun i ↦ cube i m) mass overlap cellVolume energy
          (hOverlap m) hCoarse)

private theorem sparseField_lintegral_kernel_le_offsets {X C M : Type*} [MeasurableSpace X]
    [Fintype C] [Fintype M] (μ : Measure X) (Q : C → Set X) (hQ : ∀ c, MeasurableSet (Q c))
    (hDisjoint : Pairwise (Disjoint on Q)) (hCover : ⋃ c, Q c = univ)
    (density kernel : X → ℝ≥0∞) (hDensity : Measurable density)
    (cube : M ≃ C) (bound : M → ℝ≥0∞)
    (hKernel : ∀ m y, y ∈ Q (cube m) → kernel y ≤ bound m) :
    (∫⁻ y, kernel y * density y ∂μ) ≤
      ∑ m, bound m * ∫⁻ y in Q (cube m), density y ∂μ := by
  have h := sparseField_lintegral_kernel_le_cells μ Q hQ hDisjoint hCover
    density kernel hDensity (bound ∘ cube.symm)
    (fun c y hy ↦ hKernel (cube.symm c) y (by simpa using hy))
  refine h.trans_eq ?_
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    (cube.sum_comp (fun c ↦ bound (cube.symm c) * ∫⁻ y in Q c, density y ∂μ)).symm

/-- Sum the convolution bound over the probe centers. For a fixed
displacement, the corresponding cells have bounded overlap. -/
theorem sparseField_sum_kernel_le {X I C M : Type*} [MeasurableSpace X]
    [Fintype I] [Fintype C] [Fintype M] [DecidableEq C]
    (μ : Measure X) (Q : C → Set X) (hQ : ∀ c, MeasurableSet (Q c))
    (hDisjoint : Pairwise (Disjoint on Q)) (hCover : ⋃ c, Q c = univ)
    (density : X → ℝ≥0∞) (hDensity : Measurable density)
    (kernel : I → X → ℝ≥0∞) (cube : I → M ≃ C) (bound : M → ℝ≥0∞)
    (overlap : ℕ) (cellVolume energy : ℝ≥0∞)
    (hKernel : ∀ i m y, y ∈ Q (cube i m) → kernel i y ≤ bound m)
    (hOverlap : ∀ m c, ((Finset.univ : Finset I).filter (fun i ↦ cube i m = c)).card ≤ overlap)
    (hCoarse : ∀ s : Finset C, s.card ≤ Fintype.card I →
      (∑ c ∈ s, ∫⁻ y in Q c, density y ∂μ) ≤
        (s.card : ℝ≥0∞) * cellVolume + energy) :
    (∑ i, ∫⁻ y, kernel i y * density y ∂μ) ≤
      (∑ m, bound m) * ((Fintype.card I : ℝ≥0∞) * cellVolume + (overlap : ℝ≥0∞) * energy) := by
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    sparseField_lintegral_kernel_le_offsets μ Q hQ hDisjoint hCover density (kernel i)
      hDensity (cube i) bound (hKernel i)).trans ?_
  exact sparseField_sum_offsetMass_le (fun c ↦ ∫⁻ y in Q c, density y ∂μ)
    cube bound overlap cellVolume energy hOverlap hCoarse

/-- Integrating the smoothing inequality on the small probe regions.
Here `probeMass` can include the strength of the field, the kernel bound
is uniform over a probe region, and `J` indexes the sectors left after
path removal. -/
theorem sparseField_sum_probeMass_le {X I C M J : Type*} [MeasurableSpace X]
    [Fintype I] [Fintype C] [Fintype M] [Fintype J] [DecidableEq C]
    (μ ν : Measure X) (Q : C → Set X) (hQ : ∀ c, MeasurableSet (Q c))
    (hDisjoint : Pairwise (Disjoint on Q)) (hCover : ⋃ c, Q c = univ)
    (probe : I → Set X) (hProbe : ∀ i, MeasurableSet (probe i))
    (ρ : X → ℝ≥0∞) (density : J → X → ℝ≥0∞) (hDensity : ∀ j, Measurable (density j))
    (kernel : X → X → ℝ≥0∞) (cube : I → M ≃ C) (bound : M → ℝ≥0∞)
    (overlap : ℕ) (cellVolume probeMass base gain : ℝ≥0∞) (energy : J → ℝ≥0∞)
    (hProbeMass : ∀ i, ν (probe i) ≤ probeMass)
    (hSmooth : ∀ i x, x ∈ probe i →
      ρ x ≤ base + gain * ∑ j, ∫⁻ y, kernel x y * density j y ∂μ)
    (hKernel : ∀ i x, x ∈ probe i →
      ∀ m y, y ∈ Q (cube i m) → kernel x y ≤ bound m)
    (hOverlap : ∀ m c, ((Finset.univ : Finset I).filter (fun i ↦ cube i m = c)).card ≤ overlap)
    (hCoarse : ∀ j s, s.card ≤ Fintype.card I →
      (∑ c ∈ s, ∫⁻ y in Q c, density j y ∂μ) ≤
        (s.card : ℝ≥0∞) * cellVolume + energy j) :
    (∑ i, ∫⁻ x in probe i, ρ x ∂ν) ≤ probeMass *
      ((Fintype.card I : ℝ≥0∞) * base + gain * (∑ m, bound m) *
        ∑ j, ((Fintype.card I : ℝ≥0∞) * cellVolume + (overlap : ℝ≥0∞) * energy j)) := by
  let mass (j : J) (c : C) := ∫⁻ y in Q c, density j y ∂μ
  let shell (i : I) (j : J) := ∑ m, bound m * mass j (cube i m)
  have hOne (i : I) :
      (∫⁻ x in probe i, ρ x ∂ν) ≤ probeMass * (base + gain * ∑ j, shell i j) := by
    calc
      _ ≤ ∫⁻ _x in probe i, base + gain * ∑ j, shell i j ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hProbe i)] with x hx
        refine (hSmooth i x hx).trans (add_le_add_right (mul_le_mul' le_rfl ?_) _)
        exact Finset.sum_le_sum fun j _ ↦
          sparseField_lintegral_kernel_le_offsets μ Q hQ hDisjoint hCover
            (density j) (kernel x) (hDensity j) (cube i) bound (hKernel i x hx)
      _ = ν (probe i) * (base + gain * ∑ j, shell i j) := by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ _ := mul_le_mul' (hProbeMass i) le_rfl
  have hSum : (∑ i, ∑ j, shell i j) ≤ (∑ m, bound m) *
      ∑ j, ((Fintype.card I : ℝ≥0∞) * cellVolume + (overlap : ℝ≥0∞) * energy j) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ sparseField_sum_offsetMass_le (mass j)
      cube bound overlap cellVolume (energy j) hOverlap (hCoarse j)
  calc
    _ ≤ ∑ i, probeMass * (base + gain * ∑ j, shell i j) := Finset.sum_le_sum fun i _ ↦ hOne i
    _ = probeMass * ((Fintype.card I : ℝ≥0∞) * base + gain * ∑ i, ∑ j, shell i j) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc gain]
      exact mul_le_mul' le_rfl (add_le_add_right (mul_le_mul' le_rfl hSum) _)

/-- Sum essential suprema over probe regions under the Gaussian cell bounds.
The pointwise estimate on each probe may hold only almost everywhere. -/
theorem sparseField_sum_essSup_le {X I C M J : Type*} [MeasurableSpace X]
    [Fintype I] [Fintype C] [Fintype M] [Fintype J] [DecidableEq C]
    (μ ν : Measure X) (Q : C → Set X) (hQ : ∀ c, MeasurableSet (Q c))
    (hDisjoint : Pairwise (Disjoint on Q)) (hCover : ⋃ c, Q c = univ)
    (probe : I → Set X) (hProbe : ∀ i, MeasurableSet (probe i))
    (ρ : X → ℝ≥0∞) (density : J → X → ℝ≥0∞) (hDensity : ∀ j, Measurable (density j))
    (kernel : X → X → ℝ≥0∞) (cube : I → M ≃ C) (bound : M → ℝ≥0∞)
    (overlap : ℕ) (cellVolume base gain : ℝ≥0∞) (energy : J → ℝ≥0∞)
    (hSmooth : ∀ i, ∀ᵐ x ∂(ν.restrict (probe i)),
      ρ x ≤ base + gain * ∑ j, ∫⁻ y, kernel x y * density j y ∂μ)
    (hKernel : ∀ i x, x ∈ probe i →
      ∀ m y, y ∈ Q (cube i m) → kernel x y ≤ bound m)
    (hOverlap : ∀ m c, ((Finset.univ : Finset I).filter (fun i ↦ cube i m = c)).card ≤ overlap)
    (hCoarse : ∀ j s, s.card ≤ Fintype.card I →
      (∑ c ∈ s, ∫⁻ y in Q c, density j y ∂μ) ≤ (s.card : ℝ≥0∞) * cellVolume + energy j) :
    (∑ i, essSup ρ (ν.restrict (probe i))) ≤
      (Fintype.card I : ℝ≥0∞) * base + gain * (∑ m, bound m) *
        ∑ j, ((Fintype.card I : ℝ≥0∞) * cellVolume + (overlap : ℝ≥0∞) * energy j) := by
  let mass (j : J) (c : C) := ∫⁻ y in Q c, density j y ∂μ
  let shell (i : I) (j : J) := ∑ m, bound m * mass j (cube i m)
  have hOne (i : I) : essSup ρ (ν.restrict (probe i)) ≤ base + gain * ∑ j, shell i j := by
    refine essSup_le_of_ae_le _ ?_ Filter.isCobounded_le_of_bot
    filter_upwards [ae_restrict_mem (hProbe i), hSmooth i] with x hx hle
    refine hle.trans (add_le_add_right (mul_le_mul' le_rfl ?_) _)
    exact Finset.sum_le_sum fun j _ ↦
      sparseField_lintegral_kernel_le_offsets μ Q hQ hDisjoint hCover
        (density j) (kernel x) (hDensity j) (cube i) bound (hKernel i x hx)
  have hSum : (∑ i, ∑ j, shell i j) ≤ (∑ m, bound m) *
      ∑ j, ((Fintype.card I : ℝ≥0∞) * cellVolume + (overlap : ℝ≥0∞) * energy j) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ sparseField_sum_offsetMass_le (mass j)
      cube bound overlap cellVolume (energy j) hOverlap (hCoarse j)
  calc
    _ ≤ ∑ i, (base + gain * ∑ j, shell i j) := Finset.sum_le_sum fun i _ ↦ hOne i
    _ = (Fintype.card I : ℝ≥0∞) * base + gain * ∑ i, ∑ j, shell i j := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc gain]
      exact add_le_add_right (mul_le_mul' le_rfl hSum) _

end
end BoseEinstein

