import BoseEinstein.SparseProbeQuarterCoarseSupply

/-! The physical old-root supply on a balanced assignment of targets to coarse sources. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

/-- A root belongs to at most one coarse source and therefore occurs at most
once per copy of that source in the balanced list. -/
theorem sum_quarterCoarseSourceIndicator_le_copies {m : ℕ} (S : Finset (Child m))
    {I X : Type*} [Fintype I] (home : Child m → I) (D : I → Set X)
    (hDisj : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (copies : ℕ) (hCopies : ∀ j, (S.filter (fun i ↦ home i = j)).card = copies) (x : X) :
    (∑ i ∈ S, (D (home i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ≤ copies := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := home) (t := Finset.univ)
    (fun i _ ↦ Finset.mem_univ (home i)) (fun i ↦ (D (home i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)]
  have hFibre (j : I) : (∑ i ∈ S.filter (fun i ↦ home i = j),
      (D (home i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) =
      (copies : ℝ≥0∞) * (D j).indicator (fun _ ↦ 1) x := by
    calc
      _ = ∑ _i ∈ S.filter (fun i ↦ home i = j), (D j).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by rw [Finset.sum_const, hCopies, nsmul_eq_mul]
  simp_rw [hFibre, ← Finset.mul_sum]
  apply mul_le_of_le_one_right' <| show (∑ j, (D j).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ≤ 1 from ?_
  by_cases h : ∃ j, x ∈ D j
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · rw [indicator_of_mem hj]
    · intro k _ hkj
      exact indicator_of_notMem (fun hk ↦ Set.disjoint_left.mp (hDisj hkj) hk hj) _
    · simp
  · exact (Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hj ↦ h ⟨j, hj⟩) _).le.trans zero_le_one

/-- Decompose the normalized marked mean by target, with the physical tilt held fixed. -/
theorem quarterRetainedRootMean_eq_sum_singleton
    (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (S : Finset (Child m)) (w : Torus b.side → ℝ)
    (old : QuarterRetainedOldTest b (m := m)) (F : QuarterRetainedExteriorWeight b (m := m)) :
    quarterRetainedRootMean b v T l ht S w old F =
      ∑ i ∈ S, quarterRetainedRootMean b v T l ht {i} w old F := by
  unfold quarterRetainedRootMean
  dsimp only
  simp only [Finset.sum_singleton, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm (s := S)]

/-- If each coarse source has the same number of targets, the unfiltered
marked mean includes exactly that multiplicity of its physical cut mass. -/
theorem quarterRetainedRootMean_balanced_eq_coarseCutMass
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (hClock : l + t = T.val⁻¹ / 2)
    {m : ℕ} (S : Finset (Child m)) {I : Type*} [Fintype I] (home : Child m → I)
    (D : I → Set (Torus b.side)) (hD : ∀ j, MeasurableSet (D j))
    (hDisj : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (copies : ℕ) (hCopies : ∀ j, (S.filter (fun i ↦ home i = j)).card = copies)
    {w : Torus b.side → ℝ} (hw : Measurable w) {M : ℝ} (hwM : ∀ x, |w x| ≤ M) :
    quarterRetainedRootMean b v T l ht S w
      (fun _ _ root i ↦ staticProbeRootProbeIndicator b root (D (home i)))
      (fun _ _ _ _ _ ↦ 1) =
    (copies : ℝ≥0∞) * ∫⁻ x in ⋃ j, D j, canonicalStaticFieldCutOneBodyDensity b v T w (-1) x := by
  let ρ := canonicalStaticFieldCutOneBodyDensity b v T w (-1)
  let mass (j : I) := ∫⁻ x in D j, ρ x
  rw [quarterRetainedRootMean_eq_sum_singleton]
  have hSingle (i : Child m) :
      quarterRetainedRootMean b v T l ht {i} w
        (fun _ _ root k ↦ staticProbeRootProbeIndicator b root (D (home k)))
        (fun _ _ _ _ _ ↦ 1) = mass (home i) := by
    have hOne : (↑({i} : Finset (Child m)) : Set (Child m)).PairwiseDisjoint (D ∘ home) := by
      intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact (hxy (hx.trans hy.symm)).elim
    simpa only [mass, ρ, Finset.mem_singleton, iUnion_iUnion_eq_left, Function.comp_apply] using
      quarterRetainedRootMean_coarse_eq_cutMass b v T hZ hl ht hClock {i} (D ∘ home)
        (fun k _ ↦ hD (home k)) hOne hw hwM
  simp_rw [hSingle]
  rw [← Finset.sum_fiberwise_of_maps_to (g := home) (t := Finset.univ)
    (fun i _ ↦ Finset.mem_univ (home i)) (fun i ↦ mass (home i))]
  have hFibre (j : I) : (∑ i ∈ S.filter (fun i ↦ home i = j), mass (home i)) =
      (copies : ℝ≥0∞) * mass j := by
    calc
      _ = ∑ _i ∈ S.filter (fun i ↦ home i = j), mass j := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by rw [Finset.sum_const, hCopies, nsmul_eq_mul]
  simp_rw [hFibre, ← Finset.mul_sum]
  congr 1
  exact (tsum_fintype mass).symm.trans (lintegral_iUnion hD hDisj ρ).symm

end
end BoseEinstein
