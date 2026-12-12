import BoseEinstein.ExchangeCoarseTranslatedFineCover
import BoseEinstein.ExchangeCoarseTranslatedMultiple
import BoseEinstein.SparseProbeWarmRelativeFineBudget

/-! The ordinary and half-shifted native warm fine-count tests share the translated microscopic bound. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

open private halfGridOffset from BoseEinstein.CanonicalCloseShiftedChildMesh

noncomputable section

set_option maxHeartbeats 2300000 in
/-- Both exact fine-count tests for warm quarter replanting follow from
microscopic estimates on all translates of the same healing mesh, with
a constant depending only on the coarse aspect ratio. -/
theorem sparseProbeWarm_fineCounts_le_of_translatedMicroscopic
    (L : SideLength) {m n p : ℕ} [NeZero m] (hn : 0 < n) (coarse : Finset (Child p))
    {ι : Type*} [Fintype ι] (ν : Measure (ι → Torus L))
    {K W C nominal : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hWidth : K ≤ torusMeshWidth L m) (hWidth' : torusMeshWidth L m ≤ 2 * K)
    (hHlo : 4 * K ≤ torusMeshWidth L p) (hHhi : torusMeshWidth L p ≤ W * K)
    (hFine : torusMeshWidth L (m * n) ≤ 1)
    (hSep : Pairwise fun i j : coarse ↦ 30 * torusMeshWidth L p ≤
      torusDistance L (torusMeshCenter L i.val) (torusMeshCenter L j.val))
    (hMicro : ∀ (z : Torus L) (s : Finset (Child m)), coarse.card ≤ s.card →
      (∑ i ∈ exchangeCoarseMeshRefinement hn s,
        ∫ X, (localMultipleCount (exchangeCoarseTranslatedRegion L z (torusMeshCell L i)) X : ℝ) ∂ν) ≤
        C * nominal ^ 2 * ((s.card : ℝ) * K ^ 3)) :
    let H := torusMeshWidth L p
    let V := (coarse.card : ℝ) * H ^ 3
    let G : ℝ := 8 * (1 + (2 * ⌈5 * W + 1⌉₊ + 1) ^ 3)
    let origin (i : coarse) := sparseProbeWarmCoarseOrigin L i.val
    (∑ i ∈ sparseProbeWarmRelativeFinePatch L H origin (m * n),
      ∫ X, (localMultipleCount (torusMeshCell L i) X : ℝ) ∂ν) ≤ C * G * nominal ^ 2 * V ∧
    (∑ i : sparseProbeWarmFineAnchorCells L (n := m * n) coarse,
      ∫ X, (localMultipleCount (halfShiftedTorusMeshCell L i.val.1 i.val.2) X : ℝ) ∂ν) ≤
      C * G * nominal ^ 2 * V := by
  intro H V G origin
  let reference (r : coarse) := torusMeshCenter L r.val
  let A : ℕ := 1 + (2 * ⌈5 * W + 1⌉₊ + 1) ^ 3
  have hG : G = 8 * (A : ℝ) := by dsimp only [G, A]; push_cast; ring
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hH : 1 ≤ H := by linarith only [hK, hHlo]
  have hW : 0 ≤ W := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ H).trans hHhi) hK₀
  have hRef : Pairwise fun r r' : coarse ↦ 2 * torusMeshWidth L m < torusDistance L (reference r) (reference r') := by
    intro r r' hr
    exact (by linarith only [hWidth', hHlo, hK] : 2 * torusMeshWidth L m < 30 * H).trans_le (hSep hr)
  have hVol : K ^ 3 ≤ H ^ 3 := pow_le_pow_left₀ hK₀.le (by linarith only [hK, hHlo]) 3
  have hOrd : ∀ i ∈ sparseProbeWarmRelativeFinePatch L H origin (m * n),
      ∃ r : coarse, ∃ x ∈ exchangeCoarseTranslatedRegion L (0 : Torus L) (torusMeshCell L i),
        ∀ d : Fin 3, dist (reference r d) (x d) ≤ 5 * W * K := by
    intro i hi
    obtain ⟨r, hNear⟩ := sparseProbeWarmRelativeFinePatch_coordinate_le L hH origin hFine hi
    obtain ⟨r', c, x, hx, hx'⟩ := (Finset.mem_filter.mp hi).2
    have hxShift : x ∈ exchangeCoarseTranslatedRegion L (0 : Torus L) (torusMeshCell L i) := by
      simpa [exchangeCoarseTranslatedRegion] using hx'
    refine ⟨r, x, hxShift, fun d ↦ ?_⟩
    have h := hNear x hx' d
    change dist (reference r d) (x d) ≤ 5 * H at h
    exact h.trans (by linarith only [hHhi])
  obtain ⟨s, hCover, hLow, hHigh⟩ := exists_exchangeCoarse_refinement_cover_of_coordinate L hn hK₀ hWidth
    (R := 5 * W) (by positivity) reference hRef 0 _ hOrd
  have hLow' : coarse.card ≤ s.card := by simpa only [Fintype.card_coe] using hLow
  have hHigh' : (s.card : ℝ) ≤ (A : ℝ) * (coarse.card : ℝ) := by
    rw [Fintype.card_coe] at hHigh
    exact_mod_cast hHigh
  constructor
  · have hUpper := hMicro 0 s hLow'
    simp only [exchangeCoarseTranslatedRegion, sub_zero] at hUpper
    refine (Finset.sum_le_sum_of_subset_of_nonneg hCover (fun _ _ _ ↦ integral_nonneg
      fun _ ↦ Nat.cast_nonneg _)).trans (hUpper.trans ?_)
    have hScale := mul_le_mul hHigh' hVol (pow_nonneg hK₀.le _) (by positivity)
    have hAdd := mul_le_mul_of_nonneg_left hScale (show 0 ≤ C * nominal ^ 2 by positivity)
    have hEight : (A : ℝ) ≤ G := by
      rw [hG]
      nlinarith only [Nat.cast_nonneg (α := ℝ) A]
    refine hAdd.trans ?_
    calc
      _ = C * (A : ℝ) * nominal ^ 2 * V := by dsimp only [V]; ring
      _ ≤ _ := by gcongr
  · let I : Finset ((Fin 3 → Bool) × Child (m * n)) :=
      Finset.univ.filter fun i ↦ ∃ r ∈ coarse, (halfShiftedTorusMeshCell L i.1 i.2 ∩ sparseProbeGuard L r).Nonempty
    let children (shift : Fin 3 → Bool) := Finset.univ.filter fun i ↦ (shift, i) ∈ I
    let z (shift : Fin 3 → Bool) : Torus L := fun j ↦
      (halfGridOffset (torusMeshWidth L (m * n)) (shift j) : AddCircle L.val)
    have hShift (shift : Fin 3 → Bool) : ∃ s : Finset (Child m),
        children shift ⊆ exchangeCoarseMeshRefinement hn s ∧ coarse.card ≤ s.card ∧ s.card ≤ A * coarse.card := by
      have hNear : ∀ i ∈ children shift,
          ∃ r : coarse, ∃ x ∈ exchangeCoarseTranslatedRegion L (z shift) (torusMeshCell L i),
            ∀ d : Fin 3, dist (reference r d) (x d) ≤ 5 * W * K := by
        intro i hi
        obtain ⟨r, hr, x, hx, hx'⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
        refine ⟨⟨r, hr⟩, x, hx, fun d ↦ ?_⟩
        have h := hx' d
        change dist (reference ⟨r, hr⟩ d) (x d) ≤ 3 * H / 2 at h
        exact h.trans (by linarith only [hH, hHhi])
      obtain ⟨s, hCover, hLow, hHigh⟩ := exists_exchangeCoarse_refinement_cover_of_coordinate L hn hK₀ hWidth
        (R := 5 * W) (by positivity) reference hRef (z shift) _ hNear
      exact ⟨s, hCover, by simpa only [Fintype.card_coe] using hLow,
        by simpa only [Fintype.card_coe, A] using hHigh⟩
    choose parent hParent hLow hHigh using hShift
    have hParent' (i : (Fin 3 → Bool) × Child (m * n)) (hi : i ∈ I) :
        shiftedMeshParent hn i.2 ∈ parent i.1 :=
      (Finset.mem_filter.mp (hParent i.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))).2
    have hMicro' (d : Fin 3 → Bool) :
        1 * (∑ i ∈ exchangeCoarseMeshRefinement hn (parent d),
          ∫ X, (localMultipleCount (halfShiftedTorusMeshCell L d i) X : ℝ) ∂ν) ≤
          C * nominal ^ 2 * ((parent d).card : ℝ) * K ^ 3 := by
      rw [one_mul, show C * nominal ^ 2 * ((parent d).card : ℝ) * K ^ 3 =
        C * nominal ^ 2 * (((parent d).card : ℝ) * K ^ 3) by ring]
      simp_rw [halfShiftedTorusMeshCell_eq_exchangeCoarseTranslatedRegion]
      exact hMicro (z d) (parent d) (hLow d)
    have h := exchangeCoarse_sum_halfShiftedMultiple_le_of_refinement L hn ν I parent hParent' zero_le_one hMicro'
    simp only [one_mul] at h
    have hSum : (∑ i ∈ I, ∫ X, (localMultipleCount (halfShiftedTorusMeshCell L i.1 i.2) X : ℝ) ∂ν) =
        ∑ i : sparseProbeWarmFineAnchorCells L (n := m * n) coarse,
          ∫ X, (localMultipleCount (halfShiftedTorusMeshCell L i.val.1 i.val.2) X : ℝ) ∂ν := by
      apply Finset.sum_subtype
      intro i
      simp [I]
    rw [hSum] at h
    refine h.trans ?_
    have hCard : (∑ d : Fin 3 → Bool, ((parent d).card : ℝ)) ≤ G * (coarse.card : ℝ) := by
      calc
        _ ≤ ∑ _d : Fin 3 → Bool, (A : ℝ) * (coarse.card : ℝ) := Finset.sum_le_sum fun d _ ↦ by
          exact_mod_cast hHigh d
        _ = _ := by
          rw [hG]
          simp [nsmul_eq_mul]
          ring
    have hScale := mul_le_mul hCard hVol (pow_nonneg hK₀.le _) (by positivity)
    have hCombined := mul_le_mul_of_nonneg_left hScale (show 0 ≤ C * nominal ^ 2 by positivity)
    calc
      _ = C * nominal ^ 2 * ((∑ d : Fin 3 → Bool, ((parent d).card : ℝ)) * K ^ 3) := by ring
      _ ≤ _ := hCombined
      _ = _ := by dsimp only [V]; ring

end
end BoseEinstein
