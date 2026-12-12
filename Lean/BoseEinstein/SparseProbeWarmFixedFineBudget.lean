import BoseEinstein.SparseProbeWarmTranslatedFineBudget

/-! Fix the two fine-test widths before the physical limits. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open scoped Classical

noncomputable section

/-- The two actual fine-count budgets consumed by the warm retained-root estimate. -/
def SparseProbeWarmFineCountBudgets (L : SideLength) {p : ℕ} (coarse : Finset (Child p))
    {ι : Type*} [Fintype ι] (ν : Measure (ι → Torus L)) (r₀ clearance δ : ℝ) : Prop :=
  let H := torusMeshWidth L p
  let V := (coarse.card : ℝ) * H ^ 3
  let origin (i : coarse) := sparseProbeWarmCoarseOrigin L i.val
  ∃ fine₁ fine₂ : ℕ, 0 < fine₁ ∧ 0 < fine₂ ∧ r₀ ≤ torusMeshWidth L fine₁ ∧
    4 * clearance < torusMeshWidth L fine₂ / 2 ∧
    (∑ i ∈ sparseProbeWarmRelativeFinePatch L H origin fine₁,
      ∫ X, (localMultipleCount (torusMeshCell L i) X : ℝ) ∂ν) ≤ δ / 36 * V ∧
    (∑ i : sparseProbeWarmFineAnchorCells L (n := fine₂) coarse,
      ∫ X, (localMultipleCount (halfShiftedTorusMeshCell L i.val.1 i.val.2) X : ℝ) ∂ν) ≤ δ / 36 * V

set_option maxHeartbeats 1600000 in
/-- After the uniform microscopic constant is fixed, choose a single
nominal width and positive clearance. The two exact fine budgets then
hold on one rounded refinement with the requested numerical errors. -/
theorem exists_sparseProbeWarm_fixedFineCountBudgets {W C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ nominal r₀ clearance : ℝ, 0 < nominal ∧ nominal ≤ 1 ∧ 0 < r₀ ∧ 0 < clearance ∧
      ∀ (L : SideLength) {m p : ℕ} [NeZero m] (coarse : Finset (Child p))
        {ι : Type*} [Fintype ι] (ν : Measure (ι → Torus L)) {K : ℝ},
      1 ≤ K → K ≤ torusMeshWidth L m → torusMeshWidth L m ≤ 2 * K →
      4 * K ≤ torusMeshWidth L p → torusMeshWidth L p ≤ W * K →
      (Pairwise fun i j : coarse ↦ 30 * torusMeshWidth L p ≤
        torusDistance L (torusMeshCenter L i.val) (torusMeshCenter L j.val)) →
      let n := exchangeCoarseMeshSubdivision L m nominal
      (∀ (hn : 0 < n) (z : Torus L) (s : Finset (Child m)), coarse.card ≤ s.card →
        (∑ i ∈ exchangeCoarseMeshRefinement hn s,
          ∫ X, (localMultipleCount (exchangeCoarseTranslatedRegion L z (torusMeshCell L i)) X : ℝ) ∂ν) ≤
          C * nominal ^ 2 * ((s.card : ℝ) * K ^ 3)) →
      SparseProbeWarmFineCountBudgets L coarse ν r₀ clearance δ := by
  let G : ℝ := 8 * (1 + (2 * ⌈5 * W + 1⌉₊ + 1) ^ 3)
  let nominal := min 1 (δ / (36 * (C * G + 1)))
  let r₀ := nominal / 2
  let clearance := nominal / 64
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hD : 0 < 36 * (C * G + 1) := by positivity
  have hl : 0 < nominal := lt_min zero_lt_one (div_pos hδ hD)
  have hl₁ : nominal ≤ 1 := min_le_left _ _
  have hBudget : C * G * nominal ^ 2 ≤ δ / 36 := by
    have hSmall : nominal ≤ δ / (36 * (C * G + 1)) := min_le_right _ _
    have hProduct := (le_div_iff₀ hD).mp hSmall
    have hSq : nominal ^ 2 ≤ nominal := by
      rw [pow_two]
      exact mul_le_of_le_one_right hl.le hl₁
    have h := mul_le_mul_of_nonneg_left hSq (mul_nonneg hC hG)
    nlinarith only [hProduct, h, hl.le]
  refine ⟨nominal, r₀, clearance, hl, hl₁, by positivity, by positivity, ?_⟩
  intro L m p _ coarse ι _ ν K hK hWidth hWidth' hHlo hHhi hSep n hMicro
  obtain ⟨hn, hlo, hhi, _⟩ := exchangeCoarseMeshSubdivision_width L hl (hl₁.trans (hK.trans hWidth))
  have hFine : torusMeshWidth L (m * n) ≤ 1 := hhi.trans hl₁
  have hBounds := sparseProbeWarm_fineCounts_le_of_translatedMicroscopic L hn coarse ν hK hC hWidth hWidth'
    hHlo hHhi hFine hSep (hMicro hn)
  have hV : 0 ≤ (coarse.card : ℝ) * torusMeshWidth L p ^ 3 := by
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg L.property.le (Nat.cast_nonneg _)) 3)
  refine ⟨m * n, m * n, Nat.mul_pos (NeZero.pos m) hn, Nat.mul_pos (NeZero.pos m) hn, hlo, ?_, ?_, ?_⟩
  · dsimp only [clearance]
    linarith only [hl, hlo]
  · exact hBounds.1.trans (mul_le_mul_of_nonneg_right hBudget hV)
  · exact hBounds.2.trans (mul_le_mul_of_nonneg_right hBudget hV)

end
end BoseEinstein
