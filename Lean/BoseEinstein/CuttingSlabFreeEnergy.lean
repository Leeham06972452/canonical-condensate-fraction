import BoseEinstein.CuttingDirichletPartitionProduct
import BoseEinstein.CuttingSlabAllocation

/-!
# Finite comparison of a receiving torus with its allocated slabs
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

set_option maxHeartbeats 1700000 in
/-- Filling disjoint slabs with allocated Dirichlet cells gives the sum of
their sector free energies as an upper bound at the exact total number. -/
theorem cuttingSlabFreeEnergy_le {k : ℕ} {I : Fin k → Type*} [∀ j, Fintype (I j)]
    (b : Box) (v : Interaction) (T : Temperature)
    (L : Fin k → SideLength) (width fraction : Fin k → ℝ) (gap : ℝ)
    (hWidth : ∀ j, 0 < width j) (hF : ∀ j, 0 ≤ fraction j) (hTotal : (∑ j, fraction j) ≤ 1)
    (hGap : confinementRange v < gap)
    (hSize : ∀ j, (L j).val ≤ b.side.val / 2 ∧ (L j).val + confinementRange v < b.side.val)
    (particles allocation : ∀ j, I j → ℕ)
    (hCap : ∀ j, (∑ i, allocation j i) ≤ Fintype.card (CuttingSlabGrid b.side.val (fraction j) (L j).val gap))
    (hN : ∑ j, ∑ i, allocation j i * particles j i = b.particles)
    (hZ : ∀ j i, 0 < cuttingDirichletPartitionFunction ⟨particles j i, L j⟩ v (width j) T) :
    0 < interactionPartitionFunction b v T ∧
      canonicalFreeEnergy b v T ≤ ∑ j, ∑ i,
        (allocation j i : ℝ) * cuttingDirichletFreeEnergy ⟨particles j i, L j⟩ v (width j) T := by
  classical
  let S (j : Fin k) := Σ i : I j, Fin (allocation j i)
  let K := Σ j : Fin k, S j
  let B (x : K) : Box := ⟨particles x.1 x.2.1, L x.1⟩
  let W (x : K) := width x.1
  let start := cuttingSlabStart fraction
  have hδ (j : Fin k) : 0 ≤ start j := cuttingSlabStart_nonneg hF j
  have hFit (j : Fin k) : start j + fraction j ≤ 1 := (cuttingSlabStart_add_le_total hF j).trans hTotal
  have hg : 0 < gap := (confinementRange_pos v).trans hGap
  have hPitch (j : Fin k) : 0 < (L j).val + gap := add_pos (L j).property hg
  have hCard (j : Fin k) : Fintype.card (S j) ≤ Fintype.card (CuttingSlabGrid b.side.val (fraction j) (L j).val gap) := by
    simpa only [S, Fintype.card_sigma, Fintype.card_fin] using hCap j
  let g (j : Fin k) : S j ↪ CuttingSlabGrid b.side.val (fraction j) (L j).val gap :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (hCard j))
  let offset (x : K) := cuttingSlabTileOrigin b.side.val (start x.1) (fraction x.1) (L x.1).val gap (g x.1 x.2)
  have hC : Fintype.card (Σ x : K, Fin (B x).particles) = b.particles := by
    rw [Fintype.card_sigma]
    simp only [K, S, B, Fintype.card_fin, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ]
    exact hN
  let e : Fin b.particles ≃ Σ x : K, Fin (B x).particles :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hC])
  have hChart (x : K) (X : Fin 3 → ℝ) (hX : X ∈ cuttingPlacedCube (offset x) (B x).side.val) (j : Fin 3) :
      0 < X j ∧ X j < b.side.val := by
    have h := cuttingSlabTile_chart_bounds b.side.val (start x.1) (fraction x.1) (L x.1).val gap
      b.side.property.le (hδ x.1) (hF x.1) (hFit x.1) (hPitch x.1) (g x.1 x.2) hX j
    exact ⟨by linarith only [hg, h.1], by linarith only [hg, h.2]⟩
  have hBetween : ∀ x y : K, x ≠ y → ∀ X ∈ cuttingPlacedCube (offset x) (B x).side.val,
      ∀ Y ∈ cuttingPlacedCube (offset y) (B y).side.val,
        confinementRange v < torusDistance b.side (fun j ↦ (X j : AddCircle b.side.val)) (fun j ↦ (Y j : AddCircle b.side.val)) := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ hxy X hX Y hY
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact hGap.trans_le (torusDistance_ge_between_cuttingSlabs b.side (hδ j) (hδ j') (hF j) (hF j')
        (hFit j) (hFit j') (cuttingSlabStart_ordered hF hlt) (hPitch j) (hPitch j') (g j i) (g j' i') hX hY)
    · subst j'
      have hDiff : g j i ≠ g j i' := fun h ↦
        hxy (congrArg (fun s : S j ↦ (⟨j, s⟩ : K)) ((g j).injective h))
      exact hGap.trans_le (torusDistance_ge_between_cuttingSlabTiles b.side
        (hδ j) (hF j) (hFit j) (hPitch j) hDiff hX hY)
    · rw [torusDistance_comm]
      exact hGap.trans_le (torusDistance_ge_between_cuttingSlabs b.side (hδ j') (hδ j) (hF j') (hF j)
        (hFit j') (hFit j) (cuttingSlabStart_ordered hF hgt) (hPitch j') (hPitch j) (g j' i') (g j i) hY hX)
  have hW (x : K) : 0 < W x := hWidth x.1
  have hBSize (x : K) : (B x).side.val ≤ b.side.val / 2 ∧ (B x).side.val + confinementRange v < b.side.val :=
    hSize x.1
  have hProd := cuttingDirichlet_partition_product_le b v T B W offset hW e hChart hBSize hBetween
  let Z (x : K) := cuttingDirichletPartitionFunction (B x) v (W x) T
  have hZ' (x : K) : 0 < Z x := hZ x.1 x.2.1
  have hP : 0 < ∏ x, Z x := Finset.prod_pos (fun x _ ↦ hZ' x)
  have hLog := Real.log_le_log hP hProd
  have hFree : canonicalFreeEnergy b v T ≤ ∑ x, cuttingDirichletFreeEnergy (B x) v (W x) T := by
    rw [Real.log_prod (fun x _ ↦ (hZ' x).ne')] at hLog
    have h := mul_le_mul_of_nonpos_left hLog (neg_nonpos.2 T.property.le)
    exact h.trans_eq (Finset.mul_sum _ _ _)
  refine ⟨hP.trans_le hProd, ?_⟩
  simpa only [K, S, B, W, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using hFree

end
end BoseEinstein
