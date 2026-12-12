import BoseEinstein.CuttingSlabFreeEnergy
import BoseEinstein.CuttingReserveTrial

/-!
# Filling the residual particle number with reserve cells
-/

namespace BoseEinstein

noncomputable section

private structure CuttingSlabEntry where
  side : SideLength
  width : ℝ
  fraction : ℝ
  Sector : Type u
  sectorFintype : Fintype Sector
  particles : Sector → ℕ
  allocation : Sector → ℕ

private def CuttingSlabEntry.cellCount (a : CuttingSlabEntry) : ℕ :=
  letI := a.sectorFintype
  ∑ i, a.allocation i

private def CuttingSlabEntry.particleCount (a : CuttingSlabEntry) : ℕ :=
  letI := a.sectorFintype
  ∑ i, a.allocation i * a.particles i

private def CuttingSlabEntry.freeEnergy (a : CuttingSlabEntry) (v : Interaction) (T : Temperature) : ℝ :=
  letI := a.sectorFintype
  ∑ i, (a.allocation i : ℝ) * cuttingDirichletFreeEnergy ⟨a.particles i, a.side⟩ v a.width T

private def CuttingSlabEntry.positivePartitions (a : CuttingSlabEntry) (v : Interaction) (T : Temperature) : Prop :=
  ∀ i : a.Sector, 0 < cuttingDirichletPartitionFunction ⟨a.particles i, a.side⟩ v a.width T

set_option maxHeartbeats 1250000 in
/-- Append a reserve slab of one-particle cells to the prescribed
multi-particle slabs. -/
theorem cuttingSlabFreeEnergy_le_withReserve {k : ℕ} {I : Fin k → Type*} [∀ j, Fintype (I j)]
    (b : Box) (v : Interaction) (T : Temperature)
    (L : Fin k → SideLength) (width fraction : Fin k → ℝ) (gap : ℝ)
    (hWidth : ∀ j, 0 < width j) (hF : ∀ j, 0 ≤ fraction j)
    (hGap : confinementRange v < gap)
    (hSize : ∀ j, (L j).val ≤ b.side.val / 2 ∧ (L j).val + confinementRange v < b.side.val)
    (particles allocation : ∀ j, I j → ℕ)
    (hCap : ∀ j, (∑ i, allocation j i) ≤ Fintype.card (CuttingSlabGrid b.side.val (fraction j) (L j).val gap))
    (hZ : ∀ j i, 0 < cuttingDirichletPartitionFunction ⟨particles j i, L j⟩ v (width j) T)
    (R : SideLength) (ξ : ℝ) (J : ℕ)
    (hξ : 0 ≤ ξ) (hTotal : (∑ j, fraction j) + ξ ≤ 1)
    (hRSize : R.val ≤ b.side.val / 2 ∧ R.val + confinementRange v < b.side.val)
    (hRCap : J ≤ Fintype.card (CuttingSlabGrid b.side.val ξ R.val gap))
    (hN : (∑ j, ∑ i, allocation j i * particles j i) + J = b.particles) :
    0 < interactionPartitionFunction b v T ∧
      canonicalFreeEnergy b v T ≤ (∑ j, ∑ i,
        (allocation j i : ℝ) * cuttingDirichletFreeEnergy ⟨particles j i, L j⟩ v (width j) T) +
          (J : ℝ) * cuttingDirichletFreeEnergy ⟨1, R⟩ v (R.val / 2) T := by
  let ordinary (j : Fin k) : CuttingSlabEntry :=
    ⟨L j, width j, fraction j, I j, inferInstance, particles j, allocation j⟩
  let reserve : CuttingSlabEntry :=
    ⟨R, R.val / 2, ξ, PUnit, inferInstance, (fun _ ↦ 1), (fun _ ↦ J)⟩
  let entry : Fin (k + 1) → CuttingSlabEntry := Fin.lastCases reserve ordinary
  have hLast : entry (Fin.last k) = reserve := Fin.lastCases_last
  have hPrev (j : Fin k) : entry j.castSucc = ordinary j := Fin.lastCases_castSucc j
  have hw' (j : Fin (k + 1)) : 0 < (entry j).width := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [hLast]
      exact div_pos R.property (by norm_num)
    · rw [hPrev]
      exact hWidth i
  have hF' (j : Fin (k + 1)) : 0 ≤ (entry j).fraction := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [hLast]
      exact hξ
    · rw [hPrev]
      exact hF i
  have hTotal' : (∑ j, (entry j).fraction) ≤ 1 := by
    simpa only [Fin.sum_univ_castSucc, hPrev, hLast, ordinary, reserve] using hTotal
  have hSize' (j : Fin (k + 1)) :
      (entry j).side.val ≤ b.side.val / 2 ∧ (entry j).side.val + confinementRange v < b.side.val := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [hLast]
      exact hRSize
    · rw [hPrev]
      exact hSize i
  have hCap' (j : Fin (k + 1)) : (entry j).cellCount ≤
      Fintype.card (CuttingSlabGrid b.side.val (entry j).fraction (entry j).side.val gap) := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [hLast]
      simpa only [CuttingSlabEntry.cellCount, reserve, Fintype.sum_unique] using hRCap
    · rw [hPrev]
      exact hCap i
  have hN' : (∑ j, (entry j).particleCount) = b.particles := by
    rw [Fin.sum_univ_castSucc]
    simp only [hPrev, hLast]
    simpa only [CuttingSlabEntry.particleCount,
      ordinary, reserve, Fintype.sum_unique, mul_one] using hN
  have hZ' (j : Fin (k + 1)) : (entry j).positivePartitions v T := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [hLast]
      exact fun _ ↦ cuttingDirichletPartitionFunction_pos_singleton R v T
    · rw [hPrev]
      exact hZ i
  have h := @cuttingSlabFreeEnergy_le (k + 1) (fun j ↦ (entry j).Sector)
    (fun j ↦ (entry j).sectorFintype) b v T (fun j ↦ (entry j).side)
    (fun j ↦ (entry j).width) (fun j ↦ (entry j).fraction) gap hw' hF' hTotal' hGap hSize'
    (fun j ↦ (entry j).particles) (fun j ↦ (entry j).allocation) hCap' hN' hZ'
  change 0 < interactionPartitionFunction b v T ∧
    canonicalFreeEnergy b v T ≤ ∑ j, (entry j).freeEnergy v T at h
  rw [Fin.sum_univ_castSucc] at h
  simp only [hPrev, hLast] at h
  simpa only [CuttingSlabEntry.freeEnergy,
    ordinary, reserve, Fintype.sum_unique] using h

end
end BoseEinstein
