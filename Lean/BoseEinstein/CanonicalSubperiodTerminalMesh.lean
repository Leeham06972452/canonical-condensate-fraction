import BoseEinstein.BelowCriticalTerminalKernel
import BoseEinstein.GoodSiteUniformScales

/-! # Coordinates for the native comparisons on rounded terminal meshes -/

namespace BoseEinstein

open GoodSiteRouting Set

noncomputable section

/-- The terminal-cube grid uses the fine width of the rounded mesh. -/
theorem RoundedCondensateMesh.torusMeshWidth_siteCount {B : ℕ} (hB : 0 < B) {L rNom : ℝ}
    {side : SideLength} (m : RoundedCondensateMesh (B : ℝ) L rNom side.val) :
    torusMeshWidth side m.siteCount = m.fineSide := by
  have hm : 0 < (m.siteCount : ℝ) := Nat.cast_pos.mpr (m.siteCount_pos hB)
  apply (div_eq_iff hm.ne').2
  have hTiling : side.val = (m.siteCount : ℝ) * m.fineSide := by
    simpa only [RoundedCondensateMesh.siteCount, Nat.cast_pow] using m.tiling
  exact hTiling.trans (mul_comm _ _)

/-- The native route depths and the terminal rectangles lie on the same mesh.
The witness period fits inside its coarse blocks. -/
theorem RoundedCondensateMesh.exists_subperiodRouteDepths {B : ℕ} (hB : 0 < B)
    {A K nominal : ℝ} {side : SideLength} (hA : 4 ≤ A) (hNominal : 0 < nominal)
    (hK : (B : ℝ) * nominal < K) (m : RoundedCondensateMesh (B : ℝ) (A * K) nominal side.val) :
    ∃ J : ℕ, m.fineLevel = J + 1 ∧ m.siteCount = B ^ (m.coarseLevel + (J + 1)) ∧
      torusMeshWidth side m.siteCount ∈ Ico nominal ((B : ℝ) * nominal) ∧
      1 ≤ 4 * K / torusMeshWidth side m.siteCount ∧
      4 * K / torusMeshWidth side m.siteCount ≤ (B : ℝ) ^ (J + 1) := by
  obtain ⟨hPeriod, hFit, hFine⟩ := RoundedCondensateMesh.goodSiteRoute_geometry hA hNominal hK m
  have hJ : m.fineLevel = (m.fineLevel - 1) + 1 := by omega
  refine ⟨m.fineLevel - 1, hJ, ?_, ?_⟩
  · unfold RoundedCondensateMesh.siteCount
    rw [← hJ, Nat.add_comm m.fineLevel m.coarseLevel]
  · rw [m.torusMeshWidth_siteCount hB, ← hJ]
    exact ⟨m.fineSide_mem, hPeriod, hFit⟩

end

namespace GoodSiteRouting

open private nextMap_injective from BoseEinstein.GoodSiteRoutingHierarchy

private theorem ancestor_eq_of_agree_below {B : ℕ} {x y : ℕ → Child B} (j : ℕ)
    (h : ∀ k < j, x k = y k) : ancestor x j = ancestor y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ancestor, ancestor, ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)), h j (Nat.lt_succ_self j)]

/-- Each fine site can serve as the terminal address in the actual route sampler. -/
theorem surjective_ancestor {B : ℕ} (hB : 0 < B) (j : ℕ) :
    Function.Surjective (fun x : ℕ → Child B ↦ ancestor x j) := by
  induction j with
  | zero =>
    intro p
    refine ⟨fun _ _ ↦ ⟨0, hB⟩, ?_⟩
    funext k
    apply Fin.ext
    have hpk : (p k).val < 1 := by simpa only [pow_zero] using (p k).isLt
    change 0 = (p k).val
    omega
  | succ j ih =>
    intro p
    have hBij : Function.Bijective (nextPoint B j) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨nextMap_injective B j, ?_⟩
      have hCard (n : ℕ) : Fintype.card (Child n) = n ^ 3 := by simp [Fintype.card_pi]
      rw [Fintype.card_prod, hCard, hCard, hCard, Nat.pow_succ B j, mul_pow]
    obtain ⟨⟨parent, child⟩, hChild⟩ := hBij.surjective p
    obtain ⟨x, hx⟩ := ih parent
    change ancestor x j = parent at hx
    refine ⟨Function.update x j child, ?_⟩
    have hParent : ancestor (Function.update x j child) j = ancestor x j :=
      ancestor_eq_of_agree_below j (fun k hk ↦ Function.update_of_ne hk.ne child x)
    change nextPoint B j (ancestor (Function.update x j child) j, Function.update x j child j) = p
    rw [hParent, hx, Function.update_self, hChild]

end GoodSiteRouting
end BoseEinstein
