import BoseEinstein.ExchangeFillingManyChartLowerDiscardMean

/-! A uniform healing-grid cover of the actual wider lower screening collar. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

set_option maxHeartbeats 1350000 in
/-- Three Cartesian translates of the standard collar cover suffice for
the lower screen. The coefficient stays independent of the chart ratio. -/
theorem exists_lowerScreenTorusGridCover (base : Fin 3 → ℝ) {H K : ℝ}
    (hK : 0 < K) (hKH : K ≤ H) :
    ∃ G : Finset (Fin 3 → ℤ), (G.card : ℝ) ≤ 1134 * (Fintype.card C : ℝ) * (H / K) ^ 2 ∧
      ∀ c x, x ∈ exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K →
        ∃ k ∈ G, x ∈ localTorusPositionProject L '' localHalfOpenCube (localGridOrigin base K k) K := by
  let o (c : C) := localTorusPositionLift L (F.physicalOrigin c)
  let shift (d : Option Bool) : ℝ := d.elim 0 (fun b ↦ if b then K else -K)
  let corner (z : C × Option Bool) : Fin 3 → ℝ := fun j ↦ o z.1 j + shift z.2
  obtain ⟨G, hG, hCover⟩ := exists_canonicalExchangeCollarGridCover (Finset.univ : Finset (C × Option Bool)) base corner hK hKH
  have hCard : (G.card : ℝ) ≤ 1134 * (Fintype.card C : ℝ) * (H / K) ^ 2 := by
    refine hG.trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Nat.cast_mul]
    ring
  refine ⟨G, hCard, fun c x hx ↦ ?_⟩
  let v := localExchangeLift L (F.physicalOrigin c) x
  let y := v + o c
  have hv : v ∈ canonicalExchangeCollar H (K / 8) (6 * K) := hx
  have hInset : v ∈ localExchangeInset H 0 := by
    intro i hi
    have ht := hv.1 i hi
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hShift : ∃ d : Option Bool, y - corner (c, d) ∈ canonicalExchangeCollar H 0 (5 * K) := by
    by_cases h₀ : v ∈ canonicalExchangeCollar H 0 (5 * K)
    · refine ⟨none, ?_⟩
      have hV : y - corner (c, none) = v := by funext i; simp [y, corner, shift]
      rwa [hV]
    · have hMiddle (i : Fin 3) : 5 * K < v i ∧ v i < H - 5 * K := by
        exact ⟨lt_of_not_ge (fun h ↦ h₀ ⟨hInset, i, Or.inl h⟩),
          lt_of_not_ge (fun h ↦ h₀ ⟨hInset, i, Or.inr h⟩)⟩
      obtain ⟨i, hi | hi⟩ := hv.2
      · refine ⟨some true, ?_⟩
        have hV (j : Fin 3) : (y - corner (c, some true)) j = v j - K := by
          simp [y, corner, shift]
          ring
        refine ⟨fun j _ ↦ ?_, i, Or.inl ?_⟩
        · change 0 ≤ (y - corner (c, some true)) j ∧ (y - corner (c, some true)) j ≤ H - 0
          rw [hV]
          exact ⟨by linarith [(hMiddle j).1], by linarith [(hMiddle j).2]⟩
        · rw [hV]
          linarith
      · refine ⟨some false, ?_⟩
        have hV (j : Fin 3) : (y - corner (c, some false)) j = v j + K := by
          simp [y, corner, shift]
          ring
        refine ⟨fun j _ ↦ ?_, i, Or.inr ?_⟩
        · change 0 ≤ (y - corner (c, some false)) j ∧ (y - corner (c, some false)) j ≤ H - 0
          rw [hV]
          exact ⟨by linarith [(hMiddle j).1], by linarith [(hMiddle j).2]⟩
        · rw [hV]
          linarith
  obtain ⟨d, hd⟩ := hShift
  obtain ⟨k, hk, hy⟩ := hCover (c, d) (Finset.mem_univ _) (show (0 : ℝ) ≤ 0 from le_rfl) le_rfl y hd
  refine ⟨k, hk, y, hy, ?_⟩
  dsimp only [y, o, v]
  rw [localTorusPositionProject_add, localTorusPositionProject_lift]
  exact localExchangeProject_lift L (F.physicalOrigin c) x

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
