import BoseEinstein.ExchangeFillingCombinedCollar

/-! The physical union used in the coarse filling and retained-root bounds. -/
namespace BoseEinstein

open Filter MeasureTheory Set

open private exchangeBoxGrid mem_exchangeBoxGrid exchangeFloorInterval_card_le
  from BoseEinstein.CanonicalExchangeCollarGeometry

noncomputable section

/-- The physical union of the coarse exchange cells. -/
def exchangeFillingCoarseRegion {I : Type*} (tori : Finset I) (L : SideLength)
    (corner : I → Torus L) (H : ℝ) : Set (Torus L) :=
  ⋃ i ∈ tori, localExchangeCell L (corner i) H

theorem measurableSet_exchangeFillingCoarseRegion {I : Type*} (tori : Finset I)
    (L : SideLength) (corner : I → Torus L) (H : ℝ) :
    MeasurableSet (exchangeFillingCoarseRegion tori L corner H) :=
  MeasurableSet.biUnion tori.countable_toSet (fun i _ ↦ measurableSet_localExchangeCell L (corner i) H)

/-- The volume in the retained-root normalization equals the number of
disjoint exchanged tori times their volume. -/
theorem volume_real_exchangeFillingCoarseRegion {I : Type*} (tori : Finset I)
    (L : SideLength) (corner : I → Torus L) {H : ℝ} (hH : 0 ≤ H) (hHL : H ≤ L.val)
    (hDisjoint : (tori : Set I).PairwiseDisjoint (fun i ↦ localExchangeCell L (corner i) H)) :
    (volume : Measure (Torus L)).real (exchangeFillingCoarseRegion tori L corner H) =
      (tori.card : ℝ) * H ^ 3 := by
  unfold exchangeFillingCoarseRegion
  rw [measureReal_biUnion_finset hDisjoint (fun i _ ↦ measurableSet_localExchangeCell L (corner i) H)]
  simp only [volume_real_localExchangeCell _ _ hH hHL, Finset.sum_const, nsmul_eq_mul]

private theorem card_exchangeBoxGrid_cube_le (base corner : Fin 3 → ℝ)
    {H K : ℝ} (hK : 0 < K) (hKH : K ≤ H) :
    ((exchangeBoxGrid base K corner (corner + fun _ ↦ H)).card : ℝ) ≤ 27 * (H / K) ^ 3 := by
  let lo := canonicalExchangeGridIndex base K corner
  let hi := canonicalExchangeGridIndex base K (corner + fun _ ↦ H)
  have hH := hK.le.trans hKH
  have hCard (j : Fin 3) : ((Finset.Icc (lo j) (hi j)).card : ℝ) ≤ 3 * (H / K) := by
    have hOrder : (corner j - base j) / K ≤ (corner j + H - base j) / K :=
      div_le_div_of_nonneg_right (sub_le_sub_right (le_add_of_nonneg_right hH) _) hK.le
    have h := exchangeFloorInterval_card_le hOrder
    have hRatio : 1 ≤ H / K := (le_div_iff₀ hK).mpr (by simpa only [one_mul] using hKH)
    change ((Finset.Icc (lo j) (hi j)).card : ℝ) ≤ _ at h
    rw [← sub_div, show corner j + H - base j - (corner j - base j) = H by ring] at h
    linarith only [h, hRatio]
  change ((Fintype.piFinset (fun j ↦ Finset.Icc (lo j) (hi j))).card : ℝ) ≤ _
  rw [Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ ≤ ∏ _ : Fin 3, 3 * (H / K) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun j _ ↦ hCard j)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- All the tested cells fit in a single healing-grid cover with
O(h(H/K)³) cells, independent of seam crossings. -/
theorem exists_exchangeFillingCoarseRegion_gridCover
    {I : Type*} (tori : Finset I) (L : SideLength)
    (base : Fin 3 → ℝ) (corner : I → Torus L)
    {H K : ℝ} (hK : 0 < K) (hKH : K ≤ H) (hKL : K ≤ L.val) :
    ∃ G : Finset (Fin 3 → ℤ), (G.card : ℝ) ≤ 27 * (tori.card : ℝ) * (H / K) ^ 3 ∧
      exchangeFillingCoarseRegion tori L corner H ⊆
        ⋃ j ∈ G, localExchangeCell L (localTorusPositionProject L (localGridOrigin base K j)) K := by
  classical
  let o (i : I) := localTorusPositionLift L (corner i)
  let grid (i : I) := exchangeBoxGrid base K (o i) (o i + fun _ ↦ H)
  let G := tori.biUnion grid
  refine ⟨G, ?_, ?_⟩
  · calc
      (G.card : ℝ) ≤ ∑ i ∈ tori, ((grid i).card : ℝ) := by
        dsimp only [G]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ tori, 27 * (H / K) ^ 3 :=
        Finset.sum_le_sum fun i _ ↦ card_exchangeBoxGrid_cube_le base (o i) hK hKH
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    let y := localExchangeLift L (corner i) x + o i
    have hy (j : Fin 3) : o i j ≤ y j ∧ y j ≤ (o i + (fun _ : Fin 3 ↦ H)) j := by
      have hj := hxi j (mem_univ j)
      change 0 ≤ localExchangeLift L (corner i) x j ∧ localExchangeLift L (corner i) x j < 0 + H at hj
      change o i j ≤ localExchangeLift L (corner i) x j + o i j ∧
        localExchangeLift L (corner i) x j + o i j ≤ o i j + H
      exact ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
    let k := canonicalExchangeGridIndex base K y
    have hk : k ∈ G := Finset.mem_biUnion.mpr ⟨i, hi, mem_exchangeBoxGrid base hK hy⟩
    refine mem_iUnion₂.mpr ⟨k, hk, ?_⟩
    rw [← localTorusPositionProject_image_halfOpenCube _ _ hKL]
    refine ⟨y, mem_canonicalExchangeGridCell base hK y, ?_⟩
    dsimp only [y, o]
    rw [localTorusPositionProject_add, localTorusPositionProject_lift]
    exact localExchangeProject_lift L (corner i) x

/-- The Step 2 healing-grid count controls the actual population available
for the exchange, charging the excess only once. -/
theorem exchangeFilling_physicalCoarseMean_le
    {I : Type*} {B : Box} {v : Interaction} (U : SectorSpectralTrial B v)
    (tori : Finset I) (base : Fin 3 → ℝ) (corner : I → Torus B.side)
    {H K D E u : ℝ} (hK : 0 < K) (hKH : K ≤ H) (hKL : K ≤ B.side.val) (hD : 0 ≤ D)
    (hCoarse : ∀ G : Finset (Fin 3 → ℤ),
      (∫ X, (localNumber (⋃ k ∈ G,
        localExchangeCell B.side (localTorusPositionProject B.side (localGridOrigin base K k)) K) X : ℝ)
        ∂U.exchangePositionMeasure) ≤ D * ((G.card : ℝ) * K ^ 3 + E / u)) :
    (∫ X, (localNumber (exchangeFillingCoarseRegion tori B.side corner H) X : ℝ)
      ∂U.exchangePositionMeasure) ≤ 27 * D * ((tori.card : ℝ) * H ^ 3) + D * (E / u) := by
  obtain ⟨G, hCard, hSub⟩ :=
    exists_exchangeFillingCoarseRegion_gridCover tori B.side base corner hK hKH hKL
  have hQ : MeasurableSet (⋃ k ∈ G,
      localExchangeCell B.side (localTorusPositionProject B.side (localGridOrigin base K k)) K) :=
    MeasurableSet.biUnion G.countable_toSet fun _ _ ↦ measurableSet_localExchangeCell _ _ _
  have hMono := exchange_integral_localNumber_mono
    (measurableSet_exchangeFillingCoarseRegion tori B.side corner H) hQ hSub
    (integrable_const (μ := U.exchangePositionMeasure) (1 : ℝ))
    (Eventually.of_forall fun _ ↦ zero_le_one)
  simp only [mul_one] at hMono
  have hVol := mul_le_mul_of_nonneg_right hCard (pow_nonneg hK.le 3)
  have hId : 27 * (tori.card : ℝ) * (H / K) ^ 3 * K ^ 3 =
      27 * ((tori.card : ℝ) * H ^ 3) := by field_simp [hK.ne']
  rw [hId] at hVol
  apply hMono.trans ((hCoarse G).trans ?_)
  calc
    _ ≤ D * (27 * ((tori.card : ℝ) * H ^ 3) + E / u) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hVol _) hD
    _ = _ := by ring

end
end BoseEinstein
