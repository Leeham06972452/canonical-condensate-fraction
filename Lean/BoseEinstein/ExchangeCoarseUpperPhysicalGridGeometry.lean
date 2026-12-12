import BoseEinstein.ExchangeCoarseUpperPhysicalGridBoundary

/-! Align the actual upper exchange chart with every physical refined cell. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal

open private localExchangeLift_mem_iff_positionLift_sub_mem from BoseEinstein.ExchangeCoarseUpperPlateauGeometry

noncomputable section

/-- The corner of the physical (5K) chart centered on the chosen coarse cell. -/
def exchangeUpperPhysicalChartCorner (L : SideLength) {m : ℕ} (K : ℝ) (c : Child m) : Torus L :=
  localTorusPositionProject L
    (fun j ↦ torusMeshWidth L m * ((c j).val : ℝ) - (5 * K - torusMeshWidth L m) / 2)

/-- The physical native chart subcell agrees almost everywhere with the actual
refined canonical mesh cell carrying that parent and local child. -/
theorem exchangeUpperPhysicalChart_subcell_ae_eq
    (L : SideLength) {m n : ℕ} [NeZero m] (hn : 0 < n)
    {K : ℝ} (hK : 0 < K) (hL : 5 * K ≤ L.val) (hWidth : torusMeshWidth L m ≤ 2 * K)
    (i : Child (m * n)) :
    let c := shiftedMeshParent hn i
    let j := shiftedMeshChild hn i
    let d := torusMeshWidth L m
    let l := torusMeshWidth L (m * n)
    let k := (localSubdivisionIndex n j : Fin 3 → ℤ)
    localExchangeLift L (exchangeUpperPhysicalChartCorner L K c) ⁻¹'
      exchangeUpperPlateauSubcell K d l k =ᵐ[(volume : Measure (Torus L))] torusMeshCell L i := by
  intro c j d l k
  let a : Fin 3 → ℝ := fun z ↦ d * ((c z).val : ℝ) - (5 * K - d) / 2
  let P := exchangeUpperPlateauSubcell K d l k
  have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  have hmn := Nat.mul_pos (NeZero.pos m) hn
  have hl : 0 < l := div_pos L.property (Nat.cast_pos.mpr hmn)
  have hLn : l * (m * n : ℕ) = L.val := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hmn.ne')
  have hLd : l * (n : ℝ) = d := by
    dsimp only [l, d, torusMeshWidth]
    rw [Nat.cast_mul, ← div_div, div_mul_cancel₀ _ hn₀]
  have hk : k ∈ localSubdivisionFinset n := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hOrigin (z : Fin 3) :
      localGridOrigin (fun _ ↦ (5 * K - d) / 2) l k z + a z = l * ((i z).val : ℝ) := by
    have hc : (i z).val = n * (c z).val + (j z).val := by
      exact (Nat.mod_add_div (i z).val n).symm.trans (Nat.add_comm _ _)
    have hkz : (k z : ℝ) = ((j z).val : ℝ) := by
      dsimp only [k, localSubdivisionIndex]
      rfl
    unfold localGridOrigin
    rw [hkz, hc, Nat.cast_add, Nat.cast_mul]
    unfold a
    rw [← hLd]
    ring
  have hP : P ⊆ localHalfOpenCube 0 L.val := fun _ hx ↦
    localExchange_cube_subset hL (localExchangeInset_subset (by positivity : 0 < 3 * K / 2)
      (exchangeUpperPlateauSubcell_subset_inset hl hWidth hLd hk hx))
  have hShift (x : Fin 3 → ℝ) (hx : x ∈ P) : x + a ∈ localHalfOpenCube 0 L.val := by
    intro z hz
    have hX := hx z hz
    have hO := hOrigin z
    have hEnd : l * ((i z).val : ℝ) + l ≤ L.val := by
      have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_of_lt (i z).isLt)) hl.le
      rw [Nat.cast_succ, mul_add, mul_one, hLn] at h
      exact h
    change localGridOrigin (fun _ ↦ (5 * K - d) / 2) l k z ≤ x z ∧
      x z < localGridOrigin (fun _ ↦ (5 * K - d) / 2) l k z + l at hX
    change 0 ≤ x z + a z ∧ x z + a z < 0 + L.val
    exact ⟨by linarith only [hX.1, hO, mul_nonneg hl.le (Nat.cast_nonneg (α := ℝ) (i z).val)],
      by linarith only [hX.2, hO, hEnd]⟩
  have hRel : localExchangeLift L (exchangeUpperPhysicalChartCorner L K c) ⁻¹' P =
      localTorusPositionLift L ⁻¹' localHalfOpenCube (fun z ↦ l * ((i z).val : ℝ)) l := by
    ext x
    change localExchangeLift L (localTorusPositionProject L a) x ∈ P ↔
      localTorusPositionLift L x ∈ localHalfOpenCube (fun z ↦ l * ((i z).val : ℝ)) l
    rw [localExchangeLift_mem_iff_positionLift_sub_mem L a P hP hShift x]
    constructor <;> intro hx z hz
    · have h := hx z hz
      change localGridOrigin (fun _ ↦ (5 * K - d) / 2) l k z ≤ localTorusPositionLift L x z - a z ∧
        localTorusPositionLift L x z - a z < localGridOrigin (fun _ ↦ (5 * K - d) / 2) l k z + l at h
      change l * ((i z).val : ℝ) ≤ localTorusPositionLift L x z ∧
        localTorusPositionLift L x z < l * ((i z).val : ℝ) + l
      exact ⟨by linarith only [h.1, hOrigin z], by linarith only [h.2, hOrigin z]⟩
    · have h := hx z hz
      change l * ((i z).val : ℝ) ≤ localTorusPositionLift L x z ∧
        localTorusPositionLift L x z < l * ((i z).val : ℝ) + l at h
      change localGridOrigin (fun _ ↦ (5 * K - d) / 2) l k z ≤ localTorusPositionLift L x z - a z ∧
        localTorusPositionLift L x z - a z < localGridOrigin (fun _ ↦ (5 * K - d) / 2) l k z + l
      exact ⟨by linarith only [h.1, hOrigin z], by linarith only [h.2, hOrigin z]⟩
  rw [hRel]
  exact (torusMeshCell_ae_eq_localTorusPositionLift_preimage L i).symm

end
end BoseEinstein
