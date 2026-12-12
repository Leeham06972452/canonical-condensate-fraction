import BoseEinstein.CanonicalExchangeCollarGeometry
import BoseEinstein.LocalNumberTailFockGrid

/-! The central upper exchange plateau in relative chart and auxiliary grid coordinates. -/
namespace BoseEinstein

open Set
open scoped Classical

noncomputable section

local notation "Z" => Fin 3 → ℝ

/-- The origin of the (5K) exchange chart centered in the auxiliary box. -/
def exchangeUpperAuxiliaryChartCorner (M : SideLength) (K : ℝ) : Torus M :=
  localTorusPositionProject M (fun _ ↦ (M.val - 5 * K) / 2)

/-- An upper-plateau grid cell in coordinates relative to the exchange corner. -/
def exchangeUpperPlateauSubcell (K d l : ℝ) (k : Fin 3 → ℤ) : Set Z :=
  localHalfOpenCube (localGridOrigin (fun _ ↦ (5 * K - d) / 2) l k) l

theorem exchangeUpperPlateauSubcell_subset_inset {K d l : ℝ} {n : ℕ}
    (hl : 0 < l) (hd : d ≤ 2 * K) (hn : l * (n : ℝ) = d)
    {k : Fin 3 → ℤ} (hk : k ∈ localSubdivisionFinset n) :
    exchangeUpperPlateauSubcell K d l k ⊆ localExchangeInset (5 * K) (3 * K / 2) := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
  intro z hz j hj
  have hk₀ : 0 ≤ (l * ((i j).val : ℝ)) := mul_nonneg hl.le (Nat.cast_nonneg _)
  have hk₁ : l * ((i j).val : ℝ) + l ≤ d := by
    have hNi : ((i j).val : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (i j).isLt)
    nlinarith only [mul_le_mul_of_nonneg_left hNi hl.le, hn]
  have hZ := hz j hj
  change (5 * K - d) / 2 + l * ((i j).val : ℝ) ≤ z j ∧
    z j < (5 * K - d) / 2 + l * ((i j).val : ℝ) + l at hZ
  change 3 * K / 2 ≤ z j ∧ z j ≤ 5 * K - 3 * K / 2
  exact ⟨by linarith only [hd, hk₀, hZ.1], by linarith only [hd, hk₁, hZ.2]⟩

/-- The exact native rotation angle on every subcell of a central healing cube. -/
theorem canonicalExchangeRotationAngle_eq_pi_div_two_of_upperSubcell {K d l : ℝ} {n : ℕ}
    (hK : 0 < K) (hl : 0 < l) (hd : d ≤ 2 * K) (hn : l * (n : ℝ) = d)
    {k : Fin 3 → ℤ} (hk : k ∈ localSubdivisionFinset n) {z : Z}
    (hz : z ∈ exchangeUpperPlateauSubcell K d l k) :
    canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2) z = Real.pi / 2 :=
  canonicalExchangeRotationAngle_eq_pi_div_two_of_mem (by linarith only [hK])
    (exchangeUpperPlateauSubcell_subset_inset hl hd hn hk hz)

private theorem localExchangeLift_mem_iff_positionLift_sub_mem (M : SideLength) (c : Z)
    (P : Set Z) (hP : P ⊆ localHalfOpenCube 0 M.val)
    (hShift : ∀ z ∈ P, z + c ∈ localHalfOpenCube 0 M.val) (x : Torus M) :
    localExchangeLift M (localTorusPositionProject M c) x ∈ P ↔
      localTorusPositionLift M x - c ∈ P := by
  let p := localTorusPositionProject M c
  have hProj (z : Z) : localExchangeProject M p z = localTorusPositionProject M (z + c) := by
    unfold localExchangeProject p
    rw [localTorusPositionProject_add]
  constructor
  · intro hx
    let z := localExchangeLift M p x
    have hProjX : localTorusPositionProject M (z + c) = x :=
      (hProj z).symm.trans (localExchangeProject_lift M p x)
    have hl : localTorusPositionLift M x = z + c := by
      rw [← hProjX]
      exact localTorusPositionLift_project_of_mem M _ (hShift z hx)
    rw [hl, add_sub_cancel_right]
    exact hx
  · intro hx
    let z := localTorusPositionLift M x - c
    have hProjX : localExchangeProject M p z = x := by
      rw [hProj]
      simp only [z, sub_add_cancel, localTorusPositionProject_lift]
    rw [← hProjX]
    change localExchangeLift M p (localExchangeProject M p z) ∈ P
    rw [localExchangeLift_project M p z (hP hx)]
    exact hx

/-- The actual auxiliary occupation grid and the native chart use the same
subcells, with the exact central origins on the two coordinate systems. -/
theorem exchangeUpperAuxiliaryChart_subcell_eq_grid
    (M : SideLength) {K d l : ℝ} {n : ℕ}
    (hK : 0 < K) (hM : 5 * K ≤ M.val) (hl : 0 < l) (hd : d ≤ 2 * K)
    (hn : l * (n : ℝ) = d) {k : Fin 3 → ℤ} (hk : k ∈ localSubdivisionFinset n) :
    localExchangeLift M (exchangeUpperAuxiliaryChartCorner M K) ⁻¹' exchangeUpperPlateauSubcell K d l k =
      localTorusPositionLift M ⁻¹' localHalfOpenCube (localGridOrigin (fun _ ↦ (M.val - d) / 2) l k) l := by
  let c : Z := fun _ ↦ (M.val - 5 * K) / 2
  let P := exchangeUpperPlateauSubcell K d l k
  have hSub := exchangeUpperPlateauSubcell_subset_inset hl hd hn hk
  have hP : P ⊆ localHalfOpenCube 0 M.val :=
    fun _ hz ↦ localExchange_cube_subset hM (localExchangeInset_subset (by positivity) (hSub hz))
  have hShift (z : Z) (hz : z ∈ P) : z + c ∈ localHalfOpenCube 0 M.val := by
    intro j hj
    have h := hSub hz j hj
    change 3 * K / 2 ≤ z j ∧ z j ≤ 5 * K - 3 * K / 2 at h
    change 0 ≤ z j + (M.val - 5 * K) / 2 ∧ z j + (M.val - 5 * K) / 2 < 0 + M.val
    constructor <;> linarith only [h.1, h.2, hM, hK]
  ext x
  change localExchangeLift M (localTorusPositionProject M c) x ∈ P ↔
    localTorusPositionLift M x ∈ localHalfOpenCube (localGridOrigin (fun _ ↦ (M.val - d) / 2) l k) l
  rw [localExchangeLift_mem_iff_positionLift_sub_mem M c P hP hShift x]
  constructor <;> intro hx j hj
  · have h := hx j hj
    change (5 * K - d) / 2 + l * (k j : ℝ) ≤ localTorusPositionLift M x j - (M.val - 5 * K) / 2 ∧
      localTorusPositionLift M x j - (M.val - 5 * K) / 2 < (5 * K - d) / 2 + l * (k j : ℝ) + l at h
    change (M.val - d) / 2 + l * (k j : ℝ) ≤ localTorusPositionLift M x j ∧
      localTorusPositionLift M x j < (M.val - d) / 2 + l * (k j : ℝ) + l
    constructor <;> linarith only [h.1, h.2]
  · have h := hx j hj
    change (M.val - d) / 2 + l * (k j : ℝ) ≤ localTorusPositionLift M x j ∧
      localTorusPositionLift M x j < (M.val - d) / 2 + l * (k j : ℝ) + l at h
    change (5 * K - d) / 2 + l * (k j : ℝ) ≤ localTorusPositionLift M x j - (M.val - 5 * K) / 2 ∧
      localTorusPositionLift M x j - (M.val - 5 * K) / 2 < (5 * K - d) / 2 + l * (k j : ℝ) + l
    constructor <;> linarith only [h.1, h.2]

end
end BoseEinstein
