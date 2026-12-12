import BoseEinstein.WarmSelectedQuarterGibbsInput
import BoseEinstein.ExchangeCoarseUpperPhysicalGridBoundary
import BoseEinstein.ExchangeFillingNativeManyChartLowerScreen

/-! The actual coarse grid cells as the large lower exchange charts. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical

open private localExchangeLift_mem_iff_positionLift_sub_mem from BoseEinstein.ExchangeCoarseUpperPlateauGeometry

noncomputable section

/-- The corner of the actual lower physical chart. -/
def lowerExchangeMeshCorner (L : SideLength) {p : ℕ} (i : Child p) : Torus L :=
  localTorusPositionProject L (fun j ↦ torusMeshWidth L p * ((i j).val : ℝ))

private theorem lowerExchangeMeshWidth_le (L : SideLength) {p : ℕ} (hp : 0 < p) :
    torusMeshWidth L p ≤ L.val :=
  div_le_self L.property.le (by exact_mod_cast hp)

private theorem lowerExchangeMeshCell_eq_liftedCube (L : SideLength) {p : ℕ}
    (hp : 0 < p) (i : Child p) :
    localExchangeCell L (lowerExchangeMeshCorner L i) (torusMeshWidth L p) =
      localTorusPositionLift L ⁻¹' localHalfOpenCube
        (fun j ↦ torusMeshWidth L p * ((i j).val : ℝ)) (torusMeshWidth L p) := by
  let H := torusMeshWidth L p
  let a : Fin 3 → ℝ := fun j ↦ H * ((i j).val : ℝ)
  have hH : 0 < H := div_pos L.property (Nat.cast_pos.mpr hp)
  have hHp : H * (p : ℝ) = L.val := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')
  have hEnd (j : Fin 3) : a j + H ≤ L.val := by
    rw [← hHp, show a j + H = H * ((i j).val + 1 : ℝ) by dsimp only [a]; ring]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.succ_le_of_lt (i j).isLt)) hH.le
  have hShift (z : Fin 3 → ℝ) (hz : z ∈ localHalfOpenCube 0 H) : z + a ∈ localHalfOpenCube 0 L.val := by
    intro j hj
    have hz' := hz j hj
    change 0 ≤ z j ∧ z j < 0 + H at hz'
    change 0 ≤ z j + a j ∧ z j + a j < 0 + L.val
    have ha : 0 ≤ a j := mul_nonneg hH.le (Nat.cast_nonneg _)
    exact ⟨by linarith only [hz'.1, ha], by linarith only [hz'.2, hEnd j]⟩
  ext x
  change localExchangeLift L (localTorusPositionProject L a) x ∈ localHalfOpenCube 0 H ↔
    localTorusPositionLift L x ∈ localHalfOpenCube a H
  rw [localExchangeLift_mem_iff_positionLift_sub_mem L a _
    (localExchange_cube_subset (lowerExchangeMeshWidth_le L hp)) hShift x]
  constructor <;> intro hx j hj <;> have h := hx j hj <;>
    change 0 ≤ localTorusPositionLift L x j - a j ∧ localTorusPositionLift L x j - a j < 0 + H at * <;>
    constructor <;> linarith only [h.1, h.2]

/-- Despite the different endpoint conventions, the physical chart has
the same count as the native coarse mesh cell under any absolutely
continuous configuration law. -/
theorem lowerExchangeMeshCell_ae_eq_torusMeshCell (L : SideLength) {p : ℕ}
    (hp : 0 < p) (i : Child p) :
    localExchangeCell L (lowerExchangeMeshCorner L i) (torusMeshWidth L p) =ᵐ[(volume : Measure (Torus L))]
      torusMeshCell L i := by
  rw [lowerExchangeMeshCell_eq_liftedCube L hp]
  exact (torusMeshCell_ae_eq_localTorusPositionLift_preimage L i).symm

private theorem pairwise_disjoint_lowerExchangeMeshCell (L : SideLength) {p : ℕ} (hp : 0 < p) :
    Pairwise (fun i j : Child p ↦
      Disjoint (localExchangeCell L (lowerExchangeMeshCorner L i) (torusMeshWidth L p))
        (localExchangeCell L (lowerExchangeMeshCorner L j) (torusMeshWidth L p))) := by
  intro i j hij
  rw [lowerExchangeMeshCell_eq_liftedCube L hp, lowerExchangeMeshCell_eq_liftedCube L hp]
  refine Set.disjoint_left.mpr fun x hx hy ↦ hij (funext fun k ↦ Fin.ext ?_)
  let H := torusMeshWidth L p
  let z := localTorusPositionLift L x k
  have hH : 0 < H := div_pos L.property (Nat.cast_pos.mpr hp)
  have hi := hx k (mem_univ k)
  have hj := hy k (mem_univ k)
  change H * ((i k).val : ℝ) ≤ z ∧ z < H * ((i k).val : ℝ) + H at hi
  change H * ((j k).val : ℝ) ≤ z ∧ z < H * ((j k).val : ℝ) + H at hj
  apply le_antisymm
  · by_contra! h
    have h' : ((j k).val : ℝ) + 1 ≤ (i k).val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hi.1, hj.2, mul_le_mul_of_nonneg_left h' hH.le, mul_add H ((j k).val : ℝ) 1, mul_one H]
  · by_contra! h
    have h' : ((i k).val : ℝ) + 1 ≤ (j k).val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hj.1, hi.2, mul_le_mul_of_nonneg_left h' hH.le, mul_add H ((i k).val : ℝ) 1, mul_one H]

/-- The full native chart union is the original coarse region away from
the null mesh faces. -/
theorem lowerExchangeMeshRegion_ae_eq (L : SideLength) {p : ℕ}
    (hp : 0 < p) (C : Finset (Child p)) :
    (⋃ i : C, localExchangeCell L (lowerExchangeMeshCorner L i.val) (torusMeshWidth L p)) =ᵐ[
      (volume : Measure (Torus L))] exchangeCoarseMeshRegion L C := by
  have h : ∀ᵐ x : Torus L ∂volume, ∀ i : C,
      (x ∈ localExchangeCell L (lowerExchangeMeshCorner L i.val) (torusMeshWidth L p)) =
        (x ∈ torusMeshCell L i.val) :=
    ae_all_iff.mpr (fun i ↦ lowerExchangeMeshCell_ae_eq_torusMeshCell L hp i.val)
  filter_upwards [h] with x hx
  apply propext
  simp only [exchangeCoarseMeshRegion, mem_iUnion, exists_prop]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.property, Eq.mp (hx i) hi⟩,
    fun ⟨i, hC, hi⟩ ↦ ⟨⟨i, hC⟩, Eq.mpr (hx ⟨i, hC⟩) hi⟩⟩

/-- Simultaneous canonical lower exchange at precisely the chosen grid
cells, with one independent auxiliary torus of that same size per cell. -/
def nativeLowerExchangeMeshFamily (L : SideLength) {p : ℕ} (hp : 0 < p)
    (C : Finset (Child p)) {K : ℝ} (hK : 0 < K) :
    ExchangeFillingNativeChartFamily C L
      ⟨torusMeshWidth L p, div_pos L.property (Nat.cast_pos.mpr hp)⟩ where
  H := fun _ ↦ torusMeshWidth L p
  margin := fun _ ↦ K
  physicalOrigin := fun i ↦ lowerExchangeMeshCorner L i.val
  auxiliaryOrigin := fun _ ↦ 0
  angle := fun _ ↦ canonicalExchangeRotationAngle (torusMeshWidth L p) K (3 * K)
  physicalFits := fun _ ↦ lowerExchangeMeshWidth_le L hp
  auxiliaryFits := fun _ ↦ le_rfl
  margin_pos := fun _ ↦ hK
  smooth_angle := fun _ ↦ contDiff_canonicalExchangeRotationAngle _ _ _
  support_angle := fun _ ↦ support_canonicalExchangeRotationAngle_subset (by linarith only [hK])
  physicalDisjoint := fun _ _ hij ↦ pairwise_disjoint_lowerExchangeMeshCell L hp (fun h ↦ hij (Subtype.ext h))

theorem nativeLowerExchangeMeshFamily_isCanonicalLower (L : SideLength) {p : ℕ} (hp : 0 < p)
    (C : Finset (Child p)) {K : ℝ} (hK : 0 < K) :
    (nativeLowerExchangeMeshFamily L hp C hK).IsCanonicalLower (torusMeshWidth L p) K :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

end
end BoseEinstein
