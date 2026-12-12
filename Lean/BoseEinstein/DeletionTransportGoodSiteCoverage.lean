import BoseEinstein.CuttingTilingGeometry
import BoseEinstein.DeletionTransportGoodSiteEnvironment

/-! # The short candidates counted at a passing fine site -/

namespace BoseEinstein

open GoodSiteRouting Set

noncomputable section

/-- The full fine cell contains the torus neighborhood of its trimmed core
of radius strictly smaller than the trimming width, including at a seam. -/
theorem mem_torusMeshCell_of_mem_trimmed_of_distance_lt (L : SideLength) {m : ℕ} (hm : 0 < m)
    (site : Child m) {w : ℝ} {x y : Torus L}
    (hx : x ∈ torusTrimmedMeshCell L site w) (hxy : torusDistance L x y < w * torusMeshWidth L m) :
    y ∈ torusMeshCell L site := by
  let r := torusMeshWidth L m
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr : 0 < r := div_pos L.property hmR
  have hrm : r * (m : ℝ) = L.val := div_mul_cancel₀ _ hmR.ne'
  apply mem_univ_pi.mpr
  intro k
  let u := ((AddCircle.equivIoc L.val 0) (x k)).val
  let v := ((AddCircle.equivIoc L.val 0) (y k)).val
  have hu := mem_univ_pi.mp hx k
  change u ∈ Ioc (r * ((site k).val + w)) (r * ((site k).val + 1 - w)) at hu
  have hv₀ : v ∈ Ioc 0 L.val := by
    simpa only [zero_add] using ((AddCircle.equivIoc L.val 0) (y k)).property
  have huProj : (u : AddCircle L.val) = x k := (AddCircle.equivIoc L.val 0).symm_apply_apply (x k)
  have hvProj : (v : AddCircle L.val) = y k := (AddCircle.equivIoc L.val 0).symm_apply_apply (y k)
  have hCoord : dist (x k) (y k) ≤ torusDistance L x y := by
    have hSum := Finset.single_le_sum (f := fun j : Fin 3 ↦ dist (x j) (y j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    simpa only [Real.sqrt_sq dist_nonneg, torusDistance] using Real.sqrt_le_sqrt hSum
  have hGap : dist (u : AddCircle L.val) (v : AddCircle L.val) < w * r := by
    rw [huProj, hvProj]
    exact hCoord.trans_lt hxy
  have hIndex : (site k).val + 1 ≤ m := (site k).isLt
  have hIndex' : ((site k).val : ℝ) + 1 ≤ m := by exact_mod_cast hIndex
  have hUp : u ≤ L.val - w * r := by
    nlinarith only [hu.2, mul_le_mul_of_nonneg_left hIndex' hr.le, hrm]
  have hLo : w * r ≤ u := by
    nlinarith only [hu.1, mul_nonneg (Nat.cast_nonneg (site k).val : (0 : ℝ) ≤ (site k).val) hr.le]
  change v ∈ Ioc (r * (site k).val) (r * ((site k).val + 1 : ℕ))
  rw [Nat.cast_add, Nat.cast_one]
  refine ⟨lt_of_not_ge ?_, le_of_not_gt ?_⟩
  · intro hLeft
    have hFloor : w * r ≤ u - v := by linarith only [hLeft, hu.1]
    have hCeiling : u - v ≤ L.val - w * r := by linarith only [hUp, hv₀.1]
    exact hGap.not_ge (dist_comm (u : AddCircle L.val) (v : AddCircle L.val) ▸
      addCircle_dist_ge_of_gap L hFloor hCeiling)
  · intro hRight
    have hFloor : w * r ≤ v - u := by linarith only [hRight, hu.2]
    have hCeiling : v - u ≤ L.val - w * r := by linarith only [hLo, hv₀.2]
    exact hGap.not_ge (addCircle_dist_ge_of_gap L hFloor hCeiling)

/-- Endpoints within one eighth of a fine side of a mark in the central
half cell produce a retained pair based at that cell. -/
theorem deletionShortPair_anchors_mem_home (L : SideLength) {m : ℕ} (hm : 0 < m)
    (site : Child m) {x a b : Torus L} (hx : x ∈ torusTrimmedMeshCell L site (1 / 4))
    (ha : torusDistance L x a ≤ torusMeshWidth L m / 8)
    (hb : torusDistance L x b ≤ torusMeshWidth L m / 8) :
    a ∈ torusMeshCell L site ∧ b ∈ torusMeshCell L site ∧ torusDistance L a b ≤ torusMeshWidth L m := by
  have hr : 0 < torusMeshWidth L m := div_pos L.property (Nat.cast_pos.mpr hm)
  refine ⟨mem_torusMeshCell_of_mem_trimmed_of_distance_lt L hm site hx (by linarith),
    mem_torusMeshCell_of_mem_trimmed_of_distance_lt L hm site hx (by linarith), ?_⟩
  rw [torusDistance_comm L x a] at ha
  linarith only [ha, hb, hr, torusDistance_triangle L a x b]

variable {I O V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

/-- Free pairs after the positive selection retain precisely the previously
available pairs with neither arm recorded. -/
def deletionFreePairsAfter (before : Finset I) (pair : V → I) (selected : V → Bool) : Finset I :=
  by classical exact before.filter fun i ↦ ∀ v, pair v = i → selected v = false

/-- A passing site with enough short surviving pairs can fail only if the
positive expansion records an arm of one of those pairs. -/
theorem deletionRetainedSite_bad_imp_selectedArm (L : SideLength) {m : ℕ} (hm : 0 < m)
    (site : Child m) (before C : Finset I) (pairing : I ≃ O) (incoming : I → Torus L)
    (outgoing : O → Torus L) (mark : I → Torus L) (pair : V → I) (selected : V → Bool)
    {K : ℝ} (hSize : K ≤ (C.card : ℝ)) (hBefore : C ⊆ before)
    (hShort : ∀ i ∈ C, mark i ∈ torusTrimmedMeshCell L site (1 / 4) ∧
      torusDistance L (mark i) (incoming i) ≤ torusMeshWidth L m / 8 ∧
      torusDistance L (mark i) (outgoing (pairing i)) ≤ torusMeshWidth L m / 8)
    (hBad : ((deletionRetainedSiteLabels L site (deletionFreePairsAfter before pair selected)
      pairing incoming outgoing (torusMeshWidth L m)).card : ℝ) < K) :
    ∃ v, pair v ∈ C ∧ selected v = true := by
  classical
  by_contra hNone
  let R := deletionRetainedSiteLabels L site (deletionFreePairsAfter before pair selected)
    pairing incoming outgoing (torusMeshWidth L m)
  have hSub : C ⊆ R := by
    intro i hi
    obtain ⟨hMark, hIn, hOut⟩ := hShort i hi
    obtain ⟨hHome, _, hPair⟩ := deletionShortPair_anchors_mem_home L hm site hMark hIn hOut
    apply (mem_deletionRetainedSiteLabels L site _ pairing incoming outgoing _ i).2
    refine ⟨Finset.mem_filter.mpr ⟨hBefore hi, ?_⟩, hPair, hHome⟩
    intro v hv
    cases hsel : selected v with
    | false => rfl
    | true => exact (hNone ⟨v, hv.symm ▸ hi, hsel⟩).elim
  have hCard : (C.card : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast Finset.card_le_card hSub
  exact hBad.not_ge (hSize.trans hCard)

end
end BoseEinstein
