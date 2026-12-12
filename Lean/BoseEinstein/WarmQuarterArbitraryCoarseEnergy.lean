import BoseEinstein.WarmQuarterWholePeriodWideCaps
import BoseEinstein.ColdNativeBalancedGrowth
import BoseEinstein.SparseProbeHardSphereQuarterBathCaps

/-! The active quarter-field energy on every admissible coarse layout. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open scoped Classical

open private meshCoordinate torusTrimmedMeshInterval torusMeshWidth_mul from BoseEinstein.TorusUniformMesh

noncomputable section

private theorem torusMeshCenter_mem_threeEighths (L : SideLength) {m : ℕ} (hm : 0 < m) (i : Child m) :
    torusMeshCenter L i ∈ torusTrimmedMeshCell L i (3 / 8) := by
  let d := torusMeshWidth L m
  have hd : 0 < d := div_pos L.property (Nat.cast_pos.mpr hm)
  apply mem_univ_pi.mpr
  intro j
  let x := d * ((i j).val + 1 / 2 : ℝ)
  have hx : x ∈ Ioc 0 (0 + L.val) := by
    rw [zero_add, ← torusMeshWidth_mul L hm]
    have hj : ((i j).val : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (i j).isLt
    refine ⟨by positivity, mul_le_mul_of_nonneg_left (by linarith only [hj]) hd.le⟩
  change meshCoordinate L (x : AddCircle L.val) ∈
    Ioc (d * ((i j).val + 3 / 8 : ℝ)) (d * ((i j).val + 1 - 3 / 8 : ℝ))
  unfold meshCoordinate
  rw [AddCircle.equivIoc_coe_eq hx]
  exact ⟨mul_lt_mul_of_pos_left (by linarith) hd, mul_le_mul_of_nonneg_left (by linarith) hd.le⟩

set_option maxHeartbeats 1800000 in
/-- Sparsity up to radius R gives a bound at any fixed integral multiple
of R, with explicit dependence on that multiple. -/
theorem card_periodicBox_le_of_uniform_radius {P A : ℕ} (V : Finset GoodSiteWitness.Position)
    {R cap : ℝ} (hR : 0 < R)
    (hCount : ∀ center : Axis → ℝ, ((V.filter (PeriodicBox P center R)).card : ℝ) ≤ cap)
    (center : Axis → ℝ) :
    ((V.filter (PeriodicBox P center ((A : ℝ) * R))).card : ℝ) ≤ ((2 * A + 1 : ℕ) : ℝ) ^ 3 * cap := by
  let S := Fintype.piFinset (fun _ : Axis ↦ Finset.Icc (-(A : ℤ)) (A : ℤ))
  let B (offset : Axis → ℤ) := V.filter (PeriodicBox P (fun j ↦ center j + (offset j : ℝ) * R) R)
  have hCover : V.filter (PeriodicBox P center ((A : ℝ) * R)) ⊆ S.biUnion B := by
    intro x hx
    obtain ⟨hxV, hxR⟩ := Finset.mem_filter.mp hx
    choose k hk using hxR
    let t (j : Axis) := ((x j : ℝ) + (k j : ℝ) * P - center j) / R
    let offset (j : Axis) := ⌊t j⌋
    have ht (j : Axis) : -(A : ℝ) ≤ t j ∧ t j ≤ (A : ℝ) := by
      have h := abs_le.mp (hk j)
      exact ⟨(le_div_iff₀ hR).mpr (by linarith only [h.1]),
        (div_le_iff₀ hR).mpr h.2⟩
    have hIn : offset ∈ S := Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr
      ⟨Int.le_floor.mpr (by simpa only [Int.cast_neg, Int.cast_natCast] using (ht j).1),
        Int.cast_le.mp (by simpa only [Int.cast_natCast] using (Int.floor_le (t j)).trans (ht j).2)⟩
    refine Finset.mem_biUnion.mpr ⟨offset, hIn, Finset.mem_filter.mpr ⟨hxV, fun j ↦ ⟨k j, ?_⟩⟩⟩
    have hLo := (le_div_iff₀ hR).mp (Int.floor_le (t j))
    have hHi := (div_lt_iff₀ hR).mp (Int.lt_floor_add_one (t j))
    change (offset j : ℝ) * R ≤ (x j : ℝ) + (k j : ℝ) * P - center j at hLo
    change (x j : ℝ) + (k j : ℝ) * P - center j < ((offset j : ℝ) + 1) * R at hHi
    exact abs_le.mpr ⟨by linarith only [hLo, hR], by linarith only [hHi]⟩
  have hSum : ((V.filter (PeriodicBox P center ((A : ℝ) * R))).card : ℝ) ≤
      ∑ a ∈ S, ((B a).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hCover).trans Finset.card_biUnion_le
  have hCard : (Finset.Icc (-(A : ℤ)) (A : ℤ)).card = 2 * A + 1 := by rw [Int.card_Icc]; omega
  refine hSum.trans ((Finset.sum_le_sum fun a _ ↦ hCount _).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [S, Fintype.card_piFinset, hCard, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  norm_num [Axis]

set_option maxHeartbeats 2400000 in
/-- The exact native sparse witness controls the size of any balanced
physical layout covering it, even when its coarse mesh is different. -/
theorem warmQuarter_siteCount_mul_width_le_of_coarseLayout
    (L : SideLength) {n N p base : ℕ} (hm : 0 < n * N) {K ζ : ℝ} (hK : 0 < K)
    (hζ : ζ ≤ 1) (V : Finset GoodSiteWitness.Position)
    (hV : BalancedPeriodicSites n N (4 * K / torusMeshWidth L (n * N)) ζ V)
    (hValid : ∀ x ∈ V, ∀ j, x j < n * N)
    (hSmall : torusMeshWidth L (n * N) ≤ K) (hWidth : torusMeshWidth L p ≤ (4 * (base : ℝ)) * K)
    (coarse : Finset (Child p)) {fiber : ℕ} (sites : coarse × Fin fiber ↪ Child (n * N))
    (hSites : Finset.univ.map sites = subperiodWitnessSites V hValid)
    (hHome : ∀ i q, torusTrimmedMeshCell L (sites (i, q)) (3 / 8) ⊆ torusMeshCell L i.val) :
    ((subperiodWitnessSites V hValid).card : ℝ) * torusMeshWidth L (n * N) ≤
      (216 * ((2 * base + 1 : ℕ) : ℝ) ^ 3) * (coarse.card : ℝ) * K := by
  classical
  let r := torusMeshWidth L (n * N)
  let R := 4 * K / r
  let S := subperiodWitnessSites V hValid
  let M : ℝ := ((2 * base + 1 : ℕ) : ℝ) ^ 3
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  have hR : 1 ≤ R := by
    apply (le_div_iff₀ hr).mpr
    rw [one_mul]
    linarith only [hSmall, hK]
  have hGrowth (center : Axis → ℝ) :
      ((V.filter (PeriodicBox (n * N) center R)).card : ℝ) ≤ 54 * R := by
    refine (hV.2.2.2.2 center R hR le_rfl).trans ?_
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR hζ) (by norm_num)
  by_cases hC : coarse.Nonempty
  swap
  · have he : coarse = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    have hEmpty : Fintype.card (coarse × Fin fiber) = 0 := by simp [he]
    have hS : S.card = 0 := by dsimp only [S]; rw [← hSites, Finset.card_map, Finset.card_univ, hEmpty]
    change (S.card : ℝ) * r ≤ _
    rw [hS, Nat.cast_zero, zero_mul]
    positivity
  let c : coarse := ⟨hC.choose, hC.choose_spec⟩
  let code (j : Child (n * N)) : GoodSiteWitness.Position := fun d ↦ (j d).val
  have hCode : Function.Injective code := fun i j h ↦ funext fun d ↦ Fin.ext (congrFun h d)
  let g (q : Fin fiber) := code (sites (c, q))
  have hg : Function.Injective g := fun q q' h ↦
    congrArg Prod.snd (sites.injective (hCode h))
  let center : Axis → ℝ := fun d ↦ localTorusPositionLift L (torusMeshCenter L c.val) d / r - 1 / 2
  have hMem (q : Fin fiber) : g q ∈ V.filter (PeriodicBox (n * N) center ((base : ℝ) * R)) := by
    have hVsite : sites (c, q) ∈ subperiodWitnessSites V hValid := by
      rw [← hSites]
      exact Finset.mem_map_of_mem sites (Finset.mem_univ _)
    dsimp only [subperiodWitnessSites] at hVsite
    obtain ⟨x, hx, hSite⟩ := Finset.mem_map.mp hVsite
    have hxV := x.property
    have hCode' : x.val = g q := by
      funext d
      exact congrArg (fun i : Child (n * N) ↦ (i d).val) hSite
    have hIn := hHome c q (torusMeshCenter_mem_threeEighths L hm (sites (c, q)))
    have hDist := sparseField_torusMeshCell_dist_center_le L (Nat.zero_lt_of_lt (c.val 0).isLt) c.val hIn
    have hBox := periodicBox_of_torusDistance_torusMeshCenter_le L hm _ (sites (c, q)) (hDist.trans hWidth)
    have hR' : (4 * (base : ℝ)) * K / r = (base : ℝ) * R := by dsimp only [R]; ring
    rw [hR'] at hBox
    exact Finset.mem_filter.mpr ⟨hCode' ▸ hxV, hBox⟩
  have hFib : (fiber : ℝ) ≤ M * (54 * R) := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ) g (fun q _ ↦ hMem q) hg.injOn
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact (by exact_mod_cast h : (fiber : ℝ) ≤ ((V.filter (PeriodicBox (n * N) center ((base : ℝ) * R))).card : ℝ)).trans
      (card_periodicBox_le_of_uniform_radius V (zero_lt_one.trans_le hR) hGrowth center)
  have hEq : (S.card : ℝ) = (coarse.card : ℝ) * (fiber : ℝ) := by
    dsimp only [S]
    rw [← hSites, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
  change (S.card : ℝ) * r ≤ 216 * M * (coarse.card : ℝ) * K
  rw [hEq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFib (Nat.cast_nonneg _)) hr.le).trans_eq ?_
  dsimp only [R]
  field_simp [hr.ne']
  ring

end
end BoseEinstein
