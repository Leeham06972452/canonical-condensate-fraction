import BoseEinstein.ColdNativeBalancedGrowth
import BoseEinstein.DeletionTransportTorusExclusions
import BoseEinstein.WarmQuarterWholePeriodWideCaps
import BoseEinstein.CanonicalSubperiodColdBalancedTails

/-! Balanced probe lists give equally sized fibers over separated physical references. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Classical ENNReal

open private sparseMeshCenter_mem from BoseEinstein.SparseFieldTorusSmoothingMesh

noncomputable section

private theorem warmQuarter_exists_productLayout {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (parent : J → I) {fiber : ℕ}
    (hFiber : ∀ i, Fintype.card {j // parent j = i} = fiber) :
    ∃ e : Fin fiber × I ≃ J, ∀ q i, parent (e (q, i)) = i := by
  let d (i : I) := (Fintype.equivFinOfCardEq (hFiber i)).symm
  let swap : Fin fiber × I ≃ I × Fin fiber := Equiv.prodComm _ _
  let pack : I × Fin fiber ≃ (Σ i : I, {j // parent j = i}) :=
    (Equiv.sigmaEquivProd I (Fin fiber)).symm.trans (Equiv.sigmaCongrRight d)
  let e : Fin fiber × I ≃ J := swap.trans (pack.trans (Equiv.sigmaFiberEquiv parent))
  exact ⟨e, fun q i ↦ (d i q).property⟩

private theorem warmQuarter_fineCenter_mem_parent (L : SideLength) {n N : ℕ}
    (hn : 0 < n) (hN : 0 < N) (fine : Child (n * N)) (coarse : Child n)
    (hParent : ∀ a, (fine a).val / N = (coarse a).val) :
    torusMeshCenter L fine ∈ torusMeshCell L coarse := by
  let r := torusMeshWidth L (n * N)
  let H := torusMeshWidth L n
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr (Nat.mul_pos hn hN))
  have hH : H = r * N := by
    dsimp only [H, r, torusMeshWidth]
    push_cast
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne', show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']
  apply mem_univ_pi.mpr
  intro a
  let x := r * ((fine a).val + 1 / 2 : ℝ)
  have hLeftN : (coarse a).val * N ≤ (fine a).val := by
    rw [← hParent a]
    exact Nat.div_mul_le_self _ _
  have hRightN : (fine a).val < ((coarse a).val + 1) * N := by
    rw [← hParent a]
    simpa only [mul_comm N] using Nat.lt_mul_div_succ (fine a).val hN
  have hLeft : H * ((coarse a).val : ℝ) < x := by
    have h := mul_le_mul_of_nonneg_left (show ((coarse a).val : ℝ) * N ≤ (fine a).val by exact_mod_cast hLeftN) hr.le
    dsimp only [x]
    rw [hH]
    nlinarith only [h, hr]
  have hRight : x ≤ H * (((coarse a).val : ℝ) + 1) := by
    have hNat : (fine a).val + 1 ≤ ((coarse a).val + 1) * N := Nat.succ_le_of_lt hRightN
    have h := mul_le_mul_of_nonneg_left
      (show ((fine a).val : ℝ) + 1 ≤ (((coarse a).val : ℝ) + 1) * N by exact_mod_cast hNat) hr.le
    dsimp only [x]
    rw [hH]
    nlinarith only [h, hr]
  have hx : x ∈ Ioc 0 L.val := by
    refine ⟨(mul_nonneg (show 0 ≤ H by rw [hH]; positivity) (Nat.cast_nonneg _)).trans_lt hLeft, hRight.trans ?_⟩
    have hMax : ((coarse a).val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (coarse a).isLt
    refine (mul_le_mul_of_nonneg_left hMax (div_nonneg L.property.le (Nat.cast_nonneg _))).trans_eq ?_
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hProject : (AddCircle.equivIoc L.val 0 ((x : ℝ) : AddCircle L.val)).val = x := by
    exact congrArg Subtype.val
      ((AddCircle.equivIoc L.val 0).apply_symm_apply ⟨x, by simpa only [zero_add] using hx⟩)
  change (AddCircle.equivIoc L.val 0 ((x : ℝ) : AddCircle L.val)).val ∈
    Ioc (H * (coarse a).val) (H * (((coarse a).val + 1 : ℕ) : ℝ))
  rw [hProject, Nat.cast_add, Nat.cast_one]
  exact ⟨hLeft, hRight⟩

set_option maxHeartbeats 900000 in
/-- The physical centers of the represented rounded coarse cells give a
separated layout with an exact balanced enumeration of the fine probes. -/
theorem exists_warmQuarterBalancedBathLayout
    (L : SideLength) {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (V : Finset GoodSiteWitness.Position) {R ζ : ℝ} (hV : BalancedPeriodicSites n N R ζ V)
    (hValid : ∀ x ∈ V, ∀ j, x j < n * N) :
    ∃ C : Finset (Child n), C.Nonempty ∧ ∃ fiber : ℕ,
      ∃ e : Fin fiber × C ≃ subperiodWitnessSites V hValid,
        (Pairwise fun i j : C ↦ 30 * torusMeshWidth L n ≤
          torusDistance L (torusMeshCenter L i.val) (torusMeshCenter L j.val)) ∧
        (∀ q i, torusMeshCenter L (e (q, i)).val ∈ torusMeshCell L i.val) ∧
        (∀ i : C, (V.filter (fun x ↦ blockAt N x = fun a ↦ (i.val a).val)).card = fiber) := by
  classical
  obtain ⟨C₀, hSep, hCover⟩ := hV.2.2.2.1
  obtain ⟨fiber, hFiber⟩ := hV.2.2.1
  let code (i : Child n) : GoodSiteWitness.Position := fun a ↦ (i a).val
  let C := C₀.filter (fun i ↦ code i ∈ V.image (blockAt N))
  have hCode : Function.Injective code := by
    intro i j hij
    funext a
    exact Fin.ext (congrFun hij a)
  have hParent (x : V) : ∃ i : C, blockAt N x.val = code i.val := by
    obtain ⟨i, hi, h⟩ := hCover x.val x.property
    have hm : code i ∈ V.image (blockAt N) := Finset.mem_image.mpr ⟨x.val, x.property, h⟩
    exact ⟨⟨i, Finset.mem_filter.mpr ⟨hi, hm⟩⟩, h⟩
  let parent (x : V) : C := (hParent x).choose
  have hParentEq (x : V) : blockAt N x.val = code (parent x).val := (hParent x).choose_spec
  have hParentIff (x : V) (i : C) : parent x = i ↔ blockAt N x.val = code i.val := by
    constructor
    · rintro rfl
      exact hParentEq x
    · intro h
      exact Subtype.ext (hCode ((hParentEq x).symm.trans h))
  have hCount (i : C) : Fintype.card {x : V // parent x = i} = fiber := by
    let A := V.filter (fun x ↦ blockAt N x = code i.val)
    let f : {x : V // parent x = i} ≃ A := {
      toFun := fun x ↦ ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, (hParentIff x.val i).mp x.property⟩⟩
      invFun := fun x ↦ ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩,
        (hParentIff _ i).mpr (Finset.mem_filter.mp x.property).2⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun x ↦ Subtype.ext rfl
    }
    exact (Fintype.card_congr f).trans ((Fintype.card_coe A).trans
      (hFiber (code i.val) (Finset.mem_filter.mp i.property).2))
  obtain ⟨e, he⟩ := warmQuarter_exists_productLayout parent hCount
  let f (x : V) : Child (n * N) := fun a ↦ ⟨x.val a, hValid x.val x.property a⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun a ↦ congrArg (fun i : Child (n * N) ↦ (i a).val) h)
  let f' (x : V) : subperiodWitnessSites V hValid := ⟨f x, Finset.mem_map.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩
  have hf' : Function.Bijective f' := by
    constructor
    · intro x y h
      exact hf (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp y.property
      exact ⟨x, Subtype.ext hx⟩
  refine ⟨C, ?_, fiber, e.trans (Equiv.ofBijective f' hf'), ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hV.1
    exact ⟨(parent ⟨x, hx⟩).val, (parent ⟨x, hx⟩).property⟩
  · intro i j hij
    refine le_of_not_gt fun h ↦ hSep i.val (Finset.mem_filter.mp i.property).1 j.val
      (Finset.mem_filter.mp j.property).1 (fun hEq ↦ hij (Subtype.ext hEq)) ?_
    exact periodicNear_of_torusDistance_lt_meshWidth L hn 30
      (sparseMeshCenter_mem L hn i.val) (sparseMeshCenter_mem L hn j.val) h
  · intro q i
    refine warmQuarter_fineCenter_mem_parent L hn hN (f (e (q, i))) i.val fun a ↦ ?_
    exact congrFun ((hParentIff (e (q, i)) i).mp (he q i)) a
  · exact fun i ↦ hFiber (code i.val) (Finset.mem_filter.mp i.property).2

set_option maxHeartbeats 1000000 in
/-- A fixed subdivision of each represented parent turns the native periodic
growth into a bound on the occupancy of that parent. -/
theorem warmQuarter_balancedFiber_card_le
    {n N base : ℕ} (hN : 0 < N) (hBase : 0 < base)
    (V : Finset GoodSiteWitness.Position) {R ζ : ℝ} (hV : BalancedPeriodicSites n N R ζ V)
    (hR : 1 ≤ R) (hSize : (N : ℝ) ≤ (base : ℝ) * R) (c : Child n) :
    ((V.filter fun x ↦ blockAt N x = fun j ↦ (c j).val).card : ℝ) ≤
      (base : ℝ) ^ 3 * (54 * R ^ ζ) := by
  classical
  let d := (N : ℝ) / (base : ℝ)
  have hd : 0 < d := div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hBase)
  have hdR : d ≤ R := by
    exact (div_le_iff₀ (Nat.cast_pos.mpr hBase)).mpr (by rwa [mul_comm R])
  let center (p : Child base) (a : Axis) := ((c a).val : ℝ) * N + (p a).val * d
  let A := V.filter fun x ↦ blockAt N x = fun j ↦ (c j).val
  let B (p : Child base) := V.filter (PeriodicBox (n * N) (center p) R)
  have hCover : A ⊆ (Finset.univ : Finset (Child base)).biUnion B := by
    intro x hx
    obtain ⟨hxV, hxP⟩ := Finset.mem_filter.mp hx
    let t (a : Axis) := ((x a : ℝ) - (c a).val * N) / d
    have ht (a : Axis) : 0 ≤ t a ∧ t a < (base : ℝ) := by
      have he : x a / N = (c a).val := congrFun hxP a
      have hLo : (c a).val * N ≤ x a := by rw [← he]; exact Nat.div_mul_le_self _ _
      have hHi : x a < ((c a).val + 1) * N := by
        rw [← he]
        simpa only [mul_comm N] using Nat.lt_mul_div_succ (x a) hN
      have hLoR : ((c a).val : ℝ) * N ≤ x a := by exact_mod_cast hLo
      have hHiR : (x a : ℝ) < ((c a).val + 1 : ℝ) * N := by exact_mod_cast hHi
      refine ⟨div_nonneg (sub_nonneg.mpr hLoR) hd.le, (div_lt_iff₀ hd).mpr ?_⟩
      have hScale : (base : ℝ) * d = N := by
        dsimp [d]
        field_simp [show (base : ℝ) ≠ 0 by exact_mod_cast hBase.ne']
      rw [hScale]
      linarith only [hHiR]
    let p (a : Axis) : Fin base := ⟨⌊t a⌋₊, (Nat.floor_lt (ht a).1).mpr (ht a).2⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨hxV, fun a ↦ ⟨0, ?_⟩⟩⟩
    have hLow := (le_div_iff₀ hd).mp (Nat.floor_le (ht a).1)
    have hHigh := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t a))
    change (⌊t a⌋₊ : ℝ) * d ≤ (x a : ℝ) - (c a).val * N at hLow
    change (x a : ℝ) - (c a).val * N < ((⌊t a⌋₊ : ℝ) + 1) * d at hHigh
    simp only [Int.cast_zero, zero_mul, add_zero, center]
    change |(x a : ℝ) - ((c a).val * N + (⌊t a⌋₊ : ℝ) * d)| ≤ R
    rw [abs_of_nonneg (by linarith only [hLow])]
    linarith only [hHigh, hdR]
  have hSum : A.card ≤ ∑ p : Child base, (B p).card :=
    (Finset.card_le_card hCover).trans Finset.card_biUnion_le
  have hSumR : (A.card : ℝ) ≤ ∑ p : Child base, ((B p).card : ℝ) := by exact_mod_cast hSum
  refine hSumR.trans ((Finset.sum_le_sum (fun p _ ↦ hV.2.2.2.2 (center p) R hR le_rfl)).trans_eq ?_)
  simp [Fintype.card_pi]

end
end BoseEinstein
