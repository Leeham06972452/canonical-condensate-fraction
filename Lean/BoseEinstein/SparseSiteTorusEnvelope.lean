import BoseEinstein.LongProbeBridgeKatoSparse
import BoseEinstein.LongProbeBridgeKatoTorus
import BoseEinstein.LocalTorusPositionChart
import BoseEinstein.TorusLocalPosition
import BoseEinstein.TorusCloseChain
import BoseEinstein.ProductDensities
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The exponential envelope of a sparse torus list

A nearest periodic lift of each center and a coordinatewise grid cover
dominate the envelope by a summable combination of translated cube counts.
Torus-ball growth controls those periodic counts up to the healing scale.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.GaussianPacking
open scoped Classical ENNReal

noncomputable section

/-- The positive exponential envelope of a finite family of torus centers. -/
def sparseTorusEnvelope {ι : Type*} [Fintype ι] (L : SideLength) (r : ℝ)
    (z : ι → Torus L) (x : Torus L) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (Real.exp (-torusDistance L (z i) x / r))

theorem measurable_sparseTorusEnvelope {ι : Type*} [Fintype ι] (L : SideLength)
    (r : ℝ) (z : ι → Torus L) : Measurable (sparseTorusEnvelope L r z) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact (((measurable_torusDistance_at L (z i)).neg.div_const r).exp).ennreal_ofReal

private def latticeShift (r : ℝ) (k : Fin 3 → ℤ) : Point := fun j ↦ r * (k j : ℝ)

private def latticeWeight (k : Fin 3 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp 1) * ∏ j : Fin 3, ENNReal.ofReal (Real.exp (-|(k j : ℝ)| / 3))

private theorem latticeWeight_ne_top : (∑' k, latticeWeight k) ≠ ∞ := by
  let w (m : ℤ) := Real.exp (-|(m : ℝ)| / 3)
  have hGeom : Summable (fun n : ℕ ↦ Real.exp (-(1 / 3 : ℝ)) ^ n) := by
    apply summable_geometric_of_lt_one (Real.exp_nonneg _)
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hNat : Summable (fun n : ℕ ↦ w n) := hGeom.congr fun n ↦ by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    ring
  have hw : Summable w := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hNat, by simpa only [w, Int.cast_neg, abs_neg] using hNat⟩
  have hFinite : (∑' m, ENNReal.ofReal (w m)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ Real.exp_nonneg _) hw]
    exact ENNReal.ofReal_ne_top
  unfold latticeWeight
  rw [ENNReal.tsum_mul_left,
    tsum_fintype_prod_ennreal (fun _ : Fin 3 ↦ fun m ↦ ENNReal.ofReal (w m))
      (fun _ ↦ measurable_of_countable _)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun _ _ ↦ hFinite)

/-- The Cartesian positions of all lattice copies of the selected centers. -/
def sparseTorusSiteLift {ι : Type*} (L : SideLength) (z : ι → Torus L)
    (p : ι × (Fin 3 → ℤ)) : Point :=
  localTorusPositionLift L (z p.1) + latticeShift L.val p.2

private theorem project_sparseTorusSiteLift {ι : Type*} (L : SideLength)
    (z : ι → Torus L) (p : ι × (Fin 3 → ℤ)) :
    localTorusPositionProject L (sparseTorusSiteLift L z p) = z p.1 := by
  rw [sparseTorusSiteLift, localTorusPositionProject_add, localTorusPositionProject_lift]
  have h : localTorusPositionProject L (latticeShift L.val p.2) = 0 := by
    funext j
    change ((L.val * (p.2 j : ℝ) : ℝ) : AddCircle L.val) = 0
    rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [h, add_zero]

private theorem exists_sparseTorusSiteLift_sub (L : SideLength) (a : Torus L) (x : Point) :
    ∃ n : Fin 3 → ℤ, ∀ j, x j - sparseTorusSiteLift L (fun _ : Unit ↦ a) ((), n) j =
      torusLocalPosition L a (localTorusPositionProject L x) j := by
  let u := torusLocalPosition L a (localTorusPositionProject L x)
  let p := localTorusPositionLift L a
  have h (j : Fin 3) : ∃ n : ℤ, x j - (p j + L.val * (n : ℝ)) = u j := by
    have hp : (p j : AddCircle L.val) = a j :=
      congrFun (localTorusPositionProject_lift L a) j
    have hu : (u j : AddCircle L.val) = (x j : AddCircle L.val) - a j :=
      centralCoordinate_projects L _
    have hzero : ((x j - p j - u j : ℝ) : AddCircle L.val) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, hp, hu, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := L.val) (x := x j - p j - u j)).mp hzero
    rw [zsmul_eq_mul] at hn
    exact ⟨n, by linarith⟩
  choose n hn using h
  exact ⟨n, hn⟩

private theorem sparseTorusEnvelope_le_weighted_count {ι : Type*} [Fintype ι]
    (L : SideLength) {r : ℝ} (hr : 0 < r) (z : ι → Torus L) (x : Point) :
    sparseTorusEnvelope L r z (localTorusPositionProject L x) ≤
      ∑' k, latticeWeight k *
        katoCubeCount (fun p ↦ sparseTorusSiteLift L z p + latticeShift r k) r x := by
  let y := localTorusPositionProject L x
  let a (i : ι) (k : Fin 3 → ℤ) : ℝ≥0∞ :=
    ∑' n : Fin 3 → ℤ, katoCubeIndicator r
      (sparseTorusSiteLift L z (i, n) + latticeShift r k) x
  have hSingle (i : ι) :
      ENNReal.ofReal (Real.exp (-torusDistance L (z i) y / r)) ≤ ∑' k, latticeWeight k * a i k := by
    obtain ⟨n, hn⟩ := exists_sparseTorusSiteLift_sub L (z i) x
    let u := torusLocalPosition L (z i) y
    let k (j : Fin 3) := ⌊u j / r⌋
    have hFloor (j : Fin 3) : (k j : ℝ) ≤ u j / r := Int.floor_le _
    have hNext (j : Fin 3) : u j / r < (k j : ℝ) + 1 := Int.lt_floor_add_one _
    have hInside : x ∈ cube (sparseTorusSiteLift L z (i, n) + latticeShift r k) r := by
      constructor <;> intro j
      · have hj := (le_div_iff₀ hr).mp (hFloor j)
        have he : x j - sparseTorusSiteLift L z (i, n) j = u j := hn j
        change sparseTorusSiteLift L z (i, n) j + r * (k j : ℝ) - r ≤ x j
        linarith
      · have hj := (div_lt_iff₀ hr).mp (hNext j)
        have he : x j - sparseTorusSiteLift L z (i, n) j = u j := hn j
        change x j ≤ sparseTorusSiteLift L z (i, n) j + r * (k j : ℝ) + r
        linarith only [he, add_mul (k j : ℝ) 1 r, hj]
    have hOne : 1 ≤ a i k := by
      rw [show (1 : ℝ≥0∞) =
        katoCubeIndicator r (sparseTorusSiteLift L z (i, n) + latticeShift r k) x from
        (indicator_of_mem hInside (fun _ ↦ (1 : ℝ≥0∞))).symm]
      exact ENNReal.le_tsum (f := fun m : Fin 3 → ℤ ↦
        katoCubeIndicator r (sparseTorusSiteLift L z (i, m) + latticeShift r k) x) n
    have hAbs (j : Fin 3) : |(k j : ℝ)| ≤ torusDistance L (z i) y / r + 1 := by
      have hu : |u j| ≤ torusDistance L (z i) y := by
        rw [← norm_torusLocalPosition L (z i) y]
        exact abs_position_apply_le_norm u j
      have hDiv : |u j / r| ≤ torusDistance L (z i) y / r := by
        rw [abs_div, abs_of_pos hr]
        exact div_le_div_of_nonneg_right hu hr.le
      exact abs_le.mpr ⟨by linarith only [hNext j, neg_abs_le (u j / r), hDiv],
        by linarith only [hFloor j, le_abs_self (u j / r), hDiv]⟩
    have hSum : (∑ j, |(k j : ℝ)|) ≤ 3 * (torusDistance L (z i) y / r + 1) := by
      rw [Fin.sum_univ_three]
      linarith only [hAbs 0, hAbs 1, hAbs 2]
    calc
      _ ≤ latticeWeight k := by
        rw [latticeWeight, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
          ← Real.exp_sum, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
          ← Finset.sum_div, Finset.sum_neg_distrib]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        linarith only [hSum]
      _ = latticeWeight k * 1 := (mul_one _).symm
      _ ≤ latticeWeight k * a i k := mul_le_mul_of_nonneg_left hOne zero_le
      _ ≤ _ := ENNReal.le_tsum (f := fun q ↦ latticeWeight q * a i q) k
  unfold sparseTorusEnvelope
  calc
    _ ≤ ∑ i, ∑' k, latticeWeight k * a i k := Finset.sum_le_sum (fun i _ ↦ hSingle i)
    _ = ∑' i : ι, ∑' k, latticeWeight k * a i k := (tsum_fintype _).symm
    _ = ∑' k, ∑' i : ι, latticeWeight k * a i k := ENNReal.tsum_comm
    _ = ∑' k, latticeWeight k * ∑ i, a i k := by simp only [tsum_fintype, Finset.mul_sum]
    _ = _ := by
      congr 1
      funext k
      rw [katoCubeCount, ENNReal.tsum_prod', tsum_fintype]


/-- The number of selected centers in each physical torus ball grows at most
as the given power of its radius, up to four healing lengths. -/
def SparseTorusGrowth {ι : Type*} [Fintype ι] (L : SideLength) (z : ι → Torus L)
    (r K : ℝ) (C : ℝ≥0∞) (ν : ℝ) : Prop :=
  ∀ (x : Torus L) (R : ℝ), r ≤ R → R ≤ 4 * K →
    ((Finset.univ.filter (fun i ↦ torusDistance L x (z i) ≤ R)).card : ℝ≥0∞) ≤
      C * ENNReal.ofReal ((R / r) ^ ν)

private theorem torusDistance_le_of_mem_sparseLiftCube {ι : Type*} (L : SideLength)
    (z : ι → Torus L) (x : Point) (R : ℝ) (hR : 0 ≤ R) (i : ι) (n : Fin 3 → ℤ)
    (hn : x ∈ cube (sparseTorusSiteLift L z (i, n)) R) :
    torusDistance L (localTorusPositionProject L x) (z i) ≤ 2 * R := by
  rw [← project_sparseTorusSiteLift L z (i, n)]
  refine (torusDistance_localTorusPositionProject_le L _ _).trans ?_
  rw [positionDisplacementNorm]
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  have h (j : Fin 3) : |x j - sparseTorusSiteLift L z (i, n) j| ≤ R := by
    have hLo : sparseTorusSiteLift L z (i, n) j - R ≤ x j := hn.1 j
    have hHi : x j ≤ sparseTorusSiteLift L z (i, n) j + R := hn.2 j
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ ∑ _ : Fin 3, R ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      change (x j - sparseTorusSiteLift L z (i, n) j) ^ 2 ≤ R ^ 2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ ≤ _ := by rw [Fin.sum_univ_three]; nlinarith only [sq_nonneg R]

private theorem sparseTorusSiteLift_winding_unique {ι : Type*} (L : SideLength)
    (z : ι → Torus L) (i : ι) (x : Point) (R : ℝ) (hR : 2 * R < L.val)
    {m n : Fin 3 → ℤ} (hm : x ∈ cube (sparseTorusSiteLift L z (i, m)) R)
    (hn : x ∈ cube (sparseTorusSiteLift L z (i, n)) R) : m = n := by
  funext j
  let a := localTorusPositionLift L (z i) j
  have hmLo : a + L.val * (m j : ℝ) - R ≤ x j := hm.1 j
  have hmHi : x j ≤ a + L.val * (m j : ℝ) + R := hm.2 j
  have hnLo : a + L.val * (n j : ℝ) - R ≤ x j := hn.1 j
  have hnHi : x j ≤ a + L.val * (n j : ℝ) + R := hn.2 j
  have habs : |(m j : ℝ) - (n j : ℝ)| * L.val ≤ 2 * R := by
    rw [← abs_of_pos L.property, ← abs_mul]
    exact abs_le.mpr ⟨by nlinarith only [hmHi, hnLo], by nlinarith only [hmLo, hnHi]⟩
  have hSmall : |(m j : ℝ) - (n j : ℝ)| < 1 :=
    (mul_lt_mul_iff_of_pos_right L.property).mp
      (by simpa only [one_mul] using habs.trans_lt hR)
  have hInt : |m j - n j| < 1 := by exact_mod_cast hSmall
  obtain ⟨hLo, hHi⟩ := abs_lt.mp hInt
  omega

private theorem katoCubeCount_sparseTorusSiteLift_le {ι : Type*} [Fintype ι]
    (L : SideLength) (z : ι → Torus L) (x : Point) {R : ℝ} (hR : 0 ≤ R)
    (hSide : 2 * R < L.val) :
    katoCubeCount (sparseTorusSiteLift L z) R x ≤
      ((Finset.univ.filter (fun i ↦ torusDistance L (localTorusPositionProject L x) (z i) ≤
        2 * R)).card : ℝ≥0∞) := by
  let P (i : ι) := torusDistance L (localTorusPositionProject L x) (z i) ≤ 2 * R
  have hOne (i : ι) :
      (∑' n : Fin 3 → ℤ, katoCubeIndicator R (sparseTorusSiteLift L z (i, n)) x) ≤
        if P i then 1 else 0 := by
    by_cases hi : ∃ n, x ∈ cube (sparseTorusSiteLift L z (i, n)) R
    · obtain ⟨n, hn⟩ := hi
      have hSupport (m : Fin 3 → ℤ) (hm : m ≠ n) :
          katoCubeIndicator R (sparseTorusSiteLift L z (i, m)) x = 0 :=
        indicator_of_notMem (fun h ↦ hm (sparseTorusSiteLift_winding_unique L z i x R hSide h hn)) _
      rw [tsum_eq_single n hSupport,
        ite_eq_left (torusDistance_le_of_mem_sparseLiftCube L z x R hR i n hn)]
      exact (indicator_of_mem hn (fun _ ↦ (1 : ℝ≥0∞))).le
    · have hZero (n : Fin 3 → ℤ) :
          katoCubeIndicator R (sparseTorusSiteLift L z (i, n)) x = 0 :=
        indicator_of_notMem (fun hn ↦ hi ⟨n, hn⟩) _
      simp only [hZero, tsum_zero, zero_le]
  rw [katoCubeCount, ENNReal.tsum_prod', tsum_fintype]
  have hc : (∑ i, if P i then (1 : ℝ≥0∞) else 0) =
      ((Finset.univ.filter P).card : ℝ≥0∞) := by
    rw [← Finset.sum_filter]
    simp
  rw [← hc]
  exact Finset.sum_le_sum (fun i _ ↦ hOne i)

/-- The geometric majorant has a universal finite total weight. -/
def sparseTorusEnvelopeWeight : ℝ≥0∞ := ∑' k, latticeWeight k

theorem sparseTorusEnvelopeWeight_ne_top : sparseTorusEnvelopeWeight ≠ ∞ :=
  latticeWeight_ne_top

/-- Uniform pointwise and local mass bounds for the actual distance
envelope. The side condition ensures that a test cube contains at most
one periodic copy of any particular site. -/
theorem sparseTorusEnvelope_bounds {ι : Type*} [Fintype ι] (L : SideLength)
    (z : ι → Torus L) {r K : ℝ} (hr : 0 < r) (hrK : r ≤ K) (hSide : 4 * K < L.val)
    {C : ℝ≥0∞} {ν : ℝ} (hz : SparseTorusGrowth L z r K C ν) :
    let B := sparseTorusEnvelopeWeight * (C * ENNReal.ofReal (2 ^ ν))
    (∀ x, sparseTorusEnvelope L r z x ≤ B) ∧
    (∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ x in cube c δ, sparseTorusEnvelope L r z (localTorusPositionProject L x) ≤
        (B * ENNReal.ofReal (2 ^ ν)) * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ (3 - ν))) := by
  have hCount (x : Point) (R : ℝ) (hrR : r ≤ R) (hRK : R ≤ 2 * K) :
      katoCubeCount (sparseTorusSiteLift L z) R x ≤
        (C * ENNReal.ofReal (2 ^ ν)) * ENNReal.ofReal ((R / r) ^ ν) := by
    refine (katoCubeCount_sparseTorusSiteLift_le L z x (hr.le.trans hrR)
      (by linarith only [hSide, hRK])).trans ?_
    refine (hz _ _ (by linarith only [hr, hrR]) (by linarith only [hRK])).trans_eq ?_
    rw [show 2 * R / r = 2 * (R / r) by ring, Real.mul_rpow (by norm_num)
      (div_nonneg (hr.le.trans hrR) hr.le),
      ENNReal.ofReal_mul (by positivity), mul_assoc]
  obtain ⟨hB, hM⟩ := katoField_bounds_of_sparse_cubes (sparseTorusSiteLift L z) (latticeShift r)
    latticeWeight hr hrK (C * ENNReal.ofReal (2 ^ ν)) hCount
    (sparseTorusEnvelope_le_weighted_count L hr z)
  refine ⟨?_, hM⟩
  intro x
  simpa only [localTorusPositionProject_lift, sparseTorusEnvelopeWeight] using
    hB (localTorusPositionLift L x)


private theorem lintegral_exp_abs {k : ℝ} (hk : 0 < k) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-k * |x|))) = ENNReal.ofReal (2 / k) := by
  let f (x : ℝ) := ENNReal.ofReal (Real.exp (-k * |x|))
  have hL : (∫⁻ x in Iic (0 : ℝ), f x) = ENNReal.ofReal (1 / k) := by
    calc
      _ = ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (k * x)) := by
        apply setLIntegral_congr_fun measurableSet_Iic
        intro x hx
        dsimp [f]
        rw [abs_of_nonpos (mem_Iic.mp hx), neg_mul_neg]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hk 0)
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
          integral_exp_mul_Iic hk, mul_zero, Real.exp_zero]
  have hR : (∫⁻ x in Ioi (0 : ℝ), f x) = ENNReal.ofReal (1 / k) := by
    calc
      _ = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * x)) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp [f]
        rw [abs_of_pos (mem_Ioi.mp hx)]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0)
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
          integral_exp_mul_Ioi (neg_lt_zero.mpr hk), mul_zero, Real.exp_zero, neg_div_neg_eq]
  have hDisjoint : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr (fun _ h₀ h₁ ↦ (not_lt_of_ge (mem_Iic.mp h₀)) (mem_Ioi.mp h₁))
  have he := lintegral_union (μ := (volume : Measure ℝ)) (f := f) measurableSet_Ioi hDisjoint
  rw [Iic_union_Ioi, Measure.restrict_univ, hL, hR, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← add_div] at he
  simpa only [one_add_one_eq_two] using he

private theorem lintegral_torusEnvelopeTerm_le (L : SideLength) (a : Torus L)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ x : Torus L, ENNReal.ofReal (Real.exp (-torusDistance L a x / r))) ≤
      ENNReal.ofReal ((6 * r) ^ 3) := by
  let k := (3 * r)⁻¹
  let f (x : ℝ) := ENNReal.ofReal (Real.exp (-k * |x|))
  have hk : 0 < k := by dsimp [k]; positivity
  have hf : Measurable f := (measurable_abs.const_mul (-k)).exp.ennreal_ofReal
  let G (p : Position) := ∏ j : Fin 3, f (p j)
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hG : Measurable G :=
    Finset.measurable_fun_prod _ (fun j _ ↦ hf.comp ((measurable_pi_apply j).comp e.measurable))
  have hDom (p : Position) : ENNReal.ofReal (Real.exp (-‖p‖ / r)) ≤ G p := by
    have hAbs : (∑ j : Fin 3, |p j|) ≤ 3 * ‖p‖ := by
      rw [Fin.sum_univ_three]
      linarith only [abs_position_apply_le_norm p 0, abs_position_apply_le_norm p 1,
        abs_position_apply_le_norm p 2]
    have hExp : -‖p‖ / r ≤ -k * (∑ j : Fin 3, |p j|) := by
      have he : -‖p‖ / r = -k * (3 * ‖p‖) := by
        dsimp [k]
        field_simp
      rw [he]
      exact mul_le_mul_of_nonpos_left hAbs (neg_nonpos.mpr hk.le)
    change ENNReal.ofReal (Real.exp (-‖p‖ / r)) ≤ ∏ j : Fin 3,
      ENNReal.ofReal (Real.exp (-k * |p j|))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
       ← Real.exp_sum, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExp)
  calc
    _ ≤ ∫⁻ p : Position, ENNReal.ofReal (Real.exp (-‖p‖ / r)) :=
      lintegral_torusDistance_le_position L a ((measurable_id.neg.div_const r).exp.ennreal_ofReal)
    _ ≤ ∫⁻ p : Position, G p := lintegral_mono hDom
    _ = ∫⁻ x : Fin 3 → ℝ, ∏ j : Fin 3, f (x j) :=
      ((PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hG).symm
    _ = ∏ _ : Fin 3, ∫⁻ x : ℝ, f x :=
      lintegral_fintype_prod_ennreal (fun _ ↦ (volume : Measure ℝ)) (fun _ ↦ f) (fun _ ↦ hf)
    _ = _ := by
      have hEq : 2 / k = 6 * r := by dsimp [k]; rw [div_inv_eq_mul]; ring
      simp only [f, lintegral_exp_abs hk, hEq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow (by positivity) 3).symm

/-- The total mass of the exponential envelope is bounded by the number
of selected centers times a universal constant times the fine volume. -/
theorem lintegral_sparseTorusEnvelope_le {ι : Type*} [Fintype ι]
    (L : SideLength) (z : ι → Torus L) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, sparseTorusEnvelope L r z x) ≤ (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal ((6 * r) ^ 3) := by
  unfold sparseTorusEnvelope
  have hMeas (i : ι) : Measurable (fun x : Torus L ↦
      ENNReal.ofReal (Real.exp (-torusDistance L (z i) x / r))) :=
    ((measurable_torusDistance_at L (z i)).neg.div_const r).exp.ennreal_ofReal
  rw [lintegral_finsetSum Finset.univ (fun i _ ↦ hMeas i)]
  calc
    _ ≤ ∑ _i : ι, ENNReal.ofReal ((6 * r) ^ 3) :=
      Finset.sum_le_sum (fun i _ ↦ lintegral_torusEnvelopeTerm_le L (z i) hr)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]


/-- The real-valued exponential envelope used in the spatial derivative estimate. -/
def sparseTorusEnvelopeReal {ι : Type*} [Fintype ι] (L : SideLength) (r : ℝ)
    (z : ι → Torus L) (x : Torus L) : ℝ :=
  ∑ i, Real.exp (-torusDistance L (z i) x / r)

theorem sparseTorusEnvelope_eq_ofReal {ι : Type*} [Fintype ι] (L : SideLength)
    (r : ℝ) (z : ι → Torus L) (x : Torus L) :
    sparseTorusEnvelope L r z x = ENNReal.ofReal (sparseTorusEnvelopeReal L r z x) :=
  (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)).symm

private theorem lipschitzWith_liftedTorusDistance (L : SideLength) (a : Torus L) :
    LipschitzWith 1 (fun x : Position ↦
      torusDistance L a (localTorusPositionProject L x.ofLp)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let p := localTorusPositionProject L x.ofLp
  let q := localTorusPositionProject L y.ofLp
  have hxy : torusDistance L p q ≤ dist x y := by
    refine (torusDistance_localTorusPositionProject_le L x.ofLp y.ofLp).trans_eq ?_
    rw [dist_eq_norm, positionDisplacementNorm, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  change dist (torusDistance L a p) (torusDistance L a q) ≤ ((1 : NNReal) : ℝ) * dist x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hp := torusDistance_triangle L a p q
  have hq := torusDistance_triangle L a q p
  rw [torusDistance_comm L q p] at hq
  exact abs_le.mpr ⟨by linarith only [hp, hxy], by linarith only [hq, hxy]⟩

/-- In Cartesian lifts, the norm of the spatial derivative is at most the
envelope divided by the fine scale almost everywhere. -/
theorem ae_norm_fderiv_sparseTorusEnvelopeReal_le {ι : Type*} [Fintype ι]
    (L : SideLength) (z : ι → Torus L) {r : ℝ} (hr : 0 < r) :
    let f := fun x : Position ↦ sparseTorusEnvelopeReal L r z (localTorusPositionProject L x.ofLp)
    ∀ᵐ x ∂(volume : Measure Position), ‖fderiv ℝ f x‖ ≤ f x / r := by
  let g (i : ι) (x : Position) := torusDistance L (z i) (localTorusPositionProject L x.ofLp)
  let f (i : ι) (x : Position) := Real.exp (-r⁻¹ * g i x)
  have hLip (i : ι) : LipschitzWith 1 (g i) := lipschitzWith_liftedTorusDistance L (z i)
  have hDiff : ∀ᵐ x ∂(volume : Measure Position), ∀ i, DifferentiableAt ℝ (g i) x :=
    ae_all_iff.mpr fun i ↦ (hLip i).ae_differentiableAt
  have hEq : (fun x : Position ↦ sparseTorusEnvelopeReal L r z
      (localTorusPositionProject L x.ofLp)) = fun x ↦ ∑ i, f i x := by
    funext x
    apply Finset.sum_congr rfl
    intro i _
    change Real.exp (-g i x / r) = Real.exp (-r⁻¹ * g i x)
    congr 1
    ring
  dsimp only
  rw [hEq]
  filter_upwards [hDiff] with x hx
  have hF (i : ι) : HasFDerivAt (f i) (f i x • (-r⁻¹ • fderiv ℝ (g i) x)) x :=
    ((hx i).hasFDerivAt.const_smul (-r⁻¹)).exp
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hF i)).fderiv, congrFun hEq x,
    Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
  have hg : ‖fderiv ℝ (g i) x‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using (norm_fderiv_le_of_lipschitz ℝ (hLip i) (x₀ := x))
  have hf : 0 ≤ f i x := Real.exp_nonneg _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hf, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hr), div_eq_mul_inv, ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg hf (inv_nonneg.mpr hr.le)) hg


/-- A free torus bridge of duration at most four healing times has
expected envelope action at most a constant times the fine time.
The constant depends only on the sparse growth bound and its exponent. -/
theorem exists_uniform_sparseTorusEnvelope_kato {C : ℝ≥0∞} (hC : C ≠ ∞)
    {ν : ℝ} (hν : ν < 1) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧
      ∀ {ι : Type*} [Fintype ι] (L : SideLength) (z : ι → Torus L) {r K t : ℝ},
        0 < r → r ≤ K → 4 * K < L.val → 0 < t → t ≤ 4 * K ^ 2 →
        SparseTorusGrowth L z r K C ν → ∀ e : LabelledEndpoints ⟨1, L⟩,
          ∫⁻ γ, katoTorusPathAction L t (sparseTorusEnvelope L r z) γ
            ∂freePinnedPathLaw ⟨1, L⟩ t e ≤ A * ENNReal.ofReal (r ^ 2) := by
  let d := 3 - ν
  let B := sparseTorusEnvelopeWeight * (C * ENNReal.ofReal (2 ^ ν))
  let M := B * ENNReal.ofReal (2 ^ ν)
  let D := 4 * (1 + (d / 2 - 1)⁻¹)
  let H := B + bridgeKatoGaussianConstant * M
  have hd : 2 < d := by dsimp [d]; linarith
  have hD : 0 ≤ D := by
    have : 0 < d / 2 - 1 := by linarith
    dsimp [D]
    positivity
  have hBfin : B ≠ ∞ :=
    ENNReal.mul_ne_top sparseTorusEnvelopeWeight_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
  have hMfin : M ≠ ∞ := ENNReal.mul_ne_top hBfin ENNReal.ofReal_ne_top
  have hHfin : H ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hBfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMfin⟩
  refine ⟨H * ENNReal.ofReal D, ENNReal.mul_ne_top hHfin ENNReal.ofReal_ne_top, ?_⟩
  intro ι _ L z r K t hr hrK hSide ht hT hz e
  obtain ⟨hBound, hMass⟩ := sparseTorusEnvelope_bounds L z hr hrK hSide hz
  calc
    _ ≤ H * ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹)) :=
      lintegral_freePinnedPathLaw_katoTorusPathAction_le L ht hT hr (hr.le.trans hrK) hd
        (measurable_sparseTorusEnvelope L r z) B M hBound hMass e
    _ = _ := by
      rw [mul_assoc H (ENNReal.ofReal D), ← ENNReal.ofReal_mul hD]
      congr 2
      dsimp only [D]
      ring

end
end BoseEinstein

