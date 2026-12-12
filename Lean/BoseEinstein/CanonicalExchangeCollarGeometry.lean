import BoseEinstein.LocalExchangeChartSmooth
import BoseEinstein.CuttingSeamCutoff
import Mathlib.Data.Int.Interval

/-!
# Shells of the canonical local exchange

The collar is described by the distances to the six Cartesian faces. Each
face contributes a slab with one bounded grid width. The grid origin can be
chosen independently of the exchanged cubes.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The portion inside the cube with face distance in `[a,b]`. -/
def canonicalExchangeCollar (H a b : ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ localExchangeInset H a ∧ ∃ j : Fin 3, x j ≤ b ∨ H - b ≤ x j}

theorem isClosed_canonicalExchangeCollar (H a b : ℝ) : IsClosed (canonicalExchangeCollar H a b) := by
  have hInset : IsClosed (localExchangeInset H a) := isClosed_set_pi (fun _ _ ↦ isClosed_Icc)
  have hFaces (j : Fin 3) : IsClosed ({x : Fin 3 → ℝ | x j ≤ b} ∪ {x | H - b ≤ x j}) :=
    (isClosed_le (continuous_apply j) continuous_const).union (isClosed_le continuous_const (continuous_apply j))
  have hEq : canonicalExchangeCollar H a b =
      localExchangeInset H a ∩ ⋃ j : Fin 3, ({x | x j ≤ b} ∪ {x | H - b ≤ x j}) := by
    ext x
    simp [canonicalExchangeCollar]
  rw [hEq]
  exact hInset.inter (isClosed_iUnion_of_finite hFaces)

/-- Coordinates of the grid cube containing a point, for a positive grid side. -/
def canonicalExchangeGridIndex (base : Fin 3 → ℝ) (K : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℤ :=
  fun j ↦ ⌊(x j - base j) / K⌋

theorem mem_canonicalExchangeGridCell (base : Fin 3 → ℝ) {K : ℝ} (hK : 0 < K)
    (x : Fin 3 → ℝ) :
    x ∈ localHalfOpenCube (localGridOrigin base K (canonicalExchangeGridIndex base K x)) K := by
  intro j _
  change base j + K * (⌊(x j - base j) / K⌋ : ℝ) ≤ x j ∧
    x j < base j + K * (⌊(x j - base j) / K⌋ : ℝ) + K
  have h₁ := (le_div_iff₀ hK).mp (Int.floor_le ((x j - base j) / K))
  have h₂ := (div_lt_iff₀ hK).mp (Int.lt_floor_add_one ((x j - base j) / K))
  constructor <;> nlinarith only [h₁, h₂]

/-- The grid indices between the lower and upper endpoints of a Cartesian box. -/
private def exchangeBoxGrid (base : Fin 3 → ℝ) (K : ℝ) (lo hi : Fin 3 → ℝ) :
    Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun j ↦ Finset.Icc (canonicalExchangeGridIndex base K lo j)
    (canonicalExchangeGridIndex base K hi j))

private theorem mem_exchangeBoxGrid (base : Fin 3 → ℝ) {K : ℝ} (hK : 0 < K)
    {lo hi x : Fin 3 → ℝ} (h : ∀ j, lo j ≤ x j ∧ x j ≤ hi j) :
    canonicalExchangeGridIndex base K x ∈ exchangeBoxGrid base K lo hi := by
  refine Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 ⟨?_, ?_⟩
  · exact Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right (h j).1 _) hK.le)
  · exact Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right (h j).2 _) hK.le)

private theorem exchangeFloorInterval_card_le {s t : ℝ} (hst : s ≤ t) :
    ((Finset.Icc (⌊s⌋ : ℤ) ⌊t⌋).card : ℝ) ≤ t - s + 2 := by
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (show 0 ≤ ⌊t⌋ + 1 - ⌊s⌋ by
    have h := Int.floor_mono hst
    omega)]
  push_cast
  linarith only [Int.floor_le t, Int.lt_floor_add_one s]

/-- The two slabs associated with a particular coordinate direction. -/
private def exchangeSlabBounds (o : Fin 3 → ℝ) (H K : ℝ) (face : Fin 3 × Bool) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (fun j ↦ o j + if j = face.1 ∧ face.2 = true then H - 5 * K else 0,
   fun j ↦ o j + if j = face.1 ∧ face.2 = false then 5 * K else H)

private theorem card_exchangeSlabGrid_le (base o : Fin 3 → ℝ) {H K : ℝ}
    (hK : 0 < K) (hH : K ≤ H) (face : Fin 3 × Bool) :
    ((exchangeBoxGrid base K (exchangeSlabBounds o H K face).1
      (exchangeSlabBounds o H K face).2).card : ℝ) ≤ 7 * (H / K + 2) ^ 2 := by
  let B := exchangeSlabBounds o H K face
  let S (j : Fin 3) := Finset.Icc (canonicalExchangeGridIndex base K B.1 j)
    (canonicalExchangeGridIndex base K B.2 j)
  have hWidth (j : Fin 3) : B.2 j - B.1 j = if j = face.1 then 5 * K else H := by
    by_cases h : j = face.1 <;> cases hb : face.2 <;> simp [B, exchangeSlabBounds, h, hb]
  have hCard (j : Fin 3) : ((S j).card : ℝ) ≤ if j = face.1 then 7 else H / K + 2 := by
    have hW : 0 ≤ B.2 j - B.1 j := by
      rw [hWidth]
      split_ifs <;> linarith
    change ((Finset.Icc ⌊(B.1 j - base j) / K⌋ ⌊(B.2 j - base j) / K⌋).card : ℝ) ≤ _
    have h := exchangeFloorInterval_card_le
      (div_le_div_of_nonneg_right (sub_le_sub_right (sub_nonneg.mp hW) (base j)) hK.le)
    refine h.trans_eq ?_
    rw [← sub_div, sub_sub_sub_cancel_right, hWidth]
    split_ifs with hj
    · field_simp
      ring
    · rfl
  have hProduct : (∏ j : Fin 3, if j = face.1 then (7 : ℝ) else H / K + 2) =
      7 * (H / K + 2) ^ 2 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ face.1)]
    congr 1
    · simp
    · rw [Finset.prod_congr rfl (fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ face.1)]
      simp
  change ((Fintype.piFinset S).card : ℝ) ≤ _
  rw [Fintype.card_piFinset, Nat.cast_prod, ← hProduct]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun j _ ↦ hCard j)

/-- A finite set of indices covering the exchange collar at the corner `o`. -/
def canonicalExchangeCollarGrid (base o : Fin 3 → ℝ) (H K : ℝ) : Finset (Fin 3 → ℤ) :=
  Finset.univ.biUnion fun face : Fin 3 × Bool ↦
    exchangeBoxGrid base K (exchangeSlabBounds o H K face).1 (exchangeSlabBounds o H K face).2

theorem mem_canonicalExchangeCollarGrid (base o : Fin 3 → ℝ) {H K a b : ℝ}
    (hK : 0 < K) (ha : 0 ≤ a) (hb : b ≤ 5 * K)
    {x : Fin 3 → ℝ} (hx : x - o ∈ canonicalExchangeCollar H a b) :
    canonicalExchangeGridIndex base K x ∈ canonicalExchangeCollarGrid base o H K := by
  obtain ⟨hInside, j, hj⟩ := hx
  have hCoord (i : Fin 3) : a ≤ x i - o i ∧ x i - o i ≤ H - a :=
    hInside i (mem_univ i)
  change x j - o j ≤ b ∨ H - b ≤ x j - o j at hj
  apply Finset.mem_biUnion.mpr
  rcases hj with hj | hj
  · refine ⟨(j, false), Finset.mem_univ _, mem_exchangeBoxGrid base hK fun i ↦ ?_⟩
    by_cases hi : i = j
    · subst i
      simp [exchangeSlabBounds]
      exact ⟨by linarith [(hCoord j).1], by linarith⟩
    · simp [exchangeSlabBounds, hi]
      exact ⟨by linarith [(hCoord i).1], by linarith [(hCoord i).2]⟩
  · refine ⟨(j, true), Finset.mem_univ _, mem_exchangeBoxGrid base hK fun i ↦ ?_⟩
    by_cases hi : i = j
    · subst i
      simp [exchangeSlabBounds]
      exact ⟨by linarith, by linarith [(hCoord j).2]⟩
    · simp [exchangeSlabBounds, hi]
      exact ⟨by linarith [(hCoord i).1], by linarith [(hCoord i).2]⟩

theorem card_canonicalExchangeCollarGrid_le (base o : Fin 3 → ℝ) {H K : ℝ}
    (hK : 0 < K) (hH : K ≤ H) :
    ((canonicalExchangeCollarGrid base o H K).card : ℝ) ≤ 378 * (H / K) ^ 2 := by
  unfold canonicalExchangeCollarGrid
  calc
    _ ≤ ∑ face : Fin 3 × Bool, ((exchangeBoxGrid base K (exchangeSlabBounds o H K face).1
        (exchangeSlabBounds o H K face).2).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin 3 × Bool, 7 * (H / K + 2) ^ 2 :=
      Finset.sum_le_sum fun face _ ↦ card_exchangeSlabGrid_le base o hK hH face
    _ = 42 * (H / K + 2) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      have hRatio : 1 ≤ H / K := (le_div_iff₀ hK).mpr (by simpa using hH)
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ H / K + 2)
        (by linarith : H / K + 2 ≤ 3 * (H / K)) 2
      nlinarith only [h]

/-- A single grid covers all collars with a count uniform in `H / K`. -/
theorem exists_canonicalExchangeCollarGridCover {ι : Type*} (I : Finset ι)
    (base : Fin 3 → ℝ) (corner : ι → Fin 3 → ℝ) {H K : ℝ} (hK : 0 < K) (hH : K ≤ H) :
    ∃ G : Finset (Fin 3 → ℤ), ((G.card : ℕ) : ℝ) ≤ 378 * I.card * (H / K) ^ 2 ∧
      ∀ i ∈ I, ∀ {a b : ℝ}, 0 ≤ a → b ≤ 5 * K → ∀ x, x - corner i ∈ canonicalExchangeCollar H a b →
        ∃ k ∈ G, x ∈ localHalfOpenCube (localGridOrigin base K k) K := by
  classical
  let G := I.biUnion fun i ↦ canonicalExchangeCollarGrid base (corner i) H K
  refine ⟨G, ?_, fun i hi a b ha hb x hx ↦ ⟨canonicalExchangeGridIndex base K x,
    Finset.mem_biUnion.mpr ⟨i, hi, mem_canonicalExchangeCollarGrid base (corner i) hK ha hb hx⟩,
    mem_canonicalExchangeGridCell base hK x⟩⟩
  calc
    (G.card : ℝ) ≤ ∑ i ∈ I, ((canonicalExchangeCollarGrid base (corner i) H K).card : ℝ) := by
      dsimp only [G]
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ I, 378 * (H / K) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ card_canonicalExchangeCollarGrid_le base (corner i) hK hH
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- The total volume of a collar cover is at most `378 / A` times the volume
of the exchanged cubes when `A * K ≤ H`. -/
theorem canonicalExchangeCollarGridCover_volume_le {m h : ℕ} {H K A : ℝ}
    (hK : 0 < K) (hA : 0 < A) (hH : A * K ≤ H)
    (hm : (m : ℝ) ≤ 378 * h * (H / K) ^ 2) :
    (m : ℝ) * K ^ 3 ≤ (378 / A) * h * H ^ 3 := by
  have hH₀ : 0 ≤ H := (mul_nonneg hA.le hK.le).trans hH
  have hkH : K ≤ H / A := (le_div_iff₀ hA).mpr (by simpa only [mul_comm] using hH)
  calc
    _ ≤ 378 * h * (H / K) ^ 2 * K ^ 3 := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 378 * h * H ^ 2 * K := by field_simp
    _ ≤ 378 * h * H ^ 2 * (H / A) := mul_le_mul_of_nonneg_left hkH (by positivity)
    _ = _ := by ring

/-- The same grid count applies after projection onto the physical torus. -/
theorem exists_canonicalExchangeCollarTorusGridCover {ι : Type*} (I : Finset ι)
    (L : SideLength) (base : Fin 3 → ℝ) (corner : ι → Torus L)
    {H K : ℝ} (hK : 0 < K) (hH : K ≤ H) :
    ∃ G : Finset (Fin 3 → ℤ), (G.card : ℝ) ≤ 378 * I.card * (H / K) ^ 2 ∧
      ∀ i ∈ I, ∀ {a b : ℝ}, 0 ≤ a → b ≤ 5 * K →
      ∀ x, localExchangeLift L (corner i) x ∈ canonicalExchangeCollar H a b →
        ∃ k ∈ G, x ∈ localTorusPositionProject L '' localHalfOpenCube (localGridOrigin base K k) K := by
  let o (i : ι) := localTorusPositionLift L (corner i)
  obtain ⟨G, hG, hCover⟩ := exists_canonicalExchangeCollarGridCover I base o hK hH
  refine ⟨G, hG, fun i hi a b ha hb x hx ↦ ?_⟩
  let y := localExchangeLift L (corner i) x + o i
  obtain ⟨k, hk, hy⟩ := hCover i hi ha hb y (by simpa only [y, add_sub_cancel_right] using hx)
  refine ⟨k, hk, y, hy, ?_⟩
  dsimp only [y, o]
  rw [localTorusPositionProject_add, localTorusPositionProject_lift]
  exact localExchangeProject_lift L (corner i) x

/-- The one-coordinate seam factor with prescribed zero and plateau margins. -/
private def exchangeInsetFactor (H a b t : ℝ) : ℝ :=
  cuttingInteriorFactor (H + 2 * (b - 2 * a)) (2 * (b - a)) (t + (b - 2 * a))

/-- A smooth spatial cutoff that vanishes within margin `a` and equals
one on the inset at margin `b`. -/
def canonicalExchangeInsetCutoff (H a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∏ j : Fin 3, exchangeInsetFactor H a b (x j)

theorem canonicalExchangeInsetCutoff_mem_Icc (H a b : ℝ) (x : Fin 3 → ℝ) :
    canonicalExchangeInsetCutoff H a b x ∈ Icc (0 : ℝ) 1 := by
  have hj (j : Fin 3) : exchangeInsetFactor H a b (x j) ∈ Icc (0 : ℝ) 1 :=
    cuttingInteriorFactor_mem_Icc _ _ _
  exact ⟨Finset.prod_nonneg fun j _ ↦ (hj j).1,
    Finset.prod_le_one₀ (fun j _ ↦ (hj j).1) (fun j _ ↦ (hj j).2)⟩

theorem canonicalExchangeInsetCutoff_eq_zero_of_face {H a b : ℝ} (hab : a < b)
    {x : Fin 3 → ℝ} (j : Fin 3) (hj : x j ≤ a ∨ H - a ≤ x j) :
    canonicalExchangeInsetCutoff H a b x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ j) (cuttingInteriorFactor_eq_zero (by linarith) ?_)
  rcases hj with hj | hj
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem canonicalExchangeInsetCutoff_eq_zero_of_notMem {H a b : ℝ} (hab : a < b)
    {x : Fin 3 → ℝ} (hx : x ∉ localExchangeInset H a) :
    canonicalExchangeInsetCutoff H a b x = 0 := by
  change ¬ (∀ j ∈ (univ : Set (Fin 3)), a ≤ x j ∧ x j ≤ H - a) at hx
  push Not at hx
  obtain ⟨j, _, hj⟩ := hx
  by_cases h : a ≤ x j
  · exact canonicalExchangeInsetCutoff_eq_zero_of_face hab j (Or.inr (hj h).le)
  · exact canonicalExchangeInsetCutoff_eq_zero_of_face hab j (Or.inl (le_of_not_ge h))

theorem support_canonicalExchangeInsetCutoff_subset {H a b : ℝ} (hab : a < b) :
    Function.support (canonicalExchangeInsetCutoff H a b) ⊆ localExchangeInset H a := by
  intro x hx
  by_contra h
  exact hx (canonicalExchangeInsetCutoff_eq_zero_of_notMem hab h)

theorem canonicalExchangeInsetCutoff_eq_one_of_mem {H a b : ℝ} (hab : a < b)
    {x : Fin 3 → ℝ} (hx : x ∈ localExchangeInset H b) :
    canonicalExchangeInsetCutoff H a b x = 1 := by
  refine Finset.prod_eq_one fun j _ ↦ cuttingInteriorFactor_eq_one (by linarith) ?_ ?_
  · have h : b ≤ x j := (hx j (mem_univ j)).1
    linarith
  · have h : x j ≤ H - b := (hx j (mem_univ j)).2
    linarith

theorem contDiff_canonicalExchangeInsetCutoff (H a b : ℝ) :
    ContDiff ℝ smoothOrder (canonicalExchangeInsetCutoff H a b) := by
  refine contDiff_prod fun j _ ↦ ?_
  exact (contDiff_cuttingInteriorFactor _ _).comp ((contDiff_apply ℝ ℝ j).add contDiff_const)

theorem contDiff_canonicalExchangeInsetCutoff_project (L : SideLength) (o : Torus L)
    {H a b : ℝ} (ha : 0 < a) (hab : a < b) (hH : H ≤ L.val) :
    ContDiff ℝ smoothOrder (fun x ↦ localExchangeAngle L o (canonicalExchangeInsetCutoff H a b)
      (localExchangeProject L o x)) :=
  contDiff_localExchangeAngle_project L o ha hH (contDiff_canonicalExchangeInsetCutoff H a b)
    (support_canonicalExchangeInsetCutoff_subset hab)

theorem fderiv_canonicalExchangeInsetCutoff_eq_zero_off_collar {H a b : ℝ} (hab : a < b)
    {x : Fin 3 → ℝ} (hx : x ∉ canonicalExchangeCollar H a b) :
    fderiv ℝ (canonicalExchangeInsetCutoff H a b) x = 0 := by
  by_cases hInset : x ∈ localExchangeInset H a
  · have hInterior (j : Fin 3) : x j ∈ Ioo b (H - b) := by
      exact ⟨lt_of_not_ge (fun h ↦ hx ⟨hInset, j, Or.inl h⟩),
        lt_of_not_ge (fun h ↦ hx ⟨hInset, j, Or.inr h⟩)⟩
    have hC : ∀ᶠ y in 𝓝 x, ∀ j : Fin 3, y j ∈ Ioo b (H - b) := by
      rw [Filter.eventually_all]
      exact fun j ↦ (continuous_apply j).continuousAt (Ioo_mem_nhds (hInterior j).1 (hInterior j).2)
    have hEq : canonicalExchangeInsetCutoff H a b =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [hC] with y hy
      exact canonicalExchangeInsetCutoff_eq_one_of_mem hab fun j _ ↦ ⟨(hy j).1.le, (hy j).2.le⟩
    rw [hEq.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  · have hClosed : IsClosed (localExchangeInset H a) := isClosed_set_pi (fun _ _ ↦ isClosed_Icc)
    have hEq : canonicalExchangeInsetCutoff H a b =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hClosed.isOpen_compl.mem_nhds hInset] with y hy
      exact canonicalExchangeInsetCutoff_eq_zero_of_notMem hab hy
    rw [hEq.fderiv_eq, fderiv_fun_const, Pi.zero_apply]

/-- The operator norm bound involves only the width of the transition. -/
theorem exists_canonicalExchangeInsetCutoff_fderiv_bound :
    ∃ C > (0 : ℝ), ∀ (H a b : ℝ), a < b → ∀ x,
      ‖fderiv ℝ (canonicalExchangeInsetCutoff H a b) x‖ ≤ C / (b - a) := by
  obtain ⟨D, hD, hBound⟩ := exists_cuttingInteriorFactor_deriv_bound
  refine ⟨3 * D, by positivity, fun H a b hab x ↦ ?_⟩
  let f := cuttingInteriorFactor (H + 2 * (b - 2 * a)) (2 * (b - a))
  let P (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let F (j : Fin 3) (y : Fin 3 → ℝ) := f (P j y + (b - 2 * a))
  have hF (j : Fin 3) : ContDiff ℝ smoothOrder (F j) :=
    (contDiff_cuttingInteriorFactor _ _).comp ((P j).contDiff.add contDiff_const)
  have hNorm (j : Fin 3) : ‖P j‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    change ‖y j‖ ≤ 1 * ‖y‖
    simpa only [one_mul] using (norm_le_pi_norm y j)
  have hDeriv (j : Fin 3) : ‖fderiv ℝ (F j) x‖ ≤ D / (b - a) := by
    have hLine : HasFDerivAt (fun y ↦ P j y + (b - 2 * a)) (P j) x :=
      (P j).hasFDerivAt.add_const _
    have hScalar : DifferentiableAt ℝ f (P j x + (b - 2 * a)) :=
      ((contDiff_cuttingInteriorFactor _ _).differentiable (by simp)).differentiableAt
    have hScalarDeriv := hScalar.hasDerivAt
    have hComp := hScalarDeriv.comp_hasFDerivAt x hLine
    have hEq : fderiv ℝ (F j) x = deriv f (P j x + (b - 2 * a)) • P j := hComp.fderiv
    rw [hEq, norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hNorm j)).trans ?_
    exact (hBound _ (by linarith : 0 < 2 * (b - a)) _).trans
      (div_le_div_of_nonneg_left hD.le (sub_pos.mpr hab) (by linarith))
  have hValue (j : Fin 3) : F j x ∈ Icc (0 : ℝ) 1 := cuttingInteriorFactor_mem_Icc _ _ _
  change ‖fderiv ℝ (fun y ↦ ∏ j : Fin 3, F j y) x‖ ≤ _
  rw [fderiv_finsetProd (fun j _ ↦ ((hF j).differentiable (by simp)).differentiableAt)]
  calc
    _ ≤ ∑ j : Fin 3, ‖(∏ l ∈ Finset.univ.erase j, F l x) • fderiv ℝ (F j) x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3, D / (b - a) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun l _ ↦ (hValue l).1)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Finset.prod_le_one₀ (fun l _ ↦ (hValue l).1) (fun l _ ↦ (hValue l).2))).trans (hDeriv j)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- The Stage B rotation on a common chart. Set `a = K` and `b = 3 * K`
for lower counts, or `a = K / 2` and `b = 3 * K / 2` on the upper-count
chart of side `5 * K`. -/
def canonicalExchangeRotationAngle (H a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (Real.pi / 2) * canonicalExchangeInsetCutoff H a b x

theorem canonicalExchangeRotationAngle_eq_zero_of_face {H a b : ℝ} (hab : a < b)
    {x : Fin 3 → ℝ} (j : Fin 3) (hj : x j ≤ a ∨ H - a ≤ x j) :
    canonicalExchangeRotationAngle H a b x = 0 := by
  rw [canonicalExchangeRotationAngle, canonicalExchangeInsetCutoff_eq_zero_of_face hab j hj, mul_zero]

theorem canonicalExchangeRotationAngle_eq_pi_div_two_of_mem {H a b : ℝ} (hab : a < b)
    {x : Fin 3 → ℝ} (hx : x ∈ localExchangeInset H b) :
    canonicalExchangeRotationAngle H a b x = Real.pi / 2 := by
  rw [canonicalExchangeRotationAngle, canonicalExchangeInsetCutoff_eq_one_of_mem hab hx, mul_one]

theorem support_canonicalExchangeRotationAngle_subset {H a b : ℝ} (hab : a < b) :
    Function.support (canonicalExchangeRotationAngle H a b) ⊆ localExchangeInset H a := by
  intro x hx
  by_contra h
  exact hx (by rw [canonicalExchangeRotationAngle, canonicalExchangeInsetCutoff_eq_zero_of_notMem hab h,
    mul_zero])

theorem contDiff_canonicalExchangeRotationAngle (H a b : ℝ) :
    ContDiff ℝ smoothOrder (canonicalExchangeRotationAngle H a b) :=
  contDiff_const.mul (contDiff_canonicalExchangeInsetCutoff H a b)

theorem contDiff_canonicalExchangeRotationAngle_project (L : SideLength) (o : Torus L)
    {H a b : ℝ} (ha : 0 < a) (hab : a < b) (hH : H ≤ L.val) :
    ContDiff ℝ smoothOrder (fun x ↦ localExchangeAngle L o (canonicalExchangeRotationAngle H a b)
      (localExchangeProject L o x)) :=
  contDiff_localExchangeAngle_project L o ha hH (contDiff_canonicalExchangeRotationAngle H a b)
    (support_canonicalExchangeRotationAngle_subset hab)

theorem fderiv_canonicalExchangeRotationAngle_eq_zero_off_collar {H a b : ℝ} (hab : a < b)
    {x : Fin 3 → ℝ} (hx : x ∉ canonicalExchangeCollar H a b) :
    fderiv ℝ (canonicalExchangeRotationAngle H a b) x = 0 := by
  unfold canonicalExchangeRotationAngle
  rw [fderiv_const_mul ((contDiff_canonicalExchangeInsetCutoff H a b).differentiable (by simp)
    |>.differentiableAt), fderiv_canonicalExchangeInsetCutoff_eq_zero_off_collar hab hx, smul_zero]

/-- The lower- and upper-count rotations have a uniform `C / K` derivative bound. -/
theorem exists_canonicalExchangeRotationAngle_fderiv_bound :
    ∃ C > (0 : ℝ), ∀ (H a b : ℝ), a < b → ∀ x,
      ‖fderiv ℝ (canonicalExchangeRotationAngle H a b) x‖ ≤ C / (b - a) := by
  obtain ⟨C, hC, hBound⟩ := exists_canonicalExchangeInsetCutoff_fderiv_bound
  refine ⟨(Real.pi / 2) * C, by positivity, fun H a b hab x ↦ ?_⟩
  unfold canonicalExchangeRotationAngle
  rw [fderiv_const_mul ((contDiff_canonicalExchangeInsetCutoff H a b).differentiable (by simp)
    |>.differentiableAt), norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi / 2), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hBound H a b hab x) (by positivity)

theorem canonicalExchangeRotation_near_pair_stays_in_chart (L : SideLength) (o : Torus L)
    {H a b r : ℝ} (hab : a < b) (hH : H ≤ L.val) (hr : r < a) {x y : Torus L}
    (hx : localExchangeAngle L o (canonicalExchangeRotationAngle H a b) x ≠ 0)
    (hxy : torusDistance L x y ≤ r) : y ∈ localExchangeCell L o H :=
  localExchangeCell_mem_of_torusDistance_le L o hH hr
    (support_canonicalExchangeRotationAngle_subset hab hx) hxy

/-- A near pair involving a rotating point uses ordinary Cartesian
displacement within the common chart. -/
theorem canonicalExchangeRotation_displacement_le (L : SideLength) (o : Torus L)
    {H a b r : ℝ} (hab : a < b) (hH : H ≤ L.val) (hr : r < a) {x y : Torus L}
    (hx : localExchangeAngle L o (canonicalExchangeRotationAngle H a b) x ≠ 0)
    (hxy : torusDistance L x y ≤ r) :
    positionDisplacementNorm (localExchangeLift L o x - localExchangeLift L o y) ≤ r := by
  have hX : localExchangeLift L o x ∈ localExchangeInset H a :=
    support_canonicalExchangeRotationAngle_subset hab hx
  have hY := canonicalExchangeRotation_near_pair_stays_in_chart L o hab hH hr hx hxy
  refine (localExchangeProject_torusDistance_le_iff L o hH hr hX hY).mp ?_
  simpa only [localExchangeProject_lift] using hxy

/-- A pair involving a transferred point has no additional periodized
image interaction whenever the range fits inside the zero margin. -/
theorem canonicalExchangeRotation_periodize_eq (L : SideLength) (o : Torus L)
    (w : BoundedRepulsion) {H a b : ℝ} (hab : a < b) (hH : H ≤ L.val) (hr : w.range < a)
    {x y : Fin 3 → ℝ} (hx : canonicalExchangeRotationAngle H a b x ≠ 0)
    (hy : y ∈ localHalfOpenCube 0 H) :
    w.periodize L (localExchangeProject L o x - localExchangeProject L o y) =
      w.value (WithLp.toLp 2 (x - y)) :=
  localExchangeProject_periodize_eq L o w hH hr (support_canonicalExchangeRotationAngle_subset hab hx) hy

/-- The Stage A spatial zone for lower counts. -/
def canonicalExchangeLowerScreen (H K : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  canonicalExchangeInsetCutoff H (K / 4) (K / 2) x *
    (1 - canonicalExchangeInsetCutoff H (4 * K) (5 * K) x)

theorem canonicalExchangeLowerScreen_mem_Icc (H K : ℝ) (x : Fin 3 → ℝ) :
    canonicalExchangeLowerScreen H K x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := canonicalExchangeInsetCutoff_mem_Icc H (K / 4) (K / 2) x
  obtain ⟨h₃, h₄⟩ := canonicalExchangeInsetCutoff_mem_Icc H (4 * K) (5 * K) x
  exact ⟨mul_nonneg h₁ (sub_nonneg.mpr h₄),
    (mul_le_of_le_one_left (sub_nonneg.mpr h₄) h₂).trans (sub_le_self _ h₃)⟩

theorem contDiff_canonicalExchangeLowerScreen (H K : ℝ) :
    ContDiff ℝ smoothOrder (canonicalExchangeLowerScreen H K) :=
  (contDiff_canonicalExchangeInsetCutoff _ _ _).mul
    (contDiff_const.sub (contDiff_canonicalExchangeInsetCutoff _ _ _))

theorem exists_canonicalExchangeLowerScreen_fderiv_bound :
    ∃ C > (0 : ℝ), ∀ (H : ℝ) {K : ℝ}, 0 < K → ∀ x,
      ‖fderiv ℝ (canonicalExchangeLowerScreen H K) x‖ ≤ C / K := by
  obtain ⟨C, hC, hBound⟩ := exists_canonicalExchangeInsetCutoff_fderiv_bound
  refine ⟨5 * C, by positivity, fun H K hK x ↦ ?_⟩
  let f := canonicalExchangeInsetCutoff H (K / 4) (K / 2)
  let g := canonicalExchangeInsetCutoff H (4 * K) (5 * K)
  have hf : DifferentiableAt ℝ f x :=
    ((contDiff_canonicalExchangeInsetCutoff _ _ _).differentiable (by simp)).differentiableAt
  have hg : DifferentiableAt ℝ g x :=
    ((contDiff_canonicalExchangeInsetCutoff _ _ _).differentiable (by simp)).differentiableAt
  have hF : f x ∈ Icc (0 : ℝ) 1 := canonicalExchangeInsetCutoff_mem_Icc _ _ _ _
  have hG : g x ∈ Icc (0 : ℝ) 1 := canonicalExchangeInsetCutoff_mem_Icc _ _ _ _
  have hEq : fderiv ℝ (canonicalExchangeLowerScreen H K) x =
      f x • -fderiv ℝ g x + (1 - g x) • fderiv ℝ f x := by
    have hComplement : HasFDerivAt (fun y ↦ 1 - g y) (-fderiv ℝ g x) x :=
      hg.hasFDerivAt.const_sub 1
    exact (hf.hasFDerivAt.mul hComplement).fderiv
  rw [hEq]
  calc
    _ ≤ ‖f x • -fderiv ℝ g x‖ + ‖(1 - g x) • fderiv ℝ f x‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ := by
      rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hF.1,
        Real.norm_of_nonneg (sub_nonneg.mpr hG.2)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hF.2)
        (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hG.1))
    _ ≤ C / (5 * K - 4 * K) + C / (K / 2 - K / 4) :=
      add_le_add (hBound H (4 * K) (5 * K) (by linarith) x)
        (hBound H (K / 4) (K / 2) (by linarith) x)
    _ = _ := by
      rw [show 5 * K - 4 * K = K by ring, show K / 2 - K / 4 = K / 4 by ring]
      field_simp
      ring

theorem canonicalExchangeLowerScreen_eq_one {H K : ℝ} (hK : 0 < K) {x : Fin 3 → ℝ}
    (hx : x ∈ canonicalExchangeCollar H (K / 2) (4 * K)) :
    canonicalExchangeLowerScreen H K x = 1 := by
  obtain ⟨h₁, j, hj⟩ := hx
  rw [canonicalExchangeLowerScreen,
    canonicalExchangeInsetCutoff_eq_one_of_mem (by linarith) h₁,
    canonicalExchangeInsetCutoff_eq_zero_of_face (by linarith) j hj, sub_zero, mul_one]

theorem support_canonicalExchangeLowerScreen_subset {H K : ℝ} (hK : 0 < K) :
    Function.support (canonicalExchangeLowerScreen H K) ⊆ canonicalExchangeCollar H (K / 4) (5 * K) := by
  intro x hx
  have hInset : x ∈ localExchangeInset H (K / 4) := by
    by_contra h
    exact hx (by rw [canonicalExchangeLowerScreen,
      canonicalExchangeInsetCutoff_eq_zero_of_notMem (by linarith) h, zero_mul])
  refine ⟨hInset, ?_⟩
  by_contra! h
  have hDeep : x ∈ localExchangeInset H (5 * K) :=
    fun j _ ↦ ⟨(h j).1.le, (h j).2.le⟩
  exact hx (by rw [canonicalExchangeLowerScreen,
    canonicalExchangeInsetCutoff_eq_one_of_mem (by linarith) hDeep, sub_self, mul_zero])

theorem fderiv_canonicalExchangeLowerScreen_eq_zero_off_collar {H K : ℝ} (hK : 0 < K)
    {x : Fin 3 → ℝ} (hx : x ∉ canonicalExchangeCollar H (K / 4) (5 * K)) :
    fderiv ℝ (canonicalExchangeLowerScreen H K) x = 0 := by
  have hOpen := (isClosed_canonicalExchangeCollar H (K / 4) (5 * K)).isOpen_compl
  have hEq : canonicalExchangeLowerScreen H K =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    by_contra h
    exact hy (support_canonicalExchangeLowerScreen_subset hK h)
  rw [hEq.fderiv_eq, fderiv_fun_const, Pi.zero_apply]

theorem contDiff_canonicalExchangeLowerScreen_project (L : SideLength) (o : Torus L)
    {H K : ℝ} (hK : 0 < K) (hH : H ≤ L.val) :
    ContDiff ℝ smoothOrder (fun x ↦ localExchangeAngle L o (canonicalExchangeLowerScreen H K)
      (localExchangeProject L o x)) :=
  contDiff_localExchangeAngle_project L o (by positivity) hH (contDiff_canonicalExchangeLowerScreen H K)
    (fun _ hx ↦ (support_canonicalExchangeLowerScreen_subset hK hx).1)

/-- A possible mixed pair lies in the fully screened zone on the
auxiliary coordinate when its coordinate displacements are at most `K / 2`. -/
theorem canonicalExchangeLowerScreen_eq_one_of_mixed {H K : ℝ} (hK : 0 < K)
    {x y : Fin 3 → ℝ} (hClose : ∀ j, |x j - y j| ≤ K / 2)
    (hMix : ¬ (canonicalExchangeRotationAngle H K (3 * K) x = 0 ∧
        canonicalExchangeRotationAngle H K (3 * K) y = 0) ∧
      ¬ (canonicalExchangeRotationAngle H K (3 * K) x = Real.pi / 2 ∧
        canonicalExchangeRotationAngle H K (3 * K) y = Real.pi / 2)) :
    canonicalExchangeLowerScreen H K y = 1 := by
  apply canonicalExchangeLowerScreen_eq_one hK
  have hab : K < 3 * K := by linarith
  constructor
  · intro j _
    have hxy := abs_le.mp (hClose j)
    constructor
    · by_contra! h
      exact hMix.1 ⟨canonicalExchangeRotationAngle_eq_zero_of_face hab j (Or.inl (by linarith)),
        canonicalExchangeRotationAngle_eq_zero_of_face hab j (Or.inl (by linarith))⟩
    · by_contra! h
      exact hMix.1 ⟨canonicalExchangeRotationAngle_eq_zero_of_face hab j (Or.inr (by linarith)),
        canonicalExchangeRotationAngle_eq_zero_of_face hab j (Or.inr (by linarith))⟩
  · by_contra! h
    have hDeepX : x ∈ localExchangeInset H (3 * K) := by
      intro j _
      obtain ⟨h₁, h₂⟩ := h j
      have hxy := abs_le.mp (hClose j)
      exact ⟨by linarith [hxy.1], by linarith [hxy.2]⟩
    have hDeepY : y ∈ localExchangeInset H (3 * K) := by
      intro j _
      obtain ⟨h₁, h₂⟩ := h j
      exact ⟨by linarith, by linarith⟩
    exact hMix.2 ⟨canonicalExchangeRotationAngle_eq_pi_div_two_of_mem hab hDeepX,
      canonicalExchangeRotationAngle_eq_pi_div_two_of_mem hab hDeepY⟩

/-- The auxiliary spatial cutoff is one for every close mixed pair
after its two positions are expressed on the same torus. -/
theorem canonicalExchangeLowerScreen_eq_one_of_mixed_torus (L : SideLength) (o : Torus L)
    {H K r : ℝ} (hK : 0 < K) (hH : H ≤ L.val) (hr : r ≤ K / 2) {x y : Torus L}
    (hxy : torusDistance L x y ≤ r)
    (hMix : ¬ (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) x = 0 ∧
        localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) y = 0) ∧
      ¬ (localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) x = Real.pi / 2 ∧
        localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K)) y = Real.pi / 2)) :
    localExchangeAngle L o (canonicalExchangeLowerScreen H K) y = 1 := by
  let φ := localExchangeAngle L o (canonicalExchangeRotationAngle H K (3 * K))
  have hab : K < 3 * K := by linarith
  have hRadius : r < K := by linarith
  refine canonicalExchangeLowerScreen_eq_one_of_mixed hK (fun j ↦ ?_) hMix
  by_cases hX : φ x = 0
  · have hY : φ y ≠ 0 := fun h ↦ hMix.1 ⟨hX, h⟩
    have hYX : torusDistance L y x ≤ r := by
      simpa only [torusDistance_comm L y x] using hxy
    have h := canonicalExchangeRotation_displacement_le L o hab hH hRadius hY hYX
    rw [abs_sub_comm]
    exact (coordinate_abs_le_positionDisplacementNorm _ j).trans (h.trans hr)
  · have h := canonicalExchangeRotation_displacement_le L o hab hH hRadius hX hxy
    exact (coordinate_abs_le_positionDisplacementNorm _ j).trans (h.trans hr)

/-- For upper counts the Stage A spatial cutoff is one throughout the
required neighborhood of the support of the Stage B rotation. Both are
expressed in the chart of side `5 * K`. -/
theorem canonicalExchangeUpperScreen_eq_one_near_rotation {K r : ℝ} (hK : 0 < K)
    (hr : 3 * r ≤ K / 4) {x y : Fin 3 → ℝ}
    (hx : canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2) x ≠ 0)
    (hxy : positionDisplacementNorm (x - y) ≤ 3 * r) :
    canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4) y = 1 := by
  apply canonicalExchangeInsetCutoff_eq_one_of_mem (by linarith : K / 8 < K / 4)
  intro j _
  have hX : x ∈ localExchangeInset (5 * K) (K / 2) :=
    support_canonicalExchangeRotationAngle_subset (by linarith : K / 2 < 3 * K / 2) hx
  have hJ : K / 2 ≤ x j ∧ x j ≤ 5 * K - K / 2 := hX j (mem_univ j)
  have hDist := abs_le.mp ((coordinate_abs_le_positionDisplacementNorm (x - y) j).trans (hxy.trans hr))
  change -(K / 4) ≤ x j - y j ∧ x j - y j ≤ K / 4 at hDist
  exact ⟨by linarith [hJ.1, hDist.2], by linarith [hJ.2, hDist.1]⟩

end
end BoseEinstein
