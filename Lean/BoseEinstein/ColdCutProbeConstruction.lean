import BoseEinstein.ColdCutProbeGradient
import BoseEinstein.VacancyMeshGeometry
import OAI.Analysis.HardSphere.Cutoffs.ThreeTorus

/-!
# Smooth cutoffs on the cold sparse probes

The one-coordinate cutoff uses the smooth periodic chord instead of a branch
of the torus distance. Products give a cube cutoff, and disjoint probe
interiors keep the gradient cost independent of the number of probes.
-/

namespace BoseEinstein

open Filter Set
open OAI.PeriodicCutoff
open scoped Topology

universe u

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The open coordinate cube of side `2 * R` at a physical probe center. -/
def coldProbeInterior (L : SideLength) (R : ℝ) (c : Torus L) : Set (Torus L) :=
  univ.pi fun j ↦ Metric.ball (c j) R

/-- The union of the probe interiors. -/
def coldProbeRegion {ι : Type*} (L : SideLength) (S : Finset ι) (c : ι → Torus L)
    (R : ℝ) : Set (Torus L) :=
  ⋃ i ∈ S, coldProbeInterior L R (c i)

/-- The union of the closed concentric half-sized cubes. -/
def coldProbeHalfRegion {ι : Type*} (L : SideLength) (S : Finset ι) (c : ι → Torus L)
    (R : ℝ) : Set (Torus L) :=
  ⋃ i ∈ S, box L.val (R / 2) (c i)

private def coldProbeTransition (R q : ℝ) : ℝ :=
  (q - R ^ 2 / 4) / (R ^ 2 / 12)

private def coldProbeProfile (R q : ℝ) : ℝ :=
  1 - Real.smoothTransition (coldProbeTransition R q)

private theorem coldProbeProfile_mem_Icc (R q : ℝ) : coldProbeProfile R q ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem coldProbeProfile_eq_one {R q : ℝ} (hq : q ≤ R ^ 2 / 4) :
    coldProbeProfile R q = 1 := by
  rw [coldProbeProfile, Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (by positivity)

private theorem coldProbeProfile_eq_zero {R q : ℝ} (hR : 0 < R) (hq : R ^ 2 / 3 ≤ q) :
    coldProbeProfile R q = 0 := by
  rw [coldProbeProfile, Real.smoothTransition.one_of_one_le, sub_self]
  apply (le_div_iff₀ (by positivity : 0 < R ^ 2 / 12)).mpr
  linarith only [hq]

private theorem coldProbeChord_threshold (L : SideLength) {R : ℝ} (hR : 0 < R)
    {x c : AddCircle L.val} (hx : R ≤ dist x c) : R ^ 2 / 3 < chord L.val (x - c) := by
  have hπ : (Real.pi / 2) ^ 2 < 3 := by
    have hπ' : Real.pi / 2 < (3.15 : ℝ) / 2 := by linarith [Real.pi_lt_d2]
    nlinarith only [(sq_lt_sq₀ (by positivity) (by positivity)).mpr hπ']
  have hc := norm_sq_le_chord L.val (x - c)
  rw [← dist_eq_norm] at hc
  have hR' := (sq_le_sq₀ hR.le dist_nonneg).mpr hx
  by_contra! h
  have hlt := mul_lt_mul_of_pos_right hπ (show 0 < R ^ 2 / 3 by positivity)
  have hle := mul_le_mul_of_nonneg_left h (sq_nonneg (Real.pi / 2))
  linarith only [hc, hR', hlt, hle]

private def coldSingleProbe (L : SideLength) (R : ℝ) (c x : Torus L) : ℝ :=
  ∏ j : Fin 3, coldProbeProfile R (chord L.val (x j - c j))

/-- The sum of the smooth cube cutoffs at the chosen probe centers. -/
def coldProbeCutoff {ι : Type*} (L : SideLength) (S : Finset ι) (c : ι → Torus L)
    (R : ℝ) (x : Torus L) : ℝ :=
  ∑ i ∈ S, coldSingleProbe L R (c i) x

private theorem coldSingleProbe_continuous (L : SideLength) (R : ℝ) (c : Torus L) :
    Continuous (coldSingleProbe L R c) := by
  unfold coldSingleProbe
  apply continuous_finsetProd
  intro j _
  have hsub : Continuous (fun x : Torus L ↦ x j - c j) := (continuous_apply j).sub continuous_const
  have h := (chord_continuous L.val).comp hsub
  exact continuous_const.sub (Real.smoothTransition.continuous.comp
    ((h.sub continuous_const).div_const _))

private theorem coldSingleProbe_mem_Icc (L : SideLength) (R : ℝ) (c x : Torus L) :
    coldSingleProbe L R c x ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ ↦ (coldProbeProfile_mem_Icc _ _).1),
    Finset.prod_le_one₀ (fun _ _ ↦ (coldProbeProfile_mem_Icc _ _).1)
      (fun _ _ ↦ (coldProbeProfile_mem_Icc _ _).2)⟩

private theorem coldSingleProbe_eq_one (L : SideLength) {R : ℝ} (hR : 0 < R)
    {c x : Torus L} (hx : x ∈ box L.val (R / 2) c) : coldSingleProbe L R c x = 1 := by
  apply Finset.prod_eq_one
  intro j _
  have hd : dist (x j) (c j) ≤ R / 2 := mem_univ_pi.mp hx j
  have h := (sq_le_sq₀ dist_nonneg (by positivity)).mpr hd
  have hc := chord_le_norm_sq L.val (x j - c j)
  rw [← dist_eq_norm] at hc
  exact coldProbeProfile_eq_one (by nlinarith only [h, hc])

private theorem coldSingleProbe_eventually_zero (L : SideLength) {R : ℝ} (hR : 0 < R)
    {c x : Torus L} (hx : x ∉ coldProbeInterior L R c) :
    coldSingleProbe L R c =ᶠ[𝓝 x] fun _ ↦ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, R ≤ dist (x j) (c j) := by
    by_contra! h
    exact hx (mem_univ_pi.mpr h)
  have hsub : Continuous (fun x : Torus L ↦ x j - c j) := (continuous_apply j).sub continuous_const
  have h := (chord_continuous L.val).comp hsub
  have hgt := coldProbeChord_threshold L hR hj
  have hq := h.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)
  filter_upwards [hq] with y hy
  change R ^ 2 / 3 < chord L.val (y j - c j) at hy
  exact Finset.prod_eq_zero (Finset.mem_univ j) (coldProbeProfile_eq_zero hR hy.le)

private def coldProbeProfileLift (L : SideLength) (R : ℝ) (t : ℝ) : ℝ :=
  coldProbeProfile R (chordLift L.val t)

private theorem coldProbeProfileLift_contDiff (L : SideLength) (R : ℝ) :
    ContDiff ℝ smoothOrder (coldProbeProfileLift L R) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((chordLift_smooth L.val).sub contDiff_const).div_const _))

private theorem coldProbeLift_single (L : SideLength) (R : ℝ) (c : Torus L) (y : Fin 3 → ℝ) :
    coldProbeLift L (coldSingleProbe L R c) y =
      ∏ j : Fin 3, coldProbeProfileLift L R (y j - liftedCoordinate L (c j)) := by
  unfold coldProbeLift coldSingleProbe
  apply Finset.prod_congr rfl
  intro j _
  have h : ((liftedCoordinate L (c j) : ℝ) : AddCircle L.val) = c j := AddCircle.coe_equivIco
  have hsub := map_sub (QuotientAddGroup.mk' (AddSubgroup.zmultiples L.val))
    (y j) (liftedCoordinate L (c j))
  change ((y j - liftedCoordinate L (c j) : ℝ) : AddCircle L.val) =
    (y j : AddCircle L.val) - (liftedCoordinate L (c j) : AddCircle L.val) at hsub
  rw [h] at hsub
  change coldProbeProfile R (chord L.val ((y j : AddCircle L.val) - c j)) =
    coldProbeProfile R (chordLift L.val (y j - liftedCoordinate L (c j)))
  rw [← hsub, chord_coe]

private theorem coldSingleProbeLift_contDiff (L : SideLength) (R : ℝ) (c : Torus L) :
    ContDiff ℝ smoothOrder (coldProbeLift L (coldSingleProbe L R c)) := by
  rw [funext (coldProbeLift_single L R c)]
  exact contDiff_prod (fun j _ ↦
    (coldProbeProfileLift_contDiff L R).comp ((contDiff_apply ℝ ℝ j).sub contDiff_const))

private theorem coldProbeProfileLift_hasDerivAt (L : SideLength) (R t : ℝ) :
    HasDerivAt (coldProbeProfileLift L R)
      (-(deriv Real.smoothTransition (coldProbeTransition R (chordLift L.val t)) *
        (deriv (chordLift L.val) t / (R ^ 2 / 12)))) t :=
  ((transition_derivative _).comp t
    ((((chordLift_smooth L.val).differentiable (by simp) t).hasDerivAt.sub_const _).div_const _)).const_sub 1

private theorem coldProbeProfileLift_deriv_sq_le (L : SideLength) {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hBound : ∀ t, |deriv Real.smoothTransition t| ≤ M) (t : ℝ) :
    deriv (coldProbeProfileLift L R) t ^ 2 ≤ 192 * M ^ 2 / R ^ 2 := by
  let a := coldProbeTransition R (chordLift L.val t)
  rw [(coldProbeProfileLift_hasDerivAt L R t).deriv]
  change (-(deriv Real.smoothTransition a * (deriv (chordLift L.val) t / (R ^ 2 / 12)))) ^ 2 ≤ _
  by_cases ha : a ∈ Icc (0 : ℝ) 1
  · have hq : chordLift L.val t ≤ R ^ 2 / 3 := by
      have h := (div_le_iff₀ (show 0 < R ^ 2 / 12 by positivity)).mp ha.2
      change chordLift L.val t - R ^ 2 / 4 ≤ 1 * (R ^ 2 / 12) at h
      linarith only [h]
    have hd : deriv (chordLift L.val) t ^ 2 ≤ 4 * (R ^ 2 / 3) :=
      (chordLift_derivative_sq_le L.val t).trans (mul_le_mul_of_nonneg_left hq (by norm_num))
    have hb : deriv Real.smoothTransition a ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (deriv Real.smoothTransition a)]
      exact (sq_le_sq₀ (abs_nonneg _) hM).mpr (hBound a)
    calc
      _ = (deriv Real.smoothTransition a ^ 2 * deriv (chordLift L.val) t ^ 2) /
          (R ^ 2 / 12) ^ 2 := by ring
      _ ≤ (M ^ 2 * (4 * (R ^ 2 / 3))) / (R ^ 2 / 12) ^ 2 := by gcongr
      _ = _ := by field_simp [hR.ne']; ring
  · rw [transition_deriv_eq_zero ha, zero_mul, neg_zero, zero_pow (by norm_num)]
    positivity

private theorem coldSingleProbePartial_eq_zero (L : SideLength) {R : ℝ} (hR : 0 < R)
    {c x : Torus L} (hx : x ∉ coldProbeInterior L R c) (j : Fin 3) :
    coldProbePartial L (coldSingleProbe L R c) j x = 0 := by
  let y (k : Fin 3) := liftedCoordinate L (x k)
  let p (v : Fin 3 → ℝ) : Torus L := fun k ↦ (v k : AddCircle L.val)
  have hp : Continuous p := continuous_pi fun k ↦ (AddCircle.continuous_mk' L.val).comp (continuous_apply k)
  have hy : p y = x := funext fun _ ↦ AddCircle.coe_equivIco
  have he := coldSingleProbe_eventually_zero L hR hx
  rw [← hy] at he
  have hh : coldProbeLift L (coldSingleProbe L R c) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
    he.comp_tendsto hp.continuousAt
  unfold coldProbePartial
  rw [hh.fderiv_eq]
  simp only [fderiv_fun_const, Pi.zero_apply]
  rfl

private theorem coldSingleProbePartial_sq_le (L : SideLength) {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hBound : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (c x : Torus L) (j : Fin 3) :
    coldProbePartial L (coldSingleProbe L R c) j x ^ 2 ≤ 192 * M ^ 2 / R ^ 2 := by
  let y (k : Fin 3) := liftedCoordinate L (x k)
  let a (k : Fin 3) := liftedCoordinate L (c k)
  let q (k : Fin 3) (v : Fin 3 → ℝ) := coldProbeProfileLift L R (v k - a k)
  let P (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let d (k : Fin 3) := deriv (coldProbeProfileLift L R) (y k - a k)
  have hq (k : Fin 3) : HasFDerivAt (q k) (d k • P k) y := by
    have h := ((coldProbeProfileLift_contDiff L R).differentiable (by simp) (y k - a k)).hasDerivAt
    have hP : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v k - a k) (P k) y :=
      (P k).hasFDerivAt.sub_const (a k)
    simpa only [Function.comp_def, q, d] using h.comp_hasFDerivAt y hP
  have hh := (HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin 3)))
    (fun k _ ↦ hq k)).fderiv
  change fderiv ℝ (fun v ↦ ∏ k : Fin 3, q k v) y =
    ∑ k : Fin 3, (∏ l ∈ Finset.univ.erase k, q l y) • (d k • P k) at hh
  have heq : coldProbePartial L (coldSingleProbe L R c) j x =
      (∏ l ∈ Finset.univ.erase j, q l y) * d j := by
    unfold coldProbePartial
    rw [funext (coldProbeLift_single L R c)]
    change fderiv ℝ (fun v ↦ ∏ k : Fin 3, q k v) y (Pi.single j 1) = _
    rw [hh]
    simp only [sum_apply, smul_apply, P,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · simp
  have hP₀ : 0 ≤ ∏ l ∈ Finset.univ.erase j, q l y :=
    Finset.prod_nonneg fun _ _ ↦ (coldProbeProfile_mem_Icc _ _).1
  have hP₁ : (∏ l ∈ Finset.univ.erase j, q l y) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ (coldProbeProfile_mem_Icc _ _).1)
      (fun _ _ ↦ (coldProbeProfile_mem_Icc _ _).2)
  rw [heq, mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg (d j)) (pow_le_one₀ hP₀ hP₁)).trans
    (coldProbeProfileLift_deriv_sq_le L hR hM hBound _)

variable {ι : Type*} (L : SideLength) (S : Finset ι) (c : ι → Torus L)

theorem continuous_coldProbeCutoff (R : ℝ) : Continuous (coldProbeCutoff L S c R) :=
  continuous_finsetSum S (fun i _ ↦ coldSingleProbe_continuous L R (c i))

theorem contDiff_coldProbeCutoff (R : ℝ) :
    ContDiff ℝ smoothOrder (coldProbeLift L (coldProbeCutoff L S c R)) := by
  change ContDiff ℝ smoothOrder (fun y ↦ ∑ i ∈ S, coldProbeLift L (coldSingleProbe L R (c i)) y)
  exact ContDiff.sum (fun i _ ↦ coldSingleProbeLift_contDiff L R (c i))

private theorem coldProbePartial_cutoff (R : ℝ) (j : Fin 3) (x : Torus L) :
    coldProbePartial L (coldProbeCutoff L S c R) j x =
      ∑ i ∈ S, coldProbePartial L (coldSingleProbe L R (c i)) j x := by
  let y (k : Fin 3) := liftedCoordinate L (x k)
  change fderiv ℝ (fun z ↦ ∑ i ∈ S, coldProbeLift L (coldSingleProbe L R (c i)) z) y
    (Pi.single j 1) = _
  rw [fderiv_fun_sum fun i _ ↦ (coldSingleProbeLift_contDiff L R (c i)).differentiable (by simp) y]
  simp only [sum_apply, coldProbePartial]
  rfl

private theorem coldProbeCutoff_of_mem {R : ℝ} (hR : 0 < R)
    (hDisj : Set.PairwiseDisjoint (↑S : Set ι) (fun i ↦ coldProbeInterior L R (c i)))
    {i : ι} (hi : i ∈ S) {x : Torus L} (hx : x ∈ coldProbeInterior L R (c i)) :
    coldProbeCutoff L S c R x = coldSingleProbe L R (c i) x ∧
      ∀ j, coldProbePartial L (coldProbeCutoff L S c R) j x =
        coldProbePartial L (coldSingleProbe L R (c i)) j x := by
  have hout (k : ι) (hk : k ∈ S) (hki : k ≠ i) : x ∉ coldProbeInterior L R (c k) :=
    fun hxk ↦ (Set.disjoint_left.mp (hDisj hk hi hki)) hxk hx
  constructor
  · unfold coldProbeCutoff
    exact Finset.sum_eq_single_of_mem i hi
      (fun k hk hki ↦ (coldSingleProbe_eventually_zero L hR (hout k hk hki)).eq_of_nhds)
  · intro j
    rw [coldProbePartial_cutoff]
    exact Finset.sum_eq_single_of_mem i hi
      (fun k hk hki ↦ coldSingleProbePartial_eq_zero L hR (hout k hk hki) j)

private theorem coldProbeCutoff_of_notMem {R : ℝ} (hR : 0 < R) {x : Torus L}
    (hx : x ∉ coldProbeRegion L S c R) :
    coldProbeCutoff L S c R x = 0 ∧ ∀ j, coldProbePartial L (coldProbeCutoff L S c R) j x = 0 := by
  have hout (i : ι) (hi : i ∈ S) : x ∉ coldProbeInterior L R (c i) :=
    fun h ↦ hx (mem_iUnion₂.mpr ⟨i, hi, h⟩)
  constructor
  · exact Finset.sum_eq_zero fun i hi ↦ (coldSingleProbe_eventually_zero L hR (hout i hi)).eq_of_nhds
  · intro j
    rw [coldProbePartial_cutoff]
    exact Finset.sum_eq_zero fun i hi ↦ coldSingleProbePartial_eq_zero L hR (hout i hi) j

private theorem coldProbeHalf_mem_interior {R : ℝ} (hR : 0 < R) {c x : Torus L}
    (hx : x ∈ box L.val (R / 2) c) : x ∈ coldProbeInterior L R c :=
  mem_univ_pi.mpr fun j ↦ lt_of_le_of_lt (mem_univ_pi.mp hx j) (half_lt_self hR)

theorem isOpen_coldProbeRegion (R : ℝ) : IsOpen (coldProbeRegion L S c R) := by
  refine isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ ?_
  exact isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball

theorem measurableSet_coldProbeHalfRegion (R : ℝ) : MeasurableSet (coldProbeHalfRegion L S c R) :=
  S.measurableSet_biUnion fun i _ ↦ box_measurable L.val (R / 2) (c i)

/-- The cutoff for disjoint cube interiors takes values in `[0,1]` and has
the closed half cubes as a plateau. The gradient constant is universal. -/
theorem coldProbeCutoff_spec :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Type u} (L : SideLength) (S : Finset κ) (c : κ → Torus L)
      {R : ℝ}, 0 < R →
      Set.PairwiseDisjoint (↑S : Set κ) (fun i ↦ coldProbeInterior L R (c i)) →
      (∀ x, coldProbeCutoff L S c R x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ coldProbeRegion L S c R, coldProbeCutoff L S c R x = 0) ∧
      (∀ x ∈ coldProbeHalfRegion L S c R, coldProbeCutoff L S c R x = 1) ∧
      ∀ x, (∑ j, coldProbePartial L (coldProbeCutoff L S c R) j x ^ 2) ≤ C / R ^ 2 := by
  obtain ⟨M, hM, hBound⟩ := exists_transition_bound
  refine ⟨576 * M ^ 2, by positivity, fun L' S' c' R hR hDisj ↦ ?_⟩
  refine ⟨?_, fun x hx ↦ (coldProbeCutoff_of_notMem L' S' c' hR hx).1, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ coldProbeRegion L' S' c' R
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      rw [(coldProbeCutoff_of_mem L' S' c' hR hDisj hi hxi).1]
      exact coldSingleProbe_mem_Icc L' R (c' i) x
    · rw [(coldProbeCutoff_of_notMem L' S' c' hR hx).1]
      exact ⟨le_rfl, zero_le_one⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    rw [(coldProbeCutoff_of_mem L' S' c' hR hDisj hi (coldProbeHalf_mem_interior L' hR hxi)).1]
    exact coldSingleProbe_eq_one L' hR hxi
  · intro x
    calc
      _ ≤ ∑ _j : Fin 3, 192 * M ^ 2 / R ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hx : x ∈ coldProbeRegion L' S' c' R
        · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
          rw [(coldProbeCutoff_of_mem L' S' c' hR hDisj hi hxi).2 j]
          exact coldSingleProbePartial_sq_le L' hR hM.le hBound (c' i) x j
        · rw [(coldProbeCutoff_of_notMem L' S' c' hR hx).2 j, zero_pow (by norm_num)]
          positivity
      _ = _ := by simp; ring

/-- The gradient of the squared field retains the field as a factor. -/
theorem sum_coldProbePartial_sq_field_le (L : SideLength) {η : Torus L → ℝ}
    (hη : ContDiff ℝ smoothOrder (coldProbeLift L η)) {K : ℝ}
    (hK : ∀ x, (∑ j, coldProbePartial L η j x ^ 2) ≤ K) (x : Torus L) :
    (∑ j, coldProbePartial L (fun z ↦ η z ^ 2) j x ^ 2) ≤ 4 * K * η x ^ 2 := by
  let y (j : Fin 3) := liftedCoordinate L (x j)
  have hy : coldProbeLift L η y = η x :=
    congrArg η (funext fun _ ↦ AddCircle.coe_equivIco)
  have hD := ((hη.differentiable (by simp) y).hasFDerivAt.pow 2).fderiv
  have heq (j : Fin 3) : coldProbePartial L (fun z ↦ η z ^ 2) j x =
      2 * η x * coldProbePartial L η j x := by
    change fderiv ℝ (fun z ↦ coldProbeLift L η z ^ 2) y (Pi.single j 1) =
      2 * η x * (fderiv ℝ (coldProbeLift L η) y) (Pi.single j 1)
    rw [hD, hy]
    simp [smul_apply]
  simp_rw [heq, mul_pow (2 * η x), ← Finset.mul_sum]
  calc
    _ ≤ (2 * η x) ^ 2 * K := mul_le_mul_of_nonneg_left (hK x) (sq_nonneg _)
    _ = _ := by ring

private theorem coldProbeInterior_subset_meshCell (L : SideLength) {m : ℕ} (hm : 0 < m)
    (i : Fin 3 → Fin m) {R : ℝ} (hR : R ≤ torusMeshWidth L m / 2) :
    coldProbeInterior L R (torusMeshCenter L i) ⊆ torusMeshCell L i := by
  intro x hx
  apply mem_univ_pi.mpr
  intro j
  let d := torusMeshWidth L m
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd : 0 < d := div_pos L.property hmR
  have hL : d * (m : ℝ) = L.val := div_mul_cancel₀ _ hmR.ne'
  let a := d * ((i j).val + 1 / 2 : ℝ)
  have hdist : dist (x j) (torusMeshCenter L i j) < R := mem_univ_pi.mp hx j
  rw [dist_eq_norm] at hdist
  obtain ⟨t, ht, _, hnorm⟩ := centered_representative L.val (x j - torusMeshCenter L i j)
  have habs : |t| < d / 2 := (hnorm ▸ hdist).trans_le hR
  have hlo : d * (i j).val < a + t := by
    dsimp [a]
    linarith only [(abs_lt.mp habs).1]
  have hhi : a + t < d * ((i j).val + 1 : ℝ) := by
    dsimp [a]
    nlinarith only [(abs_lt.mp habs).2]
  have hmj : ((i j).val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (i j).isLt
  have hChart : a + t ∈ Ioc 0 (0 + L.val) := by
    rw [zero_add]
    refine ⟨lt_of_le_of_lt (mul_nonneg hd.le (Nat.cast_nonneg _)) hlo, hhi.le.trans ?_⟩
    rw [← hL]
    exact mul_le_mul_of_nonneg_left hmj hd.le
  have hp : ((a + t : ℝ) : AddCircle L.val) = x j := by
    rw [AddCircle.coe_add, ht]
    change torusMeshCenter L i j + (x j - torusMeshCenter L i j) = x j
    abel
  change ((AddCircle.equivIoc L.val 0) (x j)).val ∈
    Ioc (d * (i j).val) (d * (↑((i j).val + 1) : ℝ))
  rw [← hp, AddCircle.equivIoc_coe_eq hChart]
  exact ⟨hlo, by simpa only [Nat.cast_add, Nat.cast_one] using hhi.le⟩

/-- Probes cut from distinct cells have disjoint interiors, including
when the relative side is one and their boundaries touch. -/
theorem pairwiseDisjoint_coldProbeInterior_mesh (L : SideLength) {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin 3 → Fin m)) {R : ℝ} (hR : R ≤ torusMeshWidth L m / 2) :
    Set.PairwiseDisjoint (↑S : Set (Fin 3 → Fin m))
      (fun i ↦ coldProbeInterior L R (torusMeshCenter L i)) := by
  intro i _ j _ hij
  exact (pairwise_disjoint_torusMeshCell L hm hij).mono
    (coldProbeInterior_subset_meshCell L hm i hR) (coldProbeInterior_subset_meshCell L hm j hR)

/-- At fixed relative side, the cutoff and its square have the indicator
sandwich and the inverse-square gradient costs on the physical fine mesh. -/
theorem coldProbeCutoff_mesh_spec {relativeSide : ℝ} (hSide : 0 < relativeSide)
    (hSide₁ : relativeSide ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : SideLength) {m : ℕ} (_ : 0 < m)
      (S : Finset (Fin 3 → Fin m)),
      let r := torusMeshWidth L m
      let R := relativeSide * r / 2
      let c := torusMeshCenter L (m := m)
      let D := coldProbeRegion L S c R
      let H := coldProbeHalfRegion L S c R
      let η := coldProbeCutoff L S c R
      Continuous η ∧ ContDiff ℝ smoothOrder (coldProbeLift L η) ∧
      (∀ x, H.indicator (fun _ ↦ (1 : ℝ)) x ≤ η x ∧ η x ≤ D.indicator (fun _ ↦ 1) x ∧
        H.indicator (fun _ ↦ (1 : ℝ)) x ≤ η x ^ 2 ∧ η x ^ 2 ≤ D.indicator (fun _ ↦ 1) x) ∧
      (∀ x, (∑ j, coldProbePartial L η j x ^ 2) ≤ C / r ^ 2) ∧
      ∀ x, (∑ j, coldProbePartial L (fun z ↦ η z ^ 2) j x ^ 2) ≤
        4 * (C / r ^ 2) * η x ^ 2 := by
  obtain ⟨C₀, hC₀, hspec⟩ := coldProbeCutoff_spec
  refine ⟨4 * C₀ / relativeSide ^ 2, by positivity, fun L m hm S ↦ ?_⟩
  dsimp only
  let r := torusMeshWidth L m
  let R := relativeSide * r / 2
  let c := torusMeshCenter L (m := m)
  let η := coldProbeCutoff L S c R
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  have hR : 0 < R := div_pos (mul_pos hSide hr) (by norm_num)
  have hR₁ : R ≤ r / 2 := by
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hr.le hSide₁) (by norm_num)
  have hDisj := pairwiseDisjoint_coldProbeInterior_mesh L hm S hR₁
  obtain ⟨hη, hzero, hone, hbound⟩ := hspec L S c hR hDisj
  have hsmooth := contDiff_coldProbeCutoff L S c R
  have hscale : C₀ / R ^ 2 = (4 * C₀ / relativeSide ^ 2) / r ^ 2 := by
    dsimp only [R]
    field_simp [hSide.ne', hr.ne']
    ring
  rw [hscale] at hbound
  refine ⟨continuous_coldProbeCutoff L S c R, hsmooth, ?_, hbound,
    sum_coldProbePartial_sq_field_le L hsmooth hbound⟩
  intro x
  change (coldProbeHalfRegion L S c R).indicator (fun _ ↦ (1 : ℝ)) x ≤ η x ∧
    η x ≤ (coldProbeRegion L S c R).indicator (fun _ ↦ 1) x ∧
    (coldProbeHalfRegion L S c R).indicator (fun _ ↦ (1 : ℝ)) x ≤ η x ^ 2 ∧
    η x ^ 2 ≤ (coldProbeRegion L S c R).indicator (fun _ ↦ 1) x
  have hlo : (coldProbeHalfRegion L S c R).indicator (fun _ ↦ (1 : ℝ)) x ≤ η x ∧
      (coldProbeHalfRegion L S c R).indicator (fun _ ↦ (1 : ℝ)) x ≤ η x ^ 2 := by
    by_cases hx : x ∈ coldProbeHalfRegion L S c R
    · simp [indicator_of_mem hx, hone x hx, η]
    · simpa only [indicator_of_notMem hx, Pi.zero_apply] using
        And.intro (hη x).1 (sq_nonneg (η x))
  have hhi : η x ≤ (coldProbeRegion L S c R).indicator (fun _ ↦ (1 : ℝ)) x ∧
      η x ^ 2 ≤ (coldProbeRegion L S c R).indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ coldProbeRegion L S c R
    · simpa only [indicator_of_mem hx] using And.intro (hη x).2 (pow_le_one₀ (hη x).1 (hη x).2)
    · simp [indicator_of_notMem hx, hzero x hx, η]
  exact ⟨hlo.1, hhi.1, hlo.2, hhi.2⟩

end
end BoseEinstein
