import BoseEinstein.CanonicalMarkedIrregularLift

/-! # Wiener tails for the two physical GoodSite regularity scales -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal

open private singletonMeshOscillation_freeTrajectory_iff from BoseEinstein.SingletonMeshOscillation

noncomputable section

/-- The two physical time scales used in the regularity test. -/
def goodSiteOscillationTime (u : ℝ) : Bool → ℝ
  | false => u ^ (1 / 4 : ℝ)
  | true => u ^ (7 / 4 : ℝ)

/-- The two maximal Euclidean oscillations used at these time scales. -/
def goodSiteOscillationCutoff (u : ℝ) : Bool → ℝ
  | false => u ^ (1 / 16 : ℝ) / 10
  | true => u ^ (4 / 5 : ℝ)

/-- A physical interval on the lifted elementary piece violates one
of the two modulus tests. Time is normalized to the unit interval. -/
def goodSiteLiftIrregular (t u : ℝ) (ζ : EuclideanPath) : Prop :=
  ∃ j : Bool, ∃ a b : Time, t * |(a : ℝ) - (b : ℝ)| ≤ goodSiteOscillationTime u j ∧
    goodSiteOscillationCutoff u j < liftedDiameter a b ζ

/-- A measurable projected test containing every physically irregular lift. -/
def goodSiteProjectedIrregular (L : SideLength) (t u : ℝ) : Set (ConfigurationPath 1 L) :=
  ⋃ j : Bool, singletonMeshOscillation L ⌊t / goodSiteOscillationTime u j⌋₊ (goodSiteOscillationCutoff u j / 2)

theorem measurableSet_goodSiteProjectedIrregular (L : SideLength) (t u : ℝ) :
    MeasurableSet (goodSiteProjectedIrregular L t u) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_singletonMeshOscillation L _ _

theorem goodSiteProjectedIrregular_freeTrajectory_iff (L : SideLength) (t u : ℝ)
    (w : CoordinatePaths 1) (X : Configuration ⟨1, L⟩) :
    freeTrajectory 1 L t w X ∈ goodSiteProjectedIrregular L t u ↔
      freeTrajectory 1 L t w 0 ∈ goodSiteProjectedIrregular L t u := by
  simp only [goodSiteProjectedIrregular, mem_iUnion, singletonMeshOscillation_freeTrajectory_iff]

private theorem goodSiteOscillationTime_pos {u : ℝ} (hu : 0 < u) (j : Bool) :
    0 < goodSiteOscillationTime u j := by cases j <;> exact Real.rpow_pos_of_pos hu _

private theorem goodSiteOscillationCutoff_nonneg {u : ℝ} (hu : 0 < u) (j : Bool) :
    0 ≤ goodSiteOscillationCutoff u j := by cases j <;> simp only [goodSiteOscillationCutoff] <;> positivity

private theorem goodSiteMesh_pos_and_step {t τ : ℝ} (hτ : 0 < τ) (ht : τ ≤ t) :
    0 < ⌊t / τ⌋₊ ∧ t / (⌊t / τ⌋₊ : ℝ) ≤ 2 * τ := by
  have h₁ : 1 ≤ t / τ := (le_div_iff₀ hτ).mpr (by linarith)
  have hn : 1 ≤ ⌊t / τ⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using h₁)
  have hn' : 1 ≤ (⌊t / τ⌋₊ : ℝ) := by exact_mod_cast hn
  have hFloor := Nat.lt_floor_add_one (t / τ)
  have hRatio : t / τ ≤ 2 * (⌊t / τ⌋₊ : ℝ) := by linarith
  refine ⟨hn, (div_le_iff₀ (zero_lt_one.trans_le hn')).mpr ?_⟩
  simpa only [mul_assoc, mul_comm τ (⌊t / τ⌋₊ : ℝ)] using (div_le_iff₀ hτ).mp hRatio

theorem goodSiteLiftIrregular_mem_projected {L : SideLength} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hTime : ∀ j, goodSiteOscillationTime u j ≤ t)
    (hSide : ∀ j, goodSiteOscillationCutoff u j < L.val / 2)
    {ω : ConfigurationPath 1 L} {ζ : EuclideanPath} (hζ : IsPathLift ω ζ) :
    goodSiteLiftIrregular t u ζ → ω ∈ goodSiteProjectedIrregular L t u := by
  rintro ⟨j, a, b, hgap, hViolates⟩
  by_contra hω
  have hMesh : ω ∉ singletonMeshOscillation L ⌊t / goodSiteOscillationTime u j⌋₊ (goodSiteOscillationCutoff u j / 2) :=
    fun h ↦ hω (mem_iUnion.mpr ⟨j, h⟩)
  let s := goodSiteOscillationTime u j
  let m := ⌊t / s⌋₊
  have hs : 0 < s := goodSiteOscillationTime_pos hu j
  have hm : 0 < m := (goodSiteMesh_pos_and_step hs (hTime j)).1
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hSame : 2 * (goodSiteOscillationCutoff u j / 2) = goodSiteOscillationCutoff u j := by ring
  have hShort : |(a : ℝ) - (b : ℝ)| ≤ 1 / (m : ℝ) := by
    have hFirst : |(a : ℝ) - (b : ℝ)| ≤ s / t := (le_div_iff₀ ht).mpr (by
      simpa only [mul_comm t] using hgap)
    have hFloor : (m : ℝ) ≤ t / s := Nat.floor_le (div_nonneg ht.le hs.le)
    have hMul := (le_div_iff₀ hs).mp hFloor
    exact hFirst.trans ((div_le_div_iff₀ ht hm').mpr (by simpa only [mul_comm s (m : ℝ), one_mul] using hMul))
  have hSmall : 2 * (goodSiteOscillationCutoff u j / 2) < L.val / 2 := hSame.trans_lt (hSide j)
  have hLift := liftedDiameter_le_of_not_mem_singletonMeshOscillation hm
    (div_nonneg (goodSiteOscillationCutoff_nonneg hu j) (by norm_num)) hSmall hζ hMesh a b hShort
  rw [hSame] at hLift
  exact hViolates.not_ge hLift

private theorem goodSiteGaussianRatio_eq {u : ℝ} (hu : 0 < u) (j : Bool) :
    (((goodSiteOscillationCutoff u j / 2) / Real.sqrt (2 * goodSiteOscillationTime u j)) / 36) ^ 2 =
    if j then u ^ (-(3 / 20) : ℝ) / 10368 else u ^ (-(1 / 8) : ℝ) / 1036800 := by
  have hτ : 0 < goodSiteOscillationTime u j := goodSiteOscillationTime_pos hu j
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
  cases j
  · change (((u ^ (1 / 16 : ℝ) / 10) / 2) ^ 2 / (2 * u ^ (1 / 4 : ℝ))) / (36 : ℝ) ^ 2 = _
    have hExp : (u ^ (1 / 16 : ℝ)) ^ 2 / u ^ (1 / 4 : ℝ) = u ^ (-(1 / 8) : ℝ) := by
      rw [← Real.rpow_mul_natCast hu.le, ← Real.rpow_sub hu]
      norm_num
    rw [ite_eq_right Bool.false_ne_true, ← hExp]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hu (1 / 4 : ℝ))]
    ring
  · change (((u ^ (4 / 5 : ℝ)) / 2) ^ 2 / (2 * u ^ (7 / 4 : ℝ))) / (36 : ℝ) ^ 2 = _
    have hExp : (u ^ (4 / 5 : ℝ)) ^ 2 / u ^ (7 / 4 : ℝ) = u ^ (-(3 / 20) : ℝ) := by
      rw [← Real.rpow_mul_natCast hu.le, ← Real.rpow_sub hu]
      norm_num
    rw [ite_eq_left rfl, ← hExp]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hu (7 / 4 : ℝ))]
    ring

/-- A size-independent Wiener bound for the projected exceptional set.
The two Gaussian exponents use the exact powers of `u` from the physical
regularity test. -/
theorem exists_goodSiteProjectedIrregular_wiener_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      ∀ (L : SideLength) {t u : ℝ}, 0 < t → 0 < u → (∀ j, goodSiteOscillationTime u j ≤ t) →
      coordinateWiener 1 {w | freeTrajectory 1 L t w 0 ∈ goodSiteProjectedIrregular L t u} ≤
        (⌊t / goodSiteOscillationTime u false⌋₊ : ℝ≥0∞) * (3 * M * ENNReal.ofReal (Real.exp
          (-c * (u ^ (-(1 / 8) : ℝ) / 1036800)))) +
        (⌊t / goodSiteOscillationTime u true⌋₊ : ℝ≥0∞) * (3 * M * ENNReal.ofReal (Real.exp
          (-c * (u ^ (-(3 / 20) : ℝ) / 10368)))) := by
  obtain ⟨c, M, hc, hM, hTail⟩ := wiener_norm_gaussian_tail
  refine ⟨c, hc, M, hM.ne, fun L t u ht hu hTime ↦ ?_⟩
  let E (j : Bool) := {w | freeTrajectory 1 L t w 0 ∈
    singletonMeshOscillation L ⌊t / goodSiteOscillationTime u j⌋₊ (goodSiteOscillationCutoff u j / 2)}
  have hUnion : {w | freeTrajectory 1 L t w 0 ∈ goodSiteProjectedIrregular L t u} = E false ∪ E true := by
    ext w
    simp [goodSiteProjectedIrregular, Bool.exists_bool, E]
  have hOne (j : Bool) := by
    have hτ := goodSiteOscillationTime_pos hu j
    have hτ₂ : 0 < 2 * goodSiteOscillationTime u j := by positivity
    have hStep : t / (⌊t / goodSiteOscillationTime u j⌋₊ : ℝ) ≤ (Real.sqrt (2 * goodSiteOscillationTime u j)) ^ 2 := by
      rw [Real.sq_sqrt hτ₂.le]
      exact (goodSiteMesh_pos_and_step hτ (hTime j)).2
    exact coordinateWiener_singletonMeshOscillation_le L hTail ht
      (div_nonneg (goodSiteOscillationCutoff_nonneg hu j) (by norm_num : 0 ≤ (2 : ℝ)))
      (Real.sqrt_pos.mpr hτ₂) ⌊t / goodSiteOscillationTime u j⌋₊
      (goodSiteMesh_pos_and_step hτ (hTime j)).1 hStep
  rw [hUnion]
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [E, goodSiteGaussianRatio_eq hu false, Bool.false_eq_true, ite_false] using hOne false
  · simpa only [E, goodSiteGaussianRatio_eq hu true, ite_true] using hOne true

end
end BoseEinstein
