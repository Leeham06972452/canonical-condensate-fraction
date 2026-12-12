import BoseEinstein.SparseProbeSameArmBinMoment
import BoseEinstein.LocalTorusPositionChart

/-! Winding effects in direct bridge contact vanish in the volume limit
at fixed arm and bin scales. -/

namespace BoseEinstein

open MeasureTheory Filter Set OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal Topology

noncomputable section

/-- With no coordinate crossing the half-side boundary, torus distance
controls the supremum norm of the very same Euclidean displacement. -/
theorem sparseProbe_liftedNorm_le_torusDistance (L : SideLength) (x y : Point)
    (h : ‖x - y‖ ≤ L.val / 2) :
    ‖x - y‖ ≤ torusDistance L (localTorusPositionProject L x) (localTorusPositionProject L y) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro j
  have hj : |x j - y j| ≤ L.val / 2 := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (x - y) j).trans h
  have hDist :
      dist (localTorusPositionProject L x j) (localTorusPositionProject L y j) =
        |x j - y j| := by
    have hSub := congrFun (localTorusPositionProject_sub L x y) j
    rw [dist_eq_norm, ← Pi.sub_apply, ← hSub]
    apply (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
    simpa only [Pi.sub_apply, abs_of_pos L.property] using hj
  rw [Pi.sub_apply, Real.norm_eq_abs, ← hDist, ← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun i : Fin 3 ↦ dist (localTorusPositionProject L x i) (localTorusPositionProject L y i) ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))

/-- For a measurable finite path-size envelope, the exceptional event
above a growing side-length threshold has vanishing measure. -/
theorem sparseProbe_tendsto_oversize {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {M : Ω → ℝ} (hM : Measurable M) :
    Tendsto (fun a : ℝ ↦ μ {ω | a < M ω}) atTop (𝓝 0) := by
  let A (a : ℝ) := {ω | a < M ω}
  have hA (a : ℝ) : MeasurableSet (A a) := measurableSet_lt measurable_const hM
  have hMono : Antitone A := fun _ _ hab _ h ↦ hab.trans_lt h
  have hEmpty : ⋂ a, A a = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro h
    exact (lt_irrefl (M ω)) (h (M ω))
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun a ↦ (hA a).nullMeasurableSet) hMono
    ⟨0, measure_ne_top _ _⟩
  rwa [hEmpty, measure_empty] at h

/-- Direct same-bridge contact on the torus can be bounded by its
Euclidean counterpart and one bridge-size tail, uniformly over bounded
deterministic chord shifts. -/
theorem sparseProbe_sameArmBinTorusHit_le (L : SideLength) (s₀ s₁ t₀ t₁ : Time)
    (hs : s₀ ≤ s₁) (ht : t₀ ≤ t₁) (shift : Point) {H a r : ℝ}
    (hShift : ‖shift‖ ≤ H) (ha : 0 < a) :
    let μ := Measure.pi (fun _ : Fin 3 ↦ law)
    let Z (ω : Fin 3 → Noise) (q : Time) :=
      shift + (fun j ↦ bridge (ω j) (sparseProbeBridgeBinTime t₀ t₁ ht q) -
        bridge (ω j) (sparseProbeBridgeBinTime s₀ s₁ hs q))
    μ {ω | ∃ q : Time, torusDistance L (localTorusPositionProject L (a • Z ω q)) 0 ≤ a * r} ≤
      μ (sparseProbeSameArmBinHit s₀ s₁ t₀ t₁ hs ht shift r) +
        μ {ω | L.val / 2 < a * (H + 2 * ∑ j : Fin 3, ‖bridge (ω j)‖)} := by
  intro μ Z
  let B := {ω : Fin 3 → Noise | L.val / 2 < a * (H + 2 * ∑ j : Fin 3, ‖bridge (ω j)‖)}
  refine (measure_mono (t := sparseProbeSameArmBinHit s₀ s₁ t₀ t₁ hs ht shift r ∪ B) ?_).trans
    (measure_union_le _ _)
  rintro ω ⟨q, hq⟩
  by_cases hB : ω ∈ B
  · exact Or.inr hB
  · left
    refine ⟨q, ?_⟩
    have hCoord (j : Fin 3) :
        ‖bridge (ω j) (sparseProbeBridgeBinTime t₀ t₁ ht q) -
          bridge (ω j) (sparseProbeBridgeBinTime s₀ s₁ hs q)‖ ≤
          2 * ∑ j : Fin 3, ‖bridge (ω j)‖ := by
      have hSum : ‖bridge (ω j)‖ ≤ ∑ j : Fin 3, ‖bridge (ω j)‖ :=
        Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖bridge (ω i)‖)
          (fun i _ ↦ norm_nonneg _) (Finset.mem_univ j)
      calc
        _ ≤ ‖bridge (ω j)‖ + ‖bridge (ω j)‖ := (norm_sub_le _ _).trans
          (add_le_add ((bridge (ω j)).norm_coe_le_norm _) ((bridge (ω j)).norm_coe_le_norm _))
        _ ≤ _ := by linarith only [hSum]
    have hNorm : ‖Z ω q‖ ≤ H + 2 * ∑ j : Fin 3, ‖bridge (ω j)‖ :=
      (norm_add_le _ _).trans <| add_le_add hShift <|
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr hCoord
    have hScaled : ‖a • Z ω q‖ ≤ L.val / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left hNorm ha.le).trans (le_of_not_gt hB)
    have hLift := sparseProbe_liftedNorm_le_torusDistance L (a • Z ω q) 0
      (by simpa only [sub_zero] using hScaled)
    have hZero : localTorusPositionProject L 0 = 0 := by
      ext j
      exact AddCircle.coe_zero L.val
    rw [sub_zero, hZero, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hLift
    exact le_of_mul_le_mul_left (hLift.trans hq) ha

/-- The loss in the torus-to-lifted comparison is uniform on bounded
chord displacements and vanishes with the side length. -/
theorem sparseProbe_tendsto_sameArmBinTorusTail (H a : ℝ) :
    Tendsto (fun L : ℝ ↦ (Measure.pi fun _ : Fin 3 ↦ law)
      {ω | L / 2 < a * (H + 2 * ∑ j : Fin 3, ‖bridge (ω j)‖)}) atTop (𝓝 0) := by
  have hM : Measurable (fun ω : Fin 3 → Noise ↦ a * (H + 2 * ∑ j : Fin 3, ‖bridge (ω j)‖)) :=
    (Measurable.const_add ((Finset.measurable_sum _ fun j _ ↦
      (measurable_bridge.comp (measurable_pi_apply j)).norm).const_mul 2) H).const_mul a
  exact (sparseProbe_tendsto_oversize _ hM).comp (tendsto_atTop_atTop.mpr fun b ↦
    ⟨2 * b, fun x hx ↦ (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr (by linarith only [hx])⟩)

end
end BoseEinstein
