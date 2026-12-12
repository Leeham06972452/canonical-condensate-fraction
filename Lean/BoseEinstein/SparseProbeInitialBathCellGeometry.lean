import BoseEinstein.SparseProbeInitialBathBudget

/-! Sum the old paths passing the clearance test by integrating only
their free starting points near the anchor cells. -/

namespace BoseEinstein

open Set MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private abbrev BathPath (L : SideLength) := ConfigurationPath 1 L

open private orientedFreeBathPath torusDistance_sparseProbeFreeBathPath from BoseEinstein.SparseProbeBathContact

private def sparseProbeBathVisits (L : SideLength) (x : Torus L) (r : ℝ) : Set (BathPath L) :=
  {γ | ∃ q : Time, torusDistance L x (γ q 0) ≤ r}

private theorem measurableSet_sparseProbeBathVisits (L : SideLength) (x : Torus L) (r : ℝ) :
    MeasurableSet (sparseProbeBathVisits L x r) := by
  let c := ContinuousMap.const Time (oneConfiguration x)
  let F (γ : BathPath L) := (c, γ)
  have hF : Measurable F := measurable_prodMk_left
  have h : sparseProbeBathVisits L x r = F ⁻¹' sparseProbeBinContact L r := by
    ext γ
    rfl
  rw [h]
  exact hF (measurableSet_sparseProbeBinContact L r)

private def sparseProbeBathMoves (L : SideLength) (r : ℝ) : Set (BathPath L) :=
  {γ | ∃ q : Time, r < torusDistance L (γ 0 0) (γ q 0)}

private theorem measurableSet_sparseProbeBathMoves (L : SideLength) (r : ℝ) :
    MeasurableSet (sparseProbeBathMoves L r) := by
  have hEq : sparseProbeBathMoves L r =
      ⋃ q : Time, {γ : BathPath L | r < torusDistance L (γ 0 0) (γ q 0)} := by
    ext γ
    simp only [sparseProbeBathMoves, mem_ofPred_eq, mem_iUnion]
  rw [hEq]
  apply IsOpen.measurableSet
  apply isOpen_iUnion
  intro q
  have h₀ : Continuous (fun γ : BathPath L ↦ γ 0 0) :=
    (continuous_apply 0).comp (continuous_eval_const 0)
  have hq : Continuous (fun γ : BathPath L ↦ γ q 0) :=
    (continuous_apply 0).comp (continuous_eval_const q)
  let Q (γ : BathPath L) : Torus L × Torus L := (γ 0 0, γ q 0)
  have hQ : Continuous Q := h₀.prodMk hq
  let d := (fun p : Torus L × Torus L ↦ torusDistance L p.1 p.2) ∘ Q
  have hd : Continuous d := (BoseEinstein.continuous_torusDistance L).comp hQ
  have hr : Continuous (fun _ : BathPath L ↦ r) := continuous_const
  exact isOpen_lt hr hd

/-- Count anchor cells visited by an old path that moved farther than
the clearance threshold. -/
def sparseProbeInitialBathCellCount {I : Type*} [Fintype I] (L : SideLength)
    (center : I → Torus L) (rClear rVisit : ℝ) (γ : BathPath L) : ℝ≥0∞ :=
  (sparseProbeBathMoves L rClear).indicator
    (fun γ ↦ ∑ i, (sparseProbeBathVisits L (center i) rVisit).indicator (fun _ ↦ 1) γ) γ

theorem measurable_sparseProbeInitialBathCellCount {I : Type*} [Fintype I] (L : SideLength)
    (center : I → Torus L) (rClear rVisit : ℝ) :
    Measurable (sparseProbeInitialBathCellCount L center rClear rVisit) := by
  let F (i : I) := (sparseProbeBathVisits L (center i) rVisit).indicator
    (fun _ : BathPath L ↦ (1 : ℝ≥0∞))
  have hF (i : I) : Measurable (F i) :=
    measurable_const.indicator (measurableSet_sparseProbeBathVisits L (center i) rVisit)
  have hSum : Measurable (fun γ : BathPath L ↦ ∑ i, F i γ) :=
    Finset.measurable_sum _ (fun i _ ↦ hF i)
  exact hSum.indicator (measurableSet_sparseProbeBathMoves L rClear)

private theorem sparseProbe_orientedFreeBath_near_base (L : SideLength)
    (rev : Bool) (x : Torus L) (f : HalfIncrementPath) (q : Time) :
    torusDistance L x (orientedFreeBathPath L rev (x, f) q 0) ≤ 3 * ‖f‖ := by
  cases rev
  · change torusDistance L x (sparseProbeFreeBathPath L x f q 0) ≤ _
    rw [torusDistance_sparseProbeFreeBathPath]
    exact sparseProbe_freeBathRadius_le L f q
  · change torusDistance L x (sparseProbeFreeBathPath L x f (reverseTime q) 0) ≤ _
    rw [torusDistance_sparseProbeFreeBathPath]
    exact sparseProbe_freeBathRadius_le L f _

set_option maxHeartbeats 1200000 in
/-- A visit to a fixed anchor cell confines the free starting point to
a ball enlarged by the path radius. Summing over cells before integrating
gives the common-translate bound directly. -/
theorem sparseProbeInitialBathCellCount_free_geometry {I : Type*} [Fintype I]
    (L : SideLength) (center : I → Torus L) {rClear rVisit : ℝ} (hVisit : 0 ≤ rVisit)
    {D : Torus L → ℝ≥0∞} (hD : Measurable D) (A : ℝ≥0∞)
    (hCap : ∀ z : Torus L, ∑ i, D (z + center i) ≤ A)
    (rev : Bool) (f : HalfIncrementPath) :
    (∫⁻ x : Torus L, D x * sparseProbeInitialBathCellCount L center rClear rVisit
      (orientedFreeBathPath L rev (x, f))) ≤
      (A * ENNReal.ofReal (4 * Real.pi * (1 + rVisit) ^ 3)) *
        {f : HalfIncrementPath | rClear / 2 < 3 * ‖f‖}.indicator
          (fun f ↦ ENNReal.ofReal ((1 + 3 * ‖f‖) ^ 6)) f := by
  let U := 3 * ‖f‖
  let Γ (x : Torus L) := orientedFreeBathPath L rev (x, f)
  let B (i : I) := deletionTorusExclusionBall L (center i) (rVisit + U)
  have hU : 0 ≤ U := by unfold U; positivity
  have hB (i : I) : MeasurableSet (B i) := measurableSet_deletionTorusExclusionBall _ _ _
  have hMove (x : Torus L) (h : Γ x ∈ sparseProbeBathMoves L rClear) :
      rClear / 2 < U := by
    obtain ⟨q, hq⟩ := h
    have h₁ := sparseProbe_orientedFreeBath_near_base L rev x f 0
    have h₂ := sparseProbe_orientedFreeBath_near_base L rev x f q
    have h₃ := torusDistance_triangle L (Γ x 0 0) x (Γ x q 0)
    rw [torusDistance_comm L (Γ x 0 0) x] at h₃
    change rClear < torusDistance L (Γ x 0 0) (Γ x q 0) at hq
    linarith only [h₁, h₂, h₃, hq]
  have hBall (i : I) (x : Torus L) (h : Γ x ∈ sparseProbeBathVisits L (center i) rVisit) :
      x ∈ B i := by
    obtain ⟨q, hq⟩ := h
    have h₁ := torusDistance_triangle L (center i) (Γ x q 0) x
    have h₂ := sparseProbe_orientedFreeBath_near_base L rev x f q
    rw [torusDistance_comm L (Γ x q 0) x] at h₁
    exact h₁.trans (add_le_add hq h₂)
  by_cases hm : rClear / 2 < U
  · rw [indicator_of_mem (show f ∈ {f : HalfIncrementPath | rClear / 2 < 3 * ‖f‖} from hm)]
    calc
      _ ≤ ∫⁻ x, ∑ i, (B i).indicator D x := by
        apply lintegral_mono
        intro x
        change D x * (sparseProbeBathMoves L rClear).indicator
          (fun γ ↦ ∑ i, (sparseProbeBathVisits L (center i) rVisit).indicator (fun _ ↦ 1) γ) (Γ x) ≤ _
        by_cases hM : Γ x ∈ sparseProbeBathMoves L rClear
        · rw [indicator_of_mem hM _, Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          by_cases hV : Γ x ∈ sparseProbeBathVisits L (center i) rVisit
          · rw [indicator_of_mem hV _, indicator_of_mem (hBall i x hV) _, mul_one]
          · rw [indicator_of_notMem hV _, mul_zero]
            exact bot_le
        · rw [indicator_of_notMem hM _, mul_zero]
          exact bot_le
      _ = ∑ i, ∫⁻ x in B i, D x := by
        rw [lintegral_finsetSum _ (fun i _ ↦ hD.indicator (hB i))]
        exact Finset.sum_congr rfl fun i _ ↦ lintegral_indicator (hB i) D
      _ ≤ A * ENNReal.ofReal (4 * Real.pi * (rVisit + U) ^ 3) :=
        sparseProbe_sum_lintegral_ball_le L center hD (add_nonneg hVisit hU) A hCap
      _ ≤ A * ENNReal.ofReal ((4 * Real.pi * (1 + rVisit) ^ 3) * (1 + U) ^ 6) := by
        apply mul_le_mul' le_rfl
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc (4 * Real.pi)]
        apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4 * Real.pi)
        have h₁ : rVisit + U ≤ (1 + rVisit) * (1 + U) := by nlinarith only [mul_nonneg hVisit hU]
        have h₂ : (1 + U) ^ 3 ≤ (1 + U) ^ 6 := by
          have hOne : 1 ≤ (1 + U) ^ 3 := one_le_pow₀ (by linarith only [hU])
          rw [show (6 : ℕ) = 3 + 3 by decide, pow_add]
          exact le_mul_of_one_le_left (by positivity) hOne
        exact (pow_le_pow_left₀ (add_nonneg hVisit hU) h₁ 3).trans
          (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h₂ (by positivity))
      _ = _ := by
        change _ = (A * ENNReal.ofReal (4 * Real.pi * (1 + rVisit) ^ 3)) * ENNReal.ofReal ((1 + U) ^ 6)
        rw [ENNReal.ofReal_mul (by positivity)]
        ac_rfl
  · have hZero (x : Torus L) : sparseProbeInitialBathCellCount L center rClear rVisit (Γ x) = 0 :=
      indicator_of_notMem (fun hv ↦ hm (hMove x hv)) _
    change (∫⁻ x, D x * sparseProbeInitialBathCellCount L center rClear rVisit (Γ x)) ≤ _
    simp_rw [hZero, mul_zero, lintegral_zero]
    exact bot_le

/-- The initial old-bath visit contribution for one relative cell index
is bounded by the true one-path comparison times a vanishing buffer
factor. Both the localization and the movement cutoff are included. -/
theorem exists_sparseProbeInitialBathCellCount_tilted_le :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {I : Type*} [Fintype I] (b : Box) (v : Interaction) (T : Temperature)
      (w : Torus b.side → ℝ) (q : ℝ≥0∞) (branch : Bool) (a d : Time)
      {rClear rVisit : ℝ}, 0 < rClear → 0 ≤ rVisit → 0 ≤ sparseProbeBathBinDuration T a d →
      sparseProbeBathBinDuration T a d ≤ 1 →
      ∀ (center : I → Torus b.side) {D : Torus b.side → ℝ≥0∞}, Measurable D →
        ∀ [SFinite ((volume : Measure (Torus b.side)).withDensity D)] (A C : ℝ≥0∞),
      (∀ z : Torus b.side, ∑ i, D (z + center i) ≤ A) →
      sparseProbeBathIntensity b v T w q branch a d ≤ C •
        (sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) D false +
          sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) D true) →
      (∫⁻ γ, sparseProbeInitialBathCellCount b.side center rClear rVisit γ
        ∂sparseProbeBathIntensity b v T w q branch a d) ≤
        C * ((A * ENNReal.ofReal (4 * Real.pi * (1 + rVisit) ^ 3)) *
          (ENNReal.ofReal (Real.sqrt (sparseProbeBathBinDuration T a d) / (rClear / 2)) * K)) := by
  obtain ⟨K, hK, hLocal⟩ := exists_sparseProbe_initialBathLocalBudget_le
  refine ⟨K, hK, ?_⟩
  intro I _ b v T w q branch a d rClear rVisit hrClear hrVisit hs₀ hs₁ center D hD _ A C hCap hDom
  exact hLocal b v T w q branch a d (div_pos hrClear (by norm_num)) hs₀ hs₁ hD
    (A * ENNReal.ofReal (4 * Real.pi * (1 + rVisit) ^ 3)) C hDom
    (measurable_sparseProbeInitialBathCellCount b.side center rClear rVisit)
    (sparseProbeInitialBathCellCount_free_geometry b.side center hrVisit hD A hCap)

end
end BoseEinstein
