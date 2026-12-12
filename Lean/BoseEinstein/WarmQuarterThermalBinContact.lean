import BoseEinstein.WarmQuarterThermalSelfContact
import BoseEinstein.SparseProbeWarmBathEvenMesh
import BoseEinstein.SparseProbeSameArmBinMoment

/-! A thermal insertion bin uses a common translated bridge realization
across the probes. Its microscopic oscillation has a cubic moment. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseProbe_sum_three_cubes_le from BoseEinstein.SparseProbeSameArmBinMoment

noncomputable section

/-- The inserted cycle, restricted to a bridge bin and read in bath time. -/
def warmQuarterThermalBinPath (b : Box) (t : ℝ) (k : ℕ) (x : Torus b.side)
    (s₀ s₁ : Time) (h : s₀ ≤ s₁) (reverse : Bool) (β : Bridge.Noise) :
    ConfigurationPath 1 b.side :=
  ⟨fun q _ ↦ zeroWindingCyclePos b t k x β
      (sparseProbeBridgeBinTime s₀ s₁ h (if reverse then reverseTime q else q)), by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro a
    exact continuous_const.add
      ((AddCircle.continuous_mk' _).comp (continuous_const.mul
        ((β a).continuous.comp ((sparseProbeBridgeBinTime s₀ s₁ h).continuous.comp
          (by
            cases reverse
            · exact continuous_id
            · exact reverseTime.continuous)))))⟩

theorem measurable_warmQuarterThermalBinPath (b : Box) (t : ℝ) (k : ℕ)
    (s₀ s₁ : Time) (h : s₀ ≤ s₁) (reverse : Bool) :
    Measurable (fun p : Torus b.side × Bridge.Noise ↦ warmQuarterThermalBinPath b t k p.1 s₀ s₁ h reverse p.2) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  apply continuous_pi
  intro a
  have hClock : Continuous (fun q : Time ↦ if reverse then reverseTime q else q) := by
    cases reverse
    · exact continuous_id
    · exact reverseTime.continuous
  change Continuous (fun p : (Torus b.side × Bridge.Noise) × Time ↦
    zeroWindingCyclePos b t k p.1.1 p.1.2 (sparseProbeBridgeBinTime s₀ s₁ h
      (if reverse then reverseTime p.2 else p.2)) a)
  unfold zeroWindingCyclePos
  exact ((continuous_apply a).comp continuous_fst.fst).add
    ((AddCircle.continuous_mk' _).comp (continuous_const.mul (continuous_eval.comp
      (((continuous_apply a).comp continuous_fst.snd).prodMk
        (((sparseProbeBridgeBinTime s₀ s₁ h).continuous.comp hClock).comp continuous_snd)))))
private def warmQuarterThermalBinRadius (σ : ℝ) (s₀ s₁ : Time) (h : s₀ ≤ s₁)
    (β : Bridge.Noise) : ℝ :=
  σ * ∑ a : Fin 3, ‖(β a).comp (sparseProbeBridgeBinTime s₀ s₁ h) - ContinuousMap.const _ (β a s₀)‖

private theorem warmQuarterThermalBinRadius_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (s₀ s₁ : Time)
    (h : s₀ ≤ s₁) (β : Bridge.Noise) : 0 ≤ warmQuarterThermalBinRadius σ s₀ s₁ h β :=
  mul_nonneg hσ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

private theorem measurable_warmQuarterThermalBinRadius (σ : ℝ) (s₀ s₁ : Time) (h : s₀ ≤ s₁) :
    Measurable (warmQuarterThermalBinRadius σ s₀ s₁ h) := by
  unfold warmQuarterThermalBinRadius
  refine (Finset.measurable_sum _ fun a _ ↦ ?_).const_mul _
  have hComp := (ContinuousMap.compCLM ℝ ℝ (sparseProbeBridgeBinTime s₀ s₁ h)).continuous.measurable
  have hConst : Continuous (fun x : ℝ ↦ ContinuousMap.const Time x) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  exact (hComp.comp (measurable_pi_apply a) |>.sub
      (hConst.measurable.comp ((continuous_eval_const s₀).measurable.comp (measurable_pi_apply a)))).norm

private theorem warmQuarterThermalBinPath_near (b : Box) (t : ℝ) (k : ℕ) (x : Torus b.side)
    (s₀ s₁ : Time) (h : s₀ ≤ s₁) (reverse : Bool) (β : Bridge.Noise) (q : Time) :
    torusDistance b.side (zeroWindingCyclePos b t k x β s₀)
      (warmQuarterThermalBinPath b t k x s₀ s₁ h reverse β q 0) ≤
      warmQuarterThermalBinRadius (Real.sqrt (2 * ((2 * k : ℕ) * t))) s₀ s₁ h β := by
  let σ := Real.sqrt (2 * ((2 * k : ℕ) * t))
  let p := sparseProbeBridgeBinTime s₀ s₁ h (if reverse then reverseTime q else q)
  have hCoord (a : Fin 3) : dist ((zeroWindingCyclePos b t k x β s₀) a)
      ((warmQuarterThermalBinPath b t k x s₀ s₁ h reverse β q 0) a) ≤
      σ * ‖(β a).comp (sparseProbeBridgeBinTime s₀ s₁ h) - ContinuousMap.const _ (β a s₀)‖ := by
    change dist (x a + ((σ * β a s₀ : ℝ) : AddCircle b.side.val))
      (x a + ((σ * β a p : ℝ) : AddCircle b.side.val)) ≤ _
    rw [dist_add_left]
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    refine QuotientAddGroup.norm_mk_le_norm.trans ?_
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [abs_sub_comm]
    exact ContinuousMap.norm_coe_le_norm ((β a).comp (sparseProbeBridgeBinTime s₀ s₁ h) -
      ContinuousMap.const _ (β a s₀)) (if reverse then reverseTime q else q)
  let d (a : Fin 3) := dist ((zeroWindingCyclePos b t k x β s₀) a)
    ((warmQuarterThermalBinPath b t k x s₀ s₁ h reverse β q 0) a)
  have hSum : 0 ≤ ∑ a, d a := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hD : Real.sqrt (∑ a, d a ^ 2) ≤ ∑ a, d a := by
    rw [Real.sqrt_le_left hSum, Fin.sum_univ_three, Fin.sum_univ_three]
    have hd (a : Fin 3) : 0 ≤ d a := dist_nonneg
    nlinarith only [mul_nonneg (hd 0) (hd 1), mul_nonneg (hd 0) (hd 2), mul_nonneg (hd 1) (hd 2)]
  change Real.sqrt (∑ a, d a ^ 2) ≤ _
  refine hD.trans ?_
  rw [warmQuarterThermalBinRadius, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ ↦ hCoord a
private theorem lintegral_warmQuarterThermalBinRadius_cube_le (σ u : ℝ) (hσ : 0 ≤ σ) (hu : 0 < u)
    (s₀ s₁ : Time) (h : s₀ ≤ s₁) (h₀ : (s₀ : ℝ) < 1)
    (hScale : σ * Real.sqrt ((s₁ : ℝ) - (s₀ : ℝ)) ≤ 2 * u) :
    (∫⁻ β, ENNReal.ofReal ((warmQuarterThermalBinRadius σ s₀ s₁ h β / u) ^ 3) ∂Bridge.law) ≤
      ENNReal.ofReal (12288 * OAI.HardSphere.Wiener.normCubeMean) := by
  let X (a : Fin 3) (β : Bridge.Noise) :=
    ‖(β a).comp (sparseProbeBridgeBinTime s₀ s₁ h) - ContinuousMap.const _ (β a s₀)‖
  let c := 64 * (σ / u) ^ 3
  have hc : 0 ≤ c := by unfold c; positivity
  have hX (a : Fin 3) : Measurable (fun β ↦ ENNReal.ofReal (X a β ^ 3)) := by
    have hComp := (ContinuousMap.compCLM ℝ ℝ (sparseProbeBridgeBinTime s₀ s₁ h)).continuous.measurable
    have hConst : Continuous (fun x : ℝ ↦ ContinuousMap.const Time x) :=
      ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
    exact ((hComp.comp (measurable_pi_apply a) |>.sub
      (hConst.measurable.comp ((continuous_eval_const s₀).measurable.comp (measurable_pi_apply a)))).norm.pow_const 3).ennreal_ofReal
  let d := Real.sqrt ((s₁ : ℝ) - (s₀ : ℝ))
  let A := 8 * d ^ 3 * normCubeMean
  have hMean : 0 ≤ normCubeMean := by unfold normCubeMean; positivity
  have hA : 0 ≤ A := by unfold A d; positivity
  have hMoment (a : Fin 3) : (∫⁻ β, ENNReal.ofReal (X a β ^ 3) ∂Bridge.law) ≤ ENNReal.ofReal A := by
    let F (f : C(Time, ℝ)) :=
      ENNReal.ofReal (‖f.comp (sparseProbeBridgeBinTime s₀ s₁ h) - ContinuousMap.const _ (f s₀)‖ ^ 3)
    have hComp := (ContinuousMap.compCLM ℝ ℝ (sparseProbeBridgeBinTime s₀ s₁ h)).continuous.measurable
    have hConst : Continuous (fun x : ℝ ↦ ContinuousMap.const Time x) :=
      ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
    have hF : Measurable F :=
      ((hComp.sub (hConst.measurable.comp (continuous_eval_const s₀).measurable)).norm.pow_const 3).ennreal_ofReal
    calc
      _ = ∫⁻ f, F f ∂bridgeLaw :=
        (measurePreserving_eval (fun _ : Fin 3 ↦ bridgeLaw) a).lintegral_comp hF
      _ = ∫⁻ ω, F (bridge ω) ∂OAI.HardSphere.Wiener.law := by
        rw [OAI.HardSphere.Wiener.bridgeLaw, lintegral_map hF measurable_bridge]
      _ ≤ _ := lintegral_sparseProbeBridgeBinPath_cube_le s₀ s₁ h h₀
  calc
    _ ≤ ∫⁻ β, ENNReal.ofReal c * ∑ a, ENNReal.ofReal (X a β ^ 3) ∂Bridge.law := by
      apply lintegral_mono
      intro β
      change ENNReal.ofReal _ ≤ ENNReal.ofReal c * ∑ a, ENNReal.ofReal (X a β ^ 3)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ pow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_mul hc]
      apply ENNReal.ofReal_le_ofReal
      have hCub := sparseProbe_sum_three_cubes_le (fun a ↦ X a β) (fun _ ↦ norm_nonneg _)
      unfold warmQuarterThermalBinRadius c
      rw [mul_div_right_comm, mul_pow]
      exact (mul_le_mul_of_nonneg_left hCub (by positivity : 0 ≤ (σ / u) ^ 3)).trans_eq (by ring)
    _ ≤ ENNReal.ofReal c * ∑ _a : Fin 3, ENNReal.ofReal A := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun a _ ↦ hX a)]
      exact mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ hMoment a)
    _ ≤ ENNReal.ofReal (12288 * normCubeMean) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hA), ← ENNReal.ofReal_mul hc]
      apply ENNReal.ofReal_le_ofReal
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      have hD : σ / u * d ≤ 2 := by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hu).mpr (by simpa only [d] using hScale)
      have hP := pow_le_pow_left₀ (by positivity : 0 ≤ σ / u * d) hD 3
      have hE : c * (3 * A) = 1536 * normCubeMean * (σ / u * d) ^ 3 := by unfold c A; ring
      rw [hE]
      exact (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 1536 * normCubeMean)).trans_eq (by ring)

set_option maxHeartbeats 1100000 in
/-- A bin of an inserted zero-winding cycle of physical length at most
`u²` has a cubic bath-contact bound. The bridge start may move by a
common random translation, since the density cap holds for every translation. -/
theorem exists_warmQuarterThermalBinContact_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {I : Type*} [Fintype I] (b : Box) (t : ℝ) (k : ℕ)
      {s u R : ℝ}, 0 < u → 0 ≤ R → R ≤ u * R₀ → s ≤ u ^ 2 →
      ∀ (s₀ s₁ : Time) (h : s₀ ≤ s₁), (s₀ : ℝ) < 1 →
      Real.sqrt (2 * ((2 * k : ℕ) * t)) * Real.sqrt ((s₁ : ℝ) - (s₀ : ℝ)) ≤ 2 * u →
      ∀ (reverse : Bool) (center : I → Torus b.side)
        (bath : Measure (ConfigurationPath 1 b.side))
        {density : Torus b.side → ℝ≥0∞} (_hDensity : Measurable density)
        [SFinite ((volume : Measure (Torus b.side)).withDensity density)] (A C : ℝ≥0∞),
      (∀ z, ∑ i, density (z + center i) ≤ A) →
      bath ≤ C • (sparseProbeFreeBathLaw b.side s density false + sparseProbeFreeBathLaw b.side s density true) →
      (∑ i, sparseProbeBinContactExpectation b.side R
        (Bridge.law.map (warmQuarterThermalBinPath b t k (center i) s₀ s₁ h reverse)) bath) ≤
          ENNReal.ofReal (u ^ 3) * (C * (A * K)) := by
  obtain ⟨M, hM, hMoment⟩ := exists_sparseProbe_contactMoment_le_of_proposalMoment
  let J := ENNReal.ofReal (8 * ((1 + R₀) ^ 3 + 12288 * normCubeMean))
  refine ⟨2 * M * J, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hM) ENNReal.ofReal_ne_top, ?_⟩
  intro I _ b t k s u R hu hR hRange hs s₀ s₁ h h₀ hScale reverse center bath density hDensity _ A C hCap hDom
  let σ := Real.sqrt (2 * ((2 * k : ℕ) * t))
  let proposal (i : I) := warmQuarterThermalBinPath b t k (center i) s₀ s₁ h reverse
  let start (i : I) (β : Bridge.Noise) := zeroWindingCyclePos b t k (center i) β s₀
  let radius := warmQuarterThermalBinRadius σ s₀ s₁ h
  let scale (β : Bridge.Noise) := radius β / u
  let oldRadius (f : HalfIncrementPath) := 3 * ‖f‖
  let oldScale (f : HalfIncrementPath) := oldRadius f / u
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hRadius (β : Bridge.Noise) : 0 ≤ radius β := warmQuarterThermalBinRadius_nonneg hσ s₀ s₁ h β
  have hScale₀ (β : Bridge.Noise) : 0 ≤ scale β := div_nonneg (hRadius β) hu.le
  have hNear (i : I) (β : Bridge.Noise) (q : Time) :
      torusDistance b.side (start i β) (proposal i β q 0) ≤ radius β :=
    warmQuarterThermalBinPath_near b t k (center i) s₀ s₁ h reverse β q
  have hProposal (i : I) : Measurable (proposal i) :=
    (measurable_warmQuarterThermalBinPath b t k s₀ s₁ h reverse).comp measurable_prodMk_left
  have hStart (β : Bridge.Noise) (z : Torus b.side) :
      ∑ i, density (z + start i β) ≤ A := by
    let shift : Torus b.side := fun a ↦ ((σ * β a s₀ : ℝ) : AddCircle b.side.val)
    have hEq (i : I) : z + start i β = (z + shift) + center i := by
      change z + (center i + shift) = _
      abel
    simp_rw [hEq]
    exact hCap (z + shift)
  have hNew (β : Bridge.Noise) : radius β ≤ u * scale β := by
    unfold scale
    rw [mul_div_cancel₀ _ hu.ne']
  have hOld (f : HalfIncrementPath) : oldRadius f ≤ u * oldScale f := by
    unfold oldScale
    rw [mul_div_cancel₀ _ hu.ne']
  have hScaleM := (measurable_warmQuarterThermalBinRadius σ s₀ s₁ h).div_const u
  have hMom : (∫⁻ β, ENNReal.ofReal ((1 + R₀ + scale β) ^ 3) ∂Bridge.law) ≤ J := by
    have hA : 0 ≤ (1 + R₀) ^ 3 := by positivity
    have hMean : 0 ≤ normCubeMean := by unfold normCubeMean; positivity
    calc
      _ ≤ ∫⁻ β, 8 * (ENNReal.ofReal ((1 + R₀) ^ 3) + ENNReal.ofReal (scale β ^ 3)) ∂Bridge.law := by
        apply lintegral_mono
        intro β
        change ENNReal.ofReal _ ≤ 8 * (ENNReal.ofReal _ + ENNReal.ofReal _)
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal (8 : ℝ) from by norm_num,
          ← ENNReal.ofReal_add hA (pow_nonneg (hScale₀ β) _), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
        apply ENNReal.ofReal_le_ofReal
        simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
          loose_add_pow (show 0 ≤ 1 + R₀ by positivity) (hScale₀ β) 3
      _ ≤ 8 * (ENNReal.ofReal ((1 + R₀) ^ 3) + ENNReal.ofReal (12288 * normCubeMean)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const, lintegral_const,
          measure_univ, mul_one]
        exact mul_le_mul' le_rfl (add_le_add le_rfl
          (lintegral_warmQuarterThermalBinRadius_cube_le σ u hσ hu s₀ s₁ h h₀ hScale))
      _ = J := by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal (8 : ℝ) from by norm_num,
          ← ENNReal.ofReal_add hA (by positivity : 0 ≤ 12288 * normCubeMean),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
  have hMoment' :
      (∫⁻ β, ∫⁻ f, A * ENNReal.ofReal (4 * Real.pi * (R₀ + scale β + oldScale f) ^ 3)
        ∂freeHalfIncrementLaw s ∂Bridge.law) ≤ M * (A * J) := by
    have hB := hMoment Bridge.law hu hs hR₀ scale hScale₀
      (fun _ ↦ A) (fun _ _ ↦ A) (fun _ f ↦ by
        apply le_mul_of_one_le_right'
        have hY : 0 ≤ (3 * ‖f‖) / u := by positivity
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith only [hY])))
    have hMeas : Measurable (fun β ↦ ENNReal.ofReal ((1 + R₀ + scale β) ^ 3)) :=
      ((hScaleM.const_add _).pow_const 3).ennreal_ofReal
    rw [lintegral_const_mul A hMeas] at hB
    exact hB.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hMom))
  let free := sparseProbeFreeBathLaw b.side s density
  let cost (rev : Bool) (i : I) := sparseProbeBinContactExpectation b.side R
    (Bridge.law.map (proposal i)) (free rev)
  have hCost (rev : Bool) : (∑ i, cost rev i) ≤ ENNReal.ofReal (u ^ 3) * (M * (A * J)) :=
    (sparseProbe_sum_contactExpectation_free_le b.side hR s rev Bridge.law hDensity proposal hProposal
      start radius oldRadius hRadius (fun _ ↦ by unfold oldRadius; positivity)
      hNear (sparseProbe_freeBathRadius_le b.side) (fun _ _ ↦ A) (fun β _ z ↦ hStart β z)).trans
      (sparseProbe_cubicMoment_le Bridge.law s hu radius scale oldRadius oldScale hR hRange hRadius
        (fun _ ↦ by unfold oldRadius; positivity) hNew hOld (fun _ _ ↦ A) (M * (A * J)) hMoment')
  have hFree (rev : Bool) : SFinite (free rev) := by unfold free sparseProbeFreeBathLaw; infer_instance
  have : SFinite (free false) := hFree false
  have : SFinite (free true) := hFree true
  calc
    _ ≤ ∑ i, C * (cost false i + cost true i) := Finset.sum_le_sum fun i _ ↦
      sparseProbeBinContactExpectation_le_dominated b.side R _ bath (free false) (free true) C hDom
    _ = C * ((∑ i, cost false i) + ∑ i, cost true i) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ C * (ENNReal.ofReal (u ^ 3) * (M * (A * J)) + ENNReal.ofReal (u ^ 3) * (M * (A * J))) :=
      mul_le_mul' le_rfl (add_le_add (hCost false) (hCost true))
    _ = _ := by rw [← two_mul]; ac_rfl

end
end BoseEinstein
