import BoseEinstein.CanonicalMarkedCoverMoments
import BoseEinstein.CanonicalMarkedIrregularMesh

/-! # Localizing the weighted visitor count to exceptional Wiener paths -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private torusDistance_freeTrajectory_le_three from BoseEinstein.CanonicalMarkedVisitorCover
open private setLIntegral_le_L2_mul_measure_rpow from BoseEinstein.SingletonPathLocalization

noncomputable section

/-- Weight the number of visited mesh sites, vanishing off a specified
exceptional set of projected paths. -/
def testedMeshVisitorWeight {L : SideLength} {m : ℕ} (S : Finset (GoodSiteRouting.Child m))
    (center : GoodSiteRouting.Child m → Torus L) (R : ℝ) (q : ℕ) (η : ℝ)
    (E : Set (ConfigurationPath 1 L)) (ω : ConfigurationPath 1 L) : ℝ :=
  E.indicator (fun ζ ↦ η * ((canonicalPathVisitedSites S center R ζ).card : ℝ) /
    (↑((2 * q + 1) ^ 3 : ℕ) : ℝ)) ω

theorem measurable_testedMeshVisitorWeight {L : SideLength} {m : ℕ} (S : Finset (GoodSiteRouting.Child m))
    (center : GoodSiteRouting.Child m → Torus L) (R : ℝ) (q : ℕ) (η : ℝ)
    {E : Set (ConfigurationPath 1 L)} (hE : MeasurableSet E) :
    Measurable (testedMeshVisitorWeight S center R q η E) := by
  exact ((measurable_of_countable (fun n : ℕ ↦ η * (n : ℝ) / (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))).comp
    (measurable_card_canonicalPathVisitedSites S center R)).indicator hE

theorem testedMeshVisitorWeight_nonneg {L : SideLength} {m : ℕ} (S : Finset (GoodSiteRouting.Child m))
    (center : GoodSiteRouting.Child m → Torus L) (R : ℝ) (q : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (E : Set (ConfigurationPath 1 L)) (ω : ConfigurationPath 1 L) :
    0 ≤ testedMeshVisitorWeight S center R q η E ω := by
  by_cases h : ω ∈ E
  · rw [testedMeshVisitorWeight, indicator_of_mem h]
    positivity
  · rw [testedMeshVisitorWeight, indicator_of_notMem h]

private theorem volume_freePathPosition_ball_le (L : SideLength) (t : ℝ) (w : CoordinatePaths 1)
    (s : Time) (z : Torus L) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (Configuration ⟨1, L⟩)) {X | torusDistance L z (freeTrajectory 1 L t w X s 0) ≤ R} ≤
      ENNReal.ofReal (4 * Real.pi * R ^ 3) := by
  let shift (j : Fin 3) : AddCircle L.val := ((Real.sqrt (2 * t) * w (0, j) s : ℝ) : AddCircle L.val)
  have hPres : MeasurePreserving (fun X : Configuration ⟨1, L⟩ ↦ freeTrajectory 1 L t w X s 0) volume volume :=
    (measurePreserving_torus_translate_singleton L shift).comp (measurePreserving_singletonConfiguration_apply ⟨1, L⟩)
  let B := deletionTorusExclusionBall L z R
  change volume ((fun X : Configuration ⟨1, L⟩ ↦ freeTrajectory 1 L t w X s 0) ⁻¹' B) ≤ _
  rw [hPres.measure_preimage (measurableSet_deletionTorusExclusionBall L z R).nullMeasurableSet]
  rw [← ENNReal.ofReal_toReal (measure_ne_top volume B)]
  exact ENNReal.ofReal_le_ofReal (volume_deletionTorusExclusionBall_le L z hR)

/-- Restricting the weighted incidence test to a Wiener exceptional set
contributes the square root of its Wiener probability. The constant for
each fixed exponential tilting parameter is independent of the torus. -/
theorem exists_uniform_freeTestedMeshVisitorWeight_le {t η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (L : SideLength) {m : ℕ}, 0 < m →
      ∀ (S : Finset (GoodSiteRouting.Child m)) (center : GoodSiteRouting.Child m → Torus L),
      (∀ i ∈ S, center i ∈ torusMeshCell L i) → ∀ (q : ℕ) {R : ℝ},
      0 ≤ R → 2 * (R + 3) < (q : ℝ) * torusMeshWidth L m →
      ∀ {E : Set (ConfigurationPath 1 L)}, MeasurableSet E → ∀ {A : Set (CoordinatePaths 1)},
      MeasurableSet A → (∀ w X, freeTrajectory 1 L t w X ∈ E → w ∈ A) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (testedMeshVisitorWeight S center R q η E ω) - 1) ∂freePathLaw 1 L t) ≤
        K * (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * (R + 3) ^ 3) * (coordinateWiener 1 A) ^ (1 / 2 : ℝ) := by
  let V := freeUnitCoverWeight (η + 1) ∘ canonicalVisitorFreeIncrement t
  have hMap := measurePreserving_canonicalVisitorFreeIncrement t
  have hV : Measurable V := (measurable_freeUnitCoverWeight _).comp hMap.measurable
  let K := (∫⁻ w, V w ^ (2 : ℝ) ∂coordinateWiener 1) ^ (1 / 2 : ℝ)
  have hPow (w : HalfIncrementPath) : freeUnitCoverWeight (η + 1) w ^ (2 : ℝ) =
      freeUnitCoverWeight (2 * (η + 1)) w := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast]
    dsimp only [freeUnitCoverWeight]
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), pow_two, ← Real.exp_add]
    congr 2
    ring
  have hK : K ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    simp only [V, Function.comp_apply, hPow]
    rw [hMap.lintegral_comp (measurable_freeUnitCoverWeight _)]
    exact lintegral_freeUnitCoverWeight_ne_top ht (by positivity)
  refine ⟨K, hK, ?_⟩
  intro L m hm S center hHome q R hR hRadius E hE A hA hSupport
  let F := testedMeshVisitorWeight S center R q η E
  let W := fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)
  let μ := (volume : Measure (Configuration ⟨1, L⟩))
  let G := fun p : CoordinatePaths 1 × Configuration ⟨1, L⟩ ↦ freeTrajectory 1 L t p.1 p.2
  let P := (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * (R + 3) ^ 3)
  have hW : Measurable W := ((Real.continuous_exp.measurable.comp
    (measurable_testedMeshVisitorWeight S center R q η hE)).sub_const 1).ennreal_ofReal
  have hG : Measurable G := (freeTrajectory_continuous 1 L t).measurable
  have hSection (w : CoordinatePaths 1) : (∫⁻ X, W (G (w, X)) ∂μ) ≤ P * A.indicator V w := by
    let n := pathCoverCount 1 (by norm_num) (canonicalVisitorFreeIncrement t w)
    obtain ⟨c, hc⟩ := pathCoverCount_spec (by norm_num : (0 : ℝ) < 1) (canonicalVisitorFreeIncrement t w)
    let U := ⋃ j : Fin n, ⋃ i ∈ S, {X : Configuration ⟨1, L⟩ |
      torusDistance L (center i) (G (w, X) (c j) 0) ≤ R + 3}
    let D := freeUnitCoverWeight η (canonicalVisitorFreeIncrement t w)
    have hU : MeasurableSet U := MeasurableSet.iUnion (fun j ↦ S.measurableSet_biUnion (fun i _ ↦
      measurableSet_le ((measurable_torusDistance_at L _).comp
        ((measurable_pi_apply 0).comp ((continuous_eval_const (c j)).measurable.comp
          (hG.comp (measurable_const.prodMk measurable_id))))) measurable_const))
    have hVisit (X : Configuration ⟨1, L⟩) (i : GoodSiteRouting.Child m)
        (hi : i ∈ canonicalPathVisitedSites S center R (G (w, X))) : X ∈ U := by
      obtain ⟨hiS, v, hv⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, hj⟩ := hc v
      have hNear := torusDistance_freeTrajectory_le_three t w X hj
      have hv' : torusDistance L (center i) (G (w, X) v 0) ≤ R := by
        rw [torusDistance_comm]
        exact hv
      refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiS, ?_⟩⟩⟩
      have hTri := torusDistance_triangle L (center i) (G (w, X) v 0) (G (w, X) (c j) 0)
      exact hTri.trans (add_le_add hv' hNear)
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      have hPoint (X : Configuration ⟨1, L⟩) : W (G (w, X)) ≤ U.indicator (fun _ ↦ D) X := by
        by_cases hEx : G (w, X) ∈ E
        · by_cases hX : X ∈ U
          · rw [indicator_of_mem hX]
            apply ENNReal.ofReal_le_ofReal
            refine (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr ?_)
            dsimp only [F]
            rw [testedMeshVisitorWeight, indicator_of_mem hEx]
            have hCount := card_canonicalPathVisitedSites_le_cover hm S center hHome q hRadius t w X
            have hCountR : ((canonicalPathVisitedSites S center R (G (w, X))).card : ℝ) ≤
                (↑((2 * q + 1) ^ 3 : ℕ) : ℝ) * (n : ℝ) := by exact_mod_cast hCount
            have hd : 0 < (↑((2 * q + 1) ^ 3 : ℕ) : ℝ) := by positivity
            exact (div_le_iff₀ hd).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hCountR hη])
          · have hEmpty : canonicalPathVisitedSites S center R (G (w, X)) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr (fun i hi ↦ hX (hVisit X i hi))
            simp [W, F, testedMeshVisitorWeight, hEx, hEmpty]
        · simp [W, F, testedMeshVisitorWeight, hEx]
      have hVol : μ U ≤ (n : ℝ≥0∞) * P := by
        refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype]
        have hLocal (j : Fin n) : μ (⋃ i ∈ S, {X : Configuration ⟨1, L⟩ |
            torusDistance L (center i) (G (w, X) (c j) 0) ≤ R + 3}) ≤ P := by
          refine (measure_biUnion_finset_le S _).trans ?_
          rw [show P = (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * (R + 3) ^ 3) from rfl,
            ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun i _ ↦ volume_freePathPosition_ball_le L t w (c j) (center i) (by positivity)
        exact (Finset.sum_le_sum fun j _ ↦ hLocal j).trans_eq (by simp [nsmul_eq_mul])
      have hCover : D * (n : ℝ≥0∞) ≤ V w := by
        rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from (ENNReal.ofReal_natCast n).symm]
        dsimp only [D, V, freeUnitCoverWeight, Function.comp_apply]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hN : (n : ℝ) ≤ Real.exp (n : ℝ) := by linarith only [Real.add_one_le_exp (n : ℝ)]
        change Real.exp (η * (n : ℝ)) * (n : ℝ) ≤ Real.exp ((η + 1) * (n : ℝ))
        refine (mul_le_mul_of_nonneg_left hN (Real.exp_nonneg _)).trans_eq ?_
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ ≤ ∫⁻ X, U.indicator (fun _ ↦ D) X ∂μ := lintegral_mono hPoint
        _ = D * μ U := lintegral_indicator_const hU _
        _ ≤ D * ((n : ℝ≥0∞) * P) := mul_le_mul' le_rfl hVol
        _ = P * (D * (n : ℝ≥0∞)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl hCover
    · rw [indicator_of_notMem hw, mul_zero]
      have hZero (X : Configuration ⟨1, L⟩) : W (G (w, X)) = 0 := by
        have hEx : G (w, X) ∉ E := fun h ↦ hw (hSupport w X h)
        simp [W, F, testedMeshVisitorWeight, hEx]
      simp only [hZero, lintegral_zero, le_refl]
  change (∫⁻ ω, W ω ∂((coordinateWiener 1).prod μ).map G) ≤ _
  rw [lintegral_map hW hG]
  have hFubini := lintegral_prod (μ := coordinateWiener 1) (ν := μ)
    (fun p ↦ W (G p)) (show AEMeasurable (fun p ↦ W (G p)) _ from (hW.comp hG).aemeasurable)
  rw [hFubini]
  refine (lintegral_mono hSection).trans ?_
  rw [lintegral_const_mul _ (hV.indicator hA), lintegral_indicator hA]
  calc
    _ ≤ P * (K * (coordinateWiener 1 A) ^ (1 / 2 : ℝ)) :=
      mul_le_mul' le_rfl (setLIntegral_le_L2_mul_measure_rpow hA hV)
    _ = _ := by dsimp only [P]; ac_rfl

end
end BoseEinstein
