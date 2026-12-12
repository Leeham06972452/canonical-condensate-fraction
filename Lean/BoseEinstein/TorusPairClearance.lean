import BoseEinstein.TorusConfinedLift

/-!
# Uniform small positive clearance for confined torus pairs
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

private theorem measurable_torusLocalPosition_and_map_le (L : SideLength) (z : Torus L) :
    Measurable (torusLocalPosition L z) ∧
      (volume : Measure (Torus L)).map (torusLocalPosition L z) ≤ (volume : Measure Position) := by
  let _ : (volume : Measure (Torus L)).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  have hShift := measurePreserving_sub_right (volume : Measure (Torus L)) z
  have hC := map_centeredPosition_le_volume L
  refine ⟨hC.1.comp hShift.measurable, ?_⟩
  change Measure.map (centeredPosition L ∘ fun x ↦ x - z) volume ≤ _
  rw [← Measure.map_map hC.1 hShift.measurable, hShift.map_eq]
  exact hC.2

set_option maxHeartbeats 1150000 in
private theorem map_torusLocalPosition_pair_le (L : SideLength) (z : Torus L) :
    let F (X : Configuration ⟨2, L⟩) (i : Fin 2) := torusLocalPosition L z (X i)
    Measurable F ∧ (volume : Measure (Configuration ⟨2, L⟩)).map F ≤
      (volume : Measure (Fin 2 → Position)) := by
  intro F
  let f := torusLocalPosition L z
  obtain ⟨hf, hfm⟩ := measurable_torusLocalPosition_and_map_le L z
  have hF : Measurable F := Measurable.of_eval (fun i ↦ hf.comp (measurable_pi_apply i))
  let E := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Torus L)
  let P := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Position)
  have hE : MeasurePreserving E (volume : Measure (Configuration ⟨2, L⟩)) volume :=
    volume_preserving_piFinTwo _
  have hP : MeasurePreserving P (volume : Measure (Fin 2 → Position)) volume := volume_preserving_piFinTwo _
  have hEq : F = P.symm ∘ (Prod.map f f ∘ E) := by
    funext X
    change F X = P.symm (Prod.map f f (E X))
    apply P.injective
    rw [P.apply_symm_apply]
    rfl
  have hPair : (volume : Measure (Torus L × Torus L)).map (Prod.map f f) ≤
      (volume : Measure (Position × Position)) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.map_prod_map volume volume hf hf]
    exact Measure.prod_mono hfm hfm
  refine ⟨hF, ?_⟩
  rw [hEq, ← Measure.map_map P.symm.measurable ((hf.prodMap hf).comp hE.measurable),
    ← Measure.map_map (hf.prodMap hf) hE.measurable, hE.map_eq]
  exact (Measure.map_mono hPair P.symm.measurable).trans_eq (hP.symm P).map_eq

/-- The two paths are confined and maintain strict clearance with a
margin that is small at some time. -/
def confinedPairSmallPositiveClearance (L : SideLength) (z : Torus L) (a R δ : ℝ) :
    Set (ConfigurationPath 2 L) :=
  {ω | ∀ s j, torusDistance L z (ω s j) ≤ R} ∩
    smallPositiveClearance (fun p : ConfigurationPath 2 L × Time ↦ torusDistance L (p.1 p.2 0) (p.1 p.2 1)) a δ

set_option maxHeartbeats 950000 in
theorem measurableSet_confinedPairSmallPositiveClearance
    (L : SideLength) (z : Torus L) (a R δ : ℝ) :
    MeasurableSet (confinedPairSmallPositiveClearance L z a R δ) := by
  let d (p : Torus L × Torus L) := torusDistance L p.1 p.2
  have hd : Continuous d := BoseEinstein.continuous_torusDistance L
  have hConf : IsClosed {ω : ConfigurationPath 2 L | ∀ s j, torusDistance L z (ω s j) ≤ R} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun s ↦ isClosed_iInter (fun j ↦ ?_))
    have hX : Continuous (fun ω : ConfigurationPath 2 L ↦ ω s j) :=
      (continuous_apply j).comp (continuous_eval_const s)
    have hPair : Continuous (fun ω : ConfigurationPath 2 L ↦ (z, ω s j)) := continuous_const.prodMk hX
    change IsClosed {ω : ConfigurationPath 2 L | d (z, ω s j) ≤ R}
    exact isClosed_le (hd.comp hPair) continuous_const
  have hP (j : Fin 2) : Continuous (fun p : ConfigurationPath 2 L × Time ↦ p.1 p.2 j) :=
    (continuous_apply j).comp continuous_eval
  have hPair : Continuous (fun p : ConfigurationPath 2 L × Time ↦ (p.1 p.2 0, p.1 p.2 1)) :=
    (hP 0).prodMk (hP 1)
  have hD : Continuous (fun p : ConfigurationPath 2 L × Time ↦ d (p.1 p.2 0, p.1 p.2 1)) :=
    hd.comp hPair
  exact hConf.measurableSet.inter (measurableSet_smallPositiveClearance hD a δ)

set_option maxHeartbeats 1600000 in
/-- The confined torus pair can be tested on two Euclidean lifts with
bounded starts. Lebesgue volume of the local starts is dominated by
ordinary Euclidean volume. -/
theorem freePathLaw_confinedPairSmallPositiveClearance_le
    (L : SideLength) (t : ℝ) (z : Torus L) (a : ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hSide : 2 * R ≤ L.val / 2) (δ : ℝ) :
    freePathLaw 2 L t (confinedPairSmallPositiveClearance L z a R δ) ≤
      boundedLiftedPairLaw R (smallPositiveClearance (liftedPairDistance t) a δ) := by
  let μ := coordinateWiener 2
  let ν := (volume : Measure (Configuration ⟨2, L⟩))
  let ν' := (volume : Measure (Fin 2 → Position))
  let E := confinedPairSmallPositiveClearance L z a R δ
  let E' := smallPositiveClearance (liftedPairDistance t) a δ
  let S := Metric.closedBall (0 : Fin 2 → Position) R
  let F (X : Configuration ⟨2, L⟩) (i : Fin 2) := torusLocalPosition L z (X i)
  let G (p : CoordinatePaths 2 × Configuration ⟨2, L⟩) := freeTrajectory 2 L t p.1 p.2
  let P := Prod.map (id : CoordinatePaths 2 → CoordinatePaths 2) F
  obtain ⟨hF, hFm⟩ := map_torusLocalPosition_pair_le L z
  have hP : Measurable P := measurable_id.prodMap hF
  have hG : Measurable G := (freeTrajectory_continuous 2 L t).measurable
  have hE := measurableSet_confinedPairSmallPositiveClearance L z a R δ
  have hD : Continuous (liftedPairDistance t) :=
    ((continuous_liftedFreePosition t 0).sub (continuous_liftedFreePosition t 1)).norm
  have hE' : MeasurableSet E' := measurableSet_smallPositiveClearance hD a δ
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hPdom : (μ.prod ν).map P ≤ μ.prod ν' := by
    change (μ.prod ν).map (Prod.map id F) ≤ _
    rw [← Measure.map_prod_map μ ν measurable_id hF, Measure.map_id]
    exact Measure.prod_mono le_rfl hFm
  have hZero := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (coordinateWiener_initial_zero 2)
  have hStart := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (freeTrajectory_initial_ae 2 L t)
  have hAE : ∀ᵐ p ∂μ.prod ν, p ∈ G ⁻¹' E → p ∈ P ⁻¹' ((univ ×ˢ S) ∩ E') := by
    filter_upwards [hZero, hStart] with p hp h₀ hpE
    have hConf (u : Time) (i : Fin 2) : torusDistance L z (freeTrajectory 2 L t p.1 p.2 u i) ≤ R := hpE.1 u i
    have hMapStart : F p.2 ∈ S := by
      change dist (F p.2) 0 ≤ R
      rw [dist_pi_le_iff hR]
      intro j
      rw [Pi.zero_apply, dist_zero_right]
      change ‖torusLocalPosition L z (p.2 j)‖ ≤ R
      rw [norm_torusLocalPosition, ← h₀ p.2]
      exact hConf 0 j
    have hPair (u : Time) : liftedPairDistance t (P p, u) =
        torusDistance L (G p u 0) (G p u 1) :=
      liftedPairDistance_eq_torusDistance_of_confined L t z hSide p.1 p.2 hp hConf u
    refine ⟨⟨mem_univ _, hMapStart⟩, ?_, ?_⟩
    · intro u
      rw [hPair]
      exact hpE.2.1 u
    · obtain ⟨u, hu⟩ := hpE.2.2
      exact ⟨u, (hPair u).trans_le hu⟩
  have hRect : MeasurableSet ((univ ×ˢ S) ∩ E') := (MeasurableSet.univ.prod hS).inter hE'
  have hRestrict : μ.prod (ν'.restrict S) = (μ.prod ν').restrict (univ ×ˢ S) := by
    simpa only [Measure.restrict_univ] using Measure.prod_restrict (μ := μ) (ν := ν') univ S
  change (μ.prod ν).map G E ≤ (μ.prod (ν'.restrict S)) E'
  rw [Measure.map_apply hG hE, hRestrict, Measure.restrict_apply hE']
  calc
    _ ≤ (μ.prod ν) (P ⁻¹' ((univ ×ˢ S) ∩ E')) := measure_mono_ae hAE
    _ = (μ.prod ν).map P ((univ ×ˢ S) ∩ E') := (Measure.map_apply hP hRect).symm
    _ ≤ (μ.prod ν') ((univ ×ˢ S) ∩ E') := hPdom _
    _ = _ := by rw [inter_comm]

/-- A uniformly small positive clearance has vanishing two-path free
mass across all tori large enough to contain the confinement chart. -/
theorem eventually_uniform_freePathLaw_confinedPairSmallPositiveClearance
    (t a R : ℝ) (hR : 0 ≤ R) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (L : SideLength) (z : Torus L), 2 * R ≤ L.val / 2 →
      freePathLaw 2 L t (confinedPairSmallPositiveClearance L z a R (1 / (n + 1 : ℝ))) < ε := by
  filter_upwards [(tendsto_order.1 (tendsto_boundedLiftedPairLaw_smallPositiveClearance t a R)).2 ε hε]
    with n hn
  intro L z hSide
  exact (freePathLaw_confinedPairSmallPositiveClearance_le L t z a hR hSide _).trans_lt hn

end
end BoseEinstein
