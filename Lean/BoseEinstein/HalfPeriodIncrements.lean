import BoseEinstein.HalfPeriodReference

/-!
# Lifted increments and their reference law

Each coordinate of a free increment is a Gaussian endpoint times the
linear path plus the independent pinned bridge. Grouping the three
coordinates of each particle gives a product reference across particles.
-/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

abbrev HalfIncrementPath := Fin 3 → C(Time, ℝ)

/-- Euclidean increments on a half-period, parametrized by the unit interval. -/
def liftedHalfIncrements (b : Box) (t : ℝ) (p : BridgeSample b) :
    Fin b.particles → HalfIncrementPath :=
  fun i j ↦ p.1.1 (i, j) • linearPath + Real.sqrt (2 * t) • p.1.2 (i, j)

theorem measurable_liftedHalfIncrements (b : Box) (t : ℝ) : Measurable (liftedHalfIncrements b t) := by
  apply Continuous.measurable
  unfold liftedHalfIncrements
  fun_prop

theorem liftedHalfIncrements_project (b : Box) (t : ℝ) (p : BridgeSample b) (u : Time)
    (i : Fin b.particles) (j : Fin 3) :
    bridgeTrajectory b t p u i j = p.2 i j + (liftedHalfIncrements b t p i j u : AddCircle b.side.val) := by
  change p.2 i j + (((u : ℝ) * p.1.1 (i, j) + Real.sqrt (2 * t) * p.1.2 (i, j) u : ℝ) : AddCircle b.side.val) =
    p.2 i j + (((p.1.1 (i, j) • linearPath + Real.sqrt (2 * t) • p.1.2 (i, j)) u : ℝ) : AddCircle b.side.val)
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, linearPath, ContinuousMap.coe_mk]
  rw [mul_comm (u : ℝ)]

/-- The canonical lifted increments start from zero almost surely. -/
theorem liftedHalfIncrements_zero_ae (b : Box) (v : Interaction) (T : Temperature) :
    ∀ᵐ p ∂canonicalHalfMeasure b v T, ∀ i j, liftedHalfIncrements b (T.val⁻¹ / 2) p i j 0 = 0 := by
  let t := T.val⁻¹ / 2
  have hAc : canonicalHalfMeasure b v T ≪ bridgeSampleMeasure b t := by
    rw [canonicalHalfMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hβ := (Measure.quasiMeasurePreserving_fst (μ := (displacementLaw b t).prod
    (coordinateBridge b.particles)) (ν := (volume : Measure (Configuration b)))).ae
      ((Measure.quasiMeasurePreserving_snd (μ := displacementLaw b t) (ν := coordinateBridge b.particles)).ae
        (coordinateBridge_endpoints b.particles))
  filter_upwards [hAc.ae_le hβ] with p hp
  intro i j
  simp [liftedHalfIncrements, linearPath, (hp (i, j)).1]

/-- The scaled Wiener increment in one spatial coordinate. -/
def freeIncrementCoordinateLaw (t : ℝ) : Measure C(Time, ℝ) :=
  wiener.map (fun ω : C(Time, ℝ) ↦ Real.sqrt (2 * t) • ω)

instance (t : ℝ) : IsProbabilityMeasure (freeIncrementCoordinateLaw t) := by
  unfold freeIncrementCoordinateLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun ω : C(Time, ℝ) ↦ Real.sqrt (2 * t) • ω) from by fun_prop).aemeasurable).mpr inferInstance

/-- The three-dimensional free Brownian increment of diffusivity one
over the half-period \(t\), parametrized by the unit interval. -/
def freeHalfIncrementLaw (t : ℝ) : Measure HalfIncrementPath :=
  Measure.pi (fun _ ↦ freeIncrementCoordinateLaw t)

instance (t : ℝ) : IsProbabilityMeasure (freeHalfIncrementLaw t) := by
  unfold freeHalfIncrementLaw
  infer_instance

/-- Reverse an increment path and subtract its new start. -/
def reverseHalfIncrement (ω : HalfIncrementPath) : HalfIncrementPath := fun j ↦ reverseIncrements (ω j)

theorem measurePreserving_reverseHalfIncrement (t : ℝ) :
    MeasurePreserving reverseHalfIncrement (freeHalfIncrementLaw t) (freeHalfIncrementLaw t) := by
  let S (ω : C(Time, ℝ)) := Real.sqrt (2*t) • ω
  have hS : Measurable S := by unfold S; fun_prop
  have hrev := reverseIncrements_preserving
  have he : reverseIncrements ∘ S = S ∘ reverseIncrements := by
    funext ω
    exact map_smul reverseIncrements _ ω
  have hC : MeasurePreserving reverseIncrements (freeIncrementCoordinateLaw t) (freeIncrementCoordinateLaw t) := by
    refine ⟨hrev.measurable, ?_⟩
    change (wiener.map S).map reverseIncrements = wiener.map S
    rw [Measure.map_map hrev.measurable hS, he, ← Measure.map_map hS hrev.measurable, hrev.map_eq]
  refine ⟨Measurable.of_eval fun j ↦ hC.measurable.comp (measurable_pi_apply j), ?_⟩
  unfold freeHalfIncrementLaw reverseHalfIncrement
  rw [Measure.pi_map_pi (fun _ ↦ hC.measurable.aemeasurable)]
  simp only [hC.map_eq]

theorem reversedHalfIncrements_project (b : Box) (t : ℝ) (p : BridgeSample b) (u : Time)
    (i : Fin b.particles) (j : Fin 3) :
    bridgeTrajectory b t p (reverseTime u) i j = bridgeTrajectory b t p 1 i j +
      (reverseHalfIncrement (liftedHalfIncrements b t p i) j u : AddCircle b.side.val) := by
  rw [liftedHalfIncrements_project b t p (reverseTime u), liftedHalfIncrements_project b t p 1]
  simp only [reverseHalfIncrement, reverseIncrements_apply, AddCircle.coe_sub]
  abel

private theorem freeIncrementCoordinateLaw_eq (t : ℝ) (ht : 0 ≤ t) :
    freeIncrementCoordinateLaw t =
      ((gaussianReal 0 (2 * t).toNNReal).prod bridgeLaw).map
        (fun p : ℝ × C(Time, ℝ) ↦ p.1 • linearPath + Real.sqrt (2 * t) • p.2) := by
  let s := Real.sqrt (2*t)
  let M (z : ℝ) := s*z
  let U := Prod.map M (id : C(Time, ℝ) → C(Time, ℝ))
  have hM : MeasurePreserving M (gaussianReal 0 1) (gaussianReal 0 (2*t).toNNReal) := by
    have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) s
    have hvar : (⟨s^2, sq_nonneg _⟩ : NNReal) = (2*t).toNNReal := by
      apply Subtype.ext
      change (Real.sqrt (2*t))^2 = ((2*t).toNNReal : ℝ)
      exact (Real.sq_sqrt (by positivity)).trans (Real.coe_toNNReal _ (by positivity)).symm
    refine ⟨by unfold M; fun_prop, ?_⟩
    have hh := h.map_eq
    simp only [id_eq, mul_zero, mul_one] at hh
    exact hh.trans (congrArg (gaussianReal 0) hvar)
  have hU : MeasurePreserving U ((gaussianReal 0 1).prod bridgeLaw)
      ((gaussianReal 0 (2*t).toNNReal).prod bridgeLaw) :=
    hM.prod (MeasurePreserving.id _)
  let F (p : ℝ × C(Time, ℝ)) := p.1 • linearPath + s • p.2
  let G (p : ℝ × C(Time, ℝ)) := p.1 • linearPath + p.2
  let S (ω : C(Time, ℝ)) := s • ω
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hS : Measurable S := by unfold S; fun_prop
  have he : S ∘ G = F ∘ U := by
    funext p
    change s • (p.1 • linearPath + p.2) = (s*p.1) • linearPath + s • p.2
    rw [smul_add, smul_smul]
  change wiener.map S = (((gaussianReal 0 (2*t).toNNReal).prod bridgeLaw)).map F
  rw [wiener_disintegration, Measure.map_map hS hG, he, ← Measure.map_map hF hU.measurable, hU.map_eq]

private theorem measurePreserving_liftedCoordinateIncrements (b : Box) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving
      (fun (p : ConfigurationDisplacement b × CoordinatePaths b.particles) j ↦
        p.1 j • linearPath + Real.sqrt (2*t) • p.2 j)
      ((displacementLaw b t).prod (coordinateBridge b.particles))
      (Measure.pi fun _ : Direction b ↦ freeIncrementCoordinateLaw t) := by
  let U (p : ConfigurationDisplacement b × CoordinatePaths b.particles) (j : Direction b) :=
    p.1 j • linearPath + Real.sqrt (2*t) • p.2 j
  have hU : Measurable U := by apply Continuous.measurable; unfold U; fun_prop
  refine ⟨hU, ?_⟩
  have h := measurePreserving_arrowProdEquivProdArrow ℝ C(Time, ℝ) (Direction b)
    (fun _ ↦ gaussianReal 0 (2*t).toNNReal) (fun _ ↦ bridgeLaw)
  change ((Measure.pi (fun _ : Direction b ↦ gaussianReal 0 (2*t).toNNReal)).prod
    (Measure.pi (fun _ : Direction b ↦ bridgeLaw))).map U = _
  rw [← h.map_eq, Measure.map_map hU h.measurable]
  let F (p : ℝ × C(Time, ℝ)) := p.1 • linearPath + Real.sqrt (2*t) • p.2
  have hF : Measurable F := by unfold F; fun_prop
  change (Measure.pi fun _ : Direction b ↦ (gaussianReal 0 (2*t).toNNReal).prod bridgeLaw).map
    (fun p j ↦ F (p j)) = _
  rw [Measure.pi_map_pi (fun _ ↦ hF.aemeasurable)]
  have h := (freeIncrementCoordinateLaw_eq t ht).symm
  exact congrArg (fun μ : Measure C(Time, ℝ) ↦ Measure.pi (fun _ : Direction b ↦ μ)) h

/-- Group the component laws of a product indexed by pairs. -/
private theorem measurePreserving_curry_pi {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (x : ι × κ → α) i j ↦ x (i, j))
      (Measure.pi (fun _ : ι × κ ↦ μ))
      (Measure.pi (fun _ : ι ↦ Measure.pi (fun _ : κ ↦ μ))) := by
  let e : (ι × κ → α) ≃ᵐ (ι → κ → α) :=
    { Equiv.curry ι κ α with
      measurable_toFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)
      measurable_invFun := Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have he : MeasurePreserving e.symm (Measure.pi (fun _ : ι ↦ Measure.pi (fun _ : κ ↦ μ)))
      (Measure.pi (fun _ : ι × κ ↦ μ)) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq (fun s hs ↦ ?_)).symm⟩
    have h := (MeasurableSet.univ_pi hs)
    rw [Measure.map_apply e.symm.measurable h]
    have heq : e.symm ⁻¹' univ.pi s = univ.pi (fun i ↦ univ.pi (fun j ↦ s (i, j))) := by
      ext x
      change (∀ p : ι × κ, p ∈ univ → x p.1 p.2 ∈ s p) ↔
        (∀ i : ι, i ∈ univ → ∀ j : κ, j ∈ univ → x i j ∈ s (i, j))
      simp
    rw [heq, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : ι × κ ↦ μ (s p))).symm
  exact he.symm e.symm

theorem map_canonicalHalfReference_liftedHalfIncrements (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    (canonicalHalfReference b v T).map (liftedHalfIncrements b (T.val⁻¹ / 2)) =
      Measure.pi (fun _ : Fin b.particles ↦ freeHalfIncrementLaw (T.val⁻¹ / 2)) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  let _ := isProbabilityMeasure_canonicalHalfPositionMeasure b v T hZ
  exact ((measurePreserving_curry_pi (ι := Fin b.particles) (κ := Fin 3) (freeIncrementCoordinateLaw t)).comp
    ((measurePreserving_liftedCoordinateIncrements b ht.le).comp measurePreserving_fst)).map_eq

/-- Law of one lifted canonical increment. -/
def canonicalHalfIncrementLaw (b : Box) (v : Interaction) (T : Temperature) (i : Fin b.particles) :
    Measure HalfIncrementPath :=
  (canonicalHalfMeasure b v T).map (fun p ↦ liftedHalfIncrements b (T.val⁻¹ / 2) p i)

theorem isProbabilityMeasure_canonicalHalfIncrementLaw (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (i : Fin b.particles) :
    IsProbabilityMeasure (canonicalHalfIncrementLaw b v T i) := by
  let _ := isProbabilityMeasure_canonicalHalfMeasure b v T hZ
  exact (Measure.isProbabilityMeasure_map_iff ((measurable_pi_apply i).comp
    (measurable_liftedHalfIncrements b _)).aemeasurable).mpr inferInstance

end
end BoseEinstein
