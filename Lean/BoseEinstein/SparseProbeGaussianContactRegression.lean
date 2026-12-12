import BoseEinstein.DeletionTransportArmSelfContact
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Conditional cubic contact bounds from a Gaussian regression residual. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal

noncomputable section

private theorem sparseProbe_gaussianCube_le (mean : Point) {variance : ℝ≥0} {floor radius : ℝ}
    (hFloor : 0 < floor) (hVar : floor ≤ (variance : ℝ)) (hr : 0 ≤ radius) (center : Point) :
    (Measure.pi fun j : Fin 3 ↦ gaussianReal (mean j) variance) (cube center radius) ≤
      ENNReal.ofReal ((2 * radius * (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3) := by
  have hv : 0 < variance := NNReal.coe_pos.mp (hFloor.trans_le hVar)
  refine (gaussianPi_apply_cube_le _ _ hv hr).trans (ENNReal.ofReal_le_ofReal ?_)
  have hRoots : Real.sqrt (2 * Real.pi * floor) ≤ Real.sqrt (2 * Real.pi * (variance : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVar (by positivity))
  have hRoot : 0 < Real.sqrt (2 * Real.pi * floor) := by positivity
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hRoot.trans_le hRoots) hRoot).2 hRoots) (by positivity)) 3

private theorem measurableSet_sparseProbe_variableCube {J : Type*} [Fintype J]
    {c : (J → ℝ) → Point} {r : (J → ℝ) → ℝ} (hc : Measurable c) (hr : Measurable r) :
    MeasurableSet {p : Point × (J → ℝ) | p.1 ∈ cube (c p.2) (r p.2)} := by
  let Q := Point × (J → ℝ)
  let A (j : Fin 3) : Set Q := {p | c p.2 j - r p.2 ≤ p.1 j ∧ p.1 j ≤ c p.2 j + r p.2}
  have hA (j : Fin 3) : MeasurableSet (A j) := by
    have hX : Measurable (fun p : Q ↦ p.1 j) := (measurable_pi_apply j).comp measurable_fst
    have hC : Measurable (fun p : Q ↦ c p.2 j) := (measurable_pi_apply j).comp (hc.comp measurable_snd)
    have hR : Measurable (fun p : Q ↦ r p.2) := hr.comp measurable_snd
    exact (measurableSet_le (hC.sub hR) hX).inter (measurableSet_le hX (hC.add hR))
  have hSet : {p : Q | p.1 ∈ cube (c p.2) (r p.2)} = ⋂ j, A j := by
    ext p
    change ((∀ j, c p.2 j - r p.2 ≤ p.1 j) ∧ ∀ j, p.1 j ≤ c p.2 j + r p.2) ↔ p ∈ ⋂ j, A j
    simp only [mem_iInter, A, mem_ofPred_eq, forall_and]
  rw [hSet]
  exact MeasurableSet.iInter hA

set_option maxHeartbeats 1300000 in
/-- Once the three-dimensional residual is uncorrelated with a jointly
Gaussian finite increment record, the center and contact radius may depend
on the entire record. Its conditional small-ball cost stays cubic in that
radius and is uniform in the resulting center. -/
theorem sparseProbe_variableGaussianContact_le {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Point} {Y : Ω → J → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hJoint : HasGaussianLaw (fun p ↦ (X p, Y p)) μ)
    (hZero : ∀ i j, cov[fun p ↦ X p i, fun p ↦ Y p j; μ] = 0)
    (mean : Point) {variance : ℝ≥0} {floor : ℝ} (hFloor : 0 < floor) (hVar : floor ≤ (variance : ℝ))
    (hLaw : HasLaw X (Measure.pi fun j : Fin 3 ↦ gaussianReal (mean j) variance) μ)
    {center : (J → ℝ) → Point} {radius : (J → ℝ) → ℝ} (hc : Measurable center)
    (hr : Measurable radius) (hRadius : ∀ y, 0 ≤ radius y) :
    μ {p | dist (X p) (center (Y p)) ≤ radius (Y p)} ≤
      ∫⁻ p, ENNReal.ofReal ((2 * radius (Y p) * (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3) ∂μ := by
  let G := Measure.pi (fun j : Fin 3 ↦ gaussianReal (mean j) variance)
  let N := μ.map Y
  let C := {p : Point × (J → ℝ) | p.1 ∈ cube (center p.2) (radius p.2)}
  let F (p : Ω) := (X p, Y p)
  have hF : Measurable F := hX.prodMk hY
  have hC : MeasurableSet C := measurableSet_sparseProbe_variableCube hc hr
  have hN : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hI : IndepFun X Y μ := hJoint.indepFun_of_covariance_eval hZero
  have hMap : μ.map F = G.prod N := by
    unfold F G N
    rw [hI.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hLaw.map_eq]
  have hSub : {p | dist (X p) (center (Y p)) ≤ radius (Y p)} ⊆ F ⁻¹' C := by
    intro p hp
    change dist (X p) (center (Y p)) ≤ radius (Y p) at hp
    rw [dist_eq_norm] at hp
    have h j : |X p j - center (Y p) j| ≤ radius (Y p) :=
      (norm_le_pi_norm (X p - center (Y p)) j).trans hp
    change (∀ j, center (Y p) j - radius (Y p) ≤ X p j) ∧ ∀ j, X p j ≤ center (Y p) j + radius (Y p)
    exact ⟨fun j ↦ by linarith only [(abs_le.mp (h j)).1], fun j ↦ by linarith only [(abs_le.mp (h j)).2]⟩
  let g (y : J → ℝ) := ENNReal.ofReal ((2 * radius y * (Real.sqrt (2 * Real.pi * floor))⁻¹) ^ 3)
  have hg : Measurable g := (((hr.const_mul 2).mul_const _).pow_const 3).ennreal_ofReal
  calc
    _ ≤ μ (F ⁻¹' C) := measure_mono hSub
    _ = (G.prod N) C := by rw [← Measure.map_apply hF hC, hMap]
    _ = ∫⁻ y, G (cube (center y) (radius y)) ∂N := by
      rw [Measure.prod_apply_symm hC]
      apply lintegral_congr
      intro y
      rfl
    _ ≤ ∫⁻ y, g y ∂N := lintegral_mono fun y ↦ sparseProbe_gaussianCube_le mean hFloor hVar (hRadius y) _
    _ = _ := lintegral_map hg hY

end
end BoseEinstein
