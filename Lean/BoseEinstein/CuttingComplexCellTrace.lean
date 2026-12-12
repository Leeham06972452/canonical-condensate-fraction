import BoseEinstein.CuttingBoundedCellTrace
import BoseEinstein.CuttingPlacedDirichletWave

/-!
# Physical partition bounds from complex Euclidean cell trials
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Kinetic energy and intra-cell interaction of a Euclidean cell wave. -/
def cuttingEuclideanCellEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : SideLength) (v : Interaction) (F : (ι → Fin 3 → ℝ) → ℂ) : ℝ :=
  (∑ p : ι × Fin 3, ∫ X, ‖fderiv ℝ F X (cellDirection p)‖ ^ 2) +
    match v with
    | .bounded w => ∫ X, cuttingCellPotential L w X * ‖F X‖ ^ 2
    | .hardSphere _ => 0

open Classical in
private theorem orthonormal_liftedCuttingFamily {Ω : Type*}
    (b : Box) (v : Interaction) (F : Ω → LiftedConfiguration b → ℂ)
    (f : Ω → SmoothTest b v) (hRep : ∀ a X, (f a).toFun X = F a (liftConfiguration b X))
    (hF : ∀ a, Continuous (F a)) (hC : ∀ a, tsupport (F a) ⊆ fundamentalConfigurationInterior b)
    (hO : ∀ a d, (∫ X, conj (F a X) * F d X) = if a = d then 1 else 0) :
    Orthonormal ℂ (fun a ↦ (f a).jet.1) := by
  classical
  rw [orthonormal_iff_ite]
  intro a d
  let H (X : LiftedConfiguration b) := conj (F a X) * F d X
  have hH : Continuous H := (Complex.continuous_conj.comp (hF a)).mul (hF d)
  have hS : Function.support H ⊆ fundamentalConfigurationInterior b := by
    intro X hX
    apply hC a
    apply subset_closure
    intro hZ
    exact hX (by simp only [H, hZ, map_zero, zero_mul])
  calc
    ⟪(f a).jet.1, (f d).jet.1⟫_ℂ = ∫ X, H (liftConfiguration b X) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(f a).memLp.coeFn_toLp, (f d).memLp.coeFn_toLp] with X hA hD
      change (f a).jet.1 X = (f a).toFun X at hA
      change (f d).jet.1 X = (f d).toFun X at hD
      rw [RCLike.inner_apply, hA, hD, hRep a, hRep d]
      exact mul_comm _ _
    _ = ∫ X, H X := integral_liftConfiguration_eq_of_support b hH.aestronglyMeasurable hS
    _ = _ := hO a d

theorem integral_norm_sq_eq_one_of_conj_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℂ} (h : (∫ x, conj (F x) * F x ∂μ) = (1 : ℂ)) : (∫ x, ‖F x‖ ^ 2 ∂μ) = 1 := by
  have h₁ : ((∫ x, ‖F x‖ ^ 2 ∂μ : ℝ) : ℂ) = (1 : ℂ) := by
    rw [← integral_complex_ofReal]
    calc
      _ = ∫ x, conj (F x) * F x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x ↦ (Complex.ofReal_pow _ _).trans (Complex.conj_mul' (F x)).symm)
      _ = _ := h
  exact_mod_cast h₁

open Classical in
/-- A finite orthonormal complex family of smooth waves supported in a
Euclidean chart contributes its full form energies to the physical trace. -/
theorem interactionPartitionFunction_ge_of_cuttingEuclideanTrials {Ω : Type*} [Fintype Ω]
    (b : Box) (v : Interaction) (T : Temperature) (F : Ω → LiftedConfiguration b → ℂ)
    (hF : ∀ a, ContDiff ℝ smoothOrder (F a)) (hK : ∀ a, HasCompactSupport (F a))
    (hC : ∀ a, tsupport (F a) ⊆ fundamentalConfigurationInterior b)
    (hSymm : ∀ a (σ : Equiv.Perm (Fin b.particles)) X, F a (X ∘ σ) = F a X)
    (hAllowed : ∀ a, ∀ X ∈ tsupport (F a), projectConfiguration b X ∈ v.allowed b)
    (hO : ∀ a d, (∫ X, conj (F a X) * F d X) = if a = d then 1 else 0) :
    (∑ a, boltzmannWeight (fun i ↦ cuttingEuclideanCellEnergy b.side v (F i)) T a) ≤
      interactionPartitionFunction b v T := by
  classical
  have hN (a : Ω) : (∫ X, ‖F a X‖ ^ 2) = 1 :=
    integral_norm_sq_eq_one_of_conj_mul ((hO a a).trans (ite_eq_left rfl))
  cases v with
  | bounded w =>
    let f (i : Ω) := boundedEuclideanCellSmoothTest b w (F i) (hF i) (hK i) (hC i)
    have hWave : Orthonormal ℂ (fun i ↦ (f i).jet.1) :=
      orthonormal_liftedCuttingFamily b (.bounded w) F f (fun _ _ ↦ rfl) (fun a ↦ (hF a).continuous) hC hO
    have h := interactionPartitionFunction_ge_of_boundedEuclideanBesselTrials b w T F hF hK hC hSymm
      (fun x ↦ hWave.sum_inner_products_le x)
    simp_rw [hN, ← cuttingCellPotential_eq_pairEnergy b w] at h
    simpa only [cuttingEuclideanCellEnergy, trialBoltzmannWeight, boltzmannWeight, div_one, one_mul,
      cellDirection] using h
  | hardSphere a =>
    have hSep (i : Ω) (X : LiftedConfiguration b) (hX : X ∈ tsupport (F i))
        (j k : Fin b.particles) (hjk : j ≠ k) : confinementRange (.hardSphere a) <
          torusDistance b.side (projectConfiguration b X j) (projectConfiguration b X k) :=
      (mem_hardSphereDomain_iff_ne b a.val _).1 (hAllowed i X hX) j k hjk
    let f (i : Ω) := euclideanCellSmoothTest b (.hardSphere a) (F i) (hF i) (hK i) (hC i) (hSep i)
    have hWave : Orthonormal ℂ (fun i ↦ (f i).jet.1) :=
      orthonormal_liftedCuttingFamily b (.hardSphere a) F f (fun _ _ ↦ rfl)
        (fun a ↦ (hF a).continuous) hC hO
    have h := interactionPartitionFunction_ge_of_euclideanCellTrials b (.hardSphere a) T F hF hK hC hSymm hSep
      (fun x ↦ hWave.sum_inner_products_le x)
    simp_rw [hN] at h
    simpa only [cuttingEuclideanCellEnergy, add_zero, trialBoltzmannWeight, boltzmannWeight, div_one, one_mul,
      cellDirection] using h

end
end BoseEinstein
