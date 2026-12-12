import BoseEinstein.StaticProbeSubperiodFrozen
import BoseEinstein.LongProbeRerootComparison

/-! The single marked root and its two pinned arms in the actual repulsive ensemble. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- There are exactly two variable arms after freezing every other mark. -/
def subperiodRootArmEquiv (b : Box) (root : Fin b.particles) :
    Fin 2 ≃ RemainingArm (Frozen root) where
  toFun d := ⟨(root, d), by simp⟩
  invFun j := j.val.2
  left_inv _ := rfl
  right_inv j := by
    apply Subtype.ext
    have h : j.val.1 = root := by
      by_contra hn
      exact j.property (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩)
    exact Prod.ext h.symm rfl

/-- The anchor of one of the movable root's subperiod arms. -/
def staticProbeRootAnchor (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodMarkExterior b) (d : Fin 2) : Torus b.side :=
  (subperiodHalfAt e.2 d).1 ((subperiodCanonicalAssignment τ σ d).symm root)

private theorem subperiodRootHeat_eq_two (b : Box) (r : ℝ) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodMarkExterior b) (x : Torus b.side) :
    (∏ j : RemainingArm (Frozen root), canonicalSubperiodArmHeat b r τ σ e j.val x) =
      freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e 0) x *
      freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e 1) x := by
  rw [← Equiv.prod_comp (subperiodRootArmEquiv b root), Fin.prod_univ_two]
  rfl

private theorem measurePreserving_subperiodRootPositions (b : Box) (root : Fin b.particles) :
    MeasurePreserving (fun x : Torus b.side ↦ (fun _ ↦ x : UnfrozenMarkPositions b (Frozen root)))
      volume volume := by
  let I := {i : Fin b.particles // i ∉ Frozen root}
  let first : I := ⟨root, by simp⟩
  let _ : Unique I := ⟨⟨first⟩, fun j ↦ by
    apply Subtype.ext
    by_contra h
    exact j.property (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)⟩
  let μ := (volume : Measure (Torus b.side))
  let E := MeasurableEquiv.funUnique I (Torus b.side)
  have h := (measurePreserving_funUnique μ I).symm E
  change MeasurePreserving (fun x ↦ fun _ : I ↦ x) μ volume
  rw [volume_pi]
  have hP : (Measure.pi (fun _ : I ↦ μ)) =
      @Measure.pi I (fun _ ↦ Torus b.side) Unique.fintype _ (fun _ ↦ μ) :=
    congrArg (fun F ↦ @Measure.pi I (fun _ ↦ Torus b.side) F _ (fun _ ↦ μ)) (Subsingleton.elim _ _)
  rw [hP]
  exact h

/-- Conditional root mass with the heat of its two movable arms, all path weights, and a root test. -/
def staticProbeRootLocalMass (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (w : Torus b.side → ℝ)
    (G : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) : ℝ≥0∞ :=
  let F := Frozen root
  let E := splitTiltedSubperiodArms b F
  let J := staticProbeRemainingArmKernel b hr τ σ F
  ∫⁻ x : Torus b.side, ∫⁻ a,
    (freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 0) x *
      freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 1) x) *
        staticProbeSubperiodPathWeight b v l r τ σ w (E.symm ((e, fun _ ↦ x), a)) * G ((e, fun _ ↦ x), a)
    ∂J (e, fun _ ↦ x)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2400000 in
/-- Physical single-root disintegration. Only the root and its two arms vary in the inner integral. -/
theorem lintegral_staticProbeSubperiodLiftedBranch_root (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {w : Torus b.side → ℝ} (hw : Measurable w)
    {G : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G (splitTiltedSubperiodArms b (Frozen root) p)
        ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w) =
      ∫⁻ e, canonicalSubperiodFrozenHeat b l r τ σ (Frozen root) e.1 *
        staticProbeRootLocalMass b v l hr τ σ root w G e
        ∂canonicalSubperiodFrozenMarkPrior b l hr τ σ (Frozen root) := by
  rw [lintegral_staticProbeSubperiodLiftedBranch_frozen b v hl hr τ σ _ hw hG]
  apply lintegral_congr
  intro e
  let F := Frozen root
  let E := splitTiltedSubperiodArms b F
  let J := staticProbeRemainingArmKernel b hr τ σ F
  let H := canonicalSubperiodFrozenHeat b l r τ σ F e.1
  let W := staticProbeSubperiodPathWeight b v l r τ σ w
  let q (u : UnfrozenMarkPositions b F) (a : RemainingArm F → CanonicalSubperiodLift b) :=
    H * (∏ j : RemainingArm F, canonicalSubperiodArmHeat b r τ σ e.1.1 j.val (u ⟨j.val.1, j.property⟩)) *
      W (E.symm ((e, u), a)) * G ((e, u), a)
  have hq : Measurable (Function.uncurry q) := by
    have hArms (j : RemainingArm F) : Measurable (fun p : UnfrozenMarkPositions b F ×
        (RemainingArm F → CanonicalSubperiodLift b) ↦
          canonicalSubperiodArmHeat b r τ σ e.1.1 j.val (p.1 ⟨j.val.1, j.property⟩)) := by
      let y := (subperiodHalfAt e.1.1.2 j.val.2).1
        ((subperiodCanonicalAssignment τ σ j.val.2).symm j.val.1)
      let i : {i : Fin b.particles // i ∉ F} := ⟨j.val.1, j.property⟩
      let g (p : UnfrozenMarkPositions b F × (RemainingArm F → CanonicalSubperiodLift b)) :
          Torus b.side × Torus b.side := (y, p.1 i)
      have hg : Measurable g := measurable_const.prodMk ((measurable_pi_apply i).comp measurable_fst)
      unfold canonicalSubperiodArmHeat
      change Measurable ((fun p : Torus b.side × Torus b.side ↦ freeTorusHeatKernel b.side r p.1 p.2) ∘ g)
      exact (measurable_freeTorusHeatKernel b.side r).comp hg
    let f (p : UnfrozenMarkPositions b F × (RemainingArm F → CanonicalSubperiodLift b)) := ((e, p.1), p.2)
    have hf : Measurable f := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact ((measurable_const.mul (Finset.measurable_prod _ (fun j _ ↦ hArms j))).mul
      ((measurable_staticProbeSubperiodPathWeight b v l r τ σ hw).comp
        (E.symm.measurable.comp hf))).mul (hG.comp hf)
  let J₀ := J.comap (Prod.mk e) measurable_prodMk_left
  have hqInt : Measurable (fun u ↦ ∫⁻ a, q u a ∂J (e, u)) := by
    have h := hq.lintegral_kernel_prod_right' (κ := J₀)
    simpa only [J₀, Kernel.comap_apply, Function.uncurry_apply_pair] using h
  change (∫⁻ u, ∫⁻ a, q u a ∂J (e, u)) = _
  rw [← (measurePreserving_subperiodRootPositions b root).lintegral_comp hqInt]
  have hH : H ≠ ∞ := by
    unfold H canonicalSubperiodFrozenHeat
    apply ENNReal.mul_ne_top
    · rw [bridgeEndpointKernel_const_one_eq_prod, bridgeEndpointKernel_const_one_eq_prod]
      exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ freeTorusHeatKernel_ne_top _ hl _ _)
        (ENNReal.prod_ne_top fun _ _ ↦ freeTorusHeatKernel_ne_top _ hl _ _)
    · exact ENNReal.prod_ne_top fun j _ ↦ freeTorusHeatKernel_ne_top _ hr _ _
  change _ = H * staticProbeRootLocalMass b v l hr τ σ root w G e
  unfold staticProbeRootLocalMass
  rw [← lintegral_const_mul' _ _ hH]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul' _ _ hH]
  apply lintegral_congr
  intro a
  dsimp only [q, W, E, F]
  rw [subperiodRootHeat_eq_two]
  ac_rfl

end
end BoseEinstein
