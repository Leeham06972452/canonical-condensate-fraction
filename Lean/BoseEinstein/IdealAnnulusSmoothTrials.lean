import BoseEinstein.IdealAnnulusFormTrace
import BoseEinstein.ConfinementGeometry

/-!
# Smooth trial states in the physical quadratic form

Label symmetry puts each smooth trial in the bosonic form domain. A
trial supported on separated configurations has only kinetic energy.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

/-- The torus does not shorten any coordinate distance between two
positions in a chart of side at most half the torus side. -/
theorem norm_sub_le_torusDistance_of_le_half_period (L : SideLength) (x y : Fin 3 → ℝ)
    (h : ∀ j, |x j - y j| ≤ L.val / 2) :
    ‖x - y‖ ≤ torusDistance L (fun j ↦ (x j : AddCircle L.val)) (fun j ↦ (y j : AddCircle L.val)) := by
  let a : Torus L := fun j ↦ (x j : AddCircle L.val)
  let b : Torus L := fun j ↦ (y j : AddCircle L.val)
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro j
  change ‖x j - y j‖ ≤ torusDistance L a b
  have hd : dist (a j) (b j) = |x j - y j| := by
    rw [dist_eq_norm]
    change ‖(x j : AddCircle L.val) - (y j : AddCircle L.val)‖ = _
    rw [← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').2
      (by simpa only [abs_of_pos L.property] using h j)
  rw [Real.norm_eq_abs, ← hd]
  exact coordinateDist_le_torusDistance L a b j

private theorem smoothTest_isBosonic_of_invariant {b : Box} {v : Interaction}
    (f : SmoothTest b v) (hf : ∀ σ : Equiv.Perm (Fin b.particles), ∀ X,
      f.toFun (relabelConfiguration b σ X) = f.toFun X) : IsBosonic b f.jet.1 := by
  intro σ
  have h := f.memLp.coeFn_toLp
  have hcomp := h.comp_tendsto
    (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.tendsto_ae
  filter_upwards [h, hcomp] with X hX hσX
  have heq := funext (relabelConfiguration_apply b σ X)
  rw [← heq]
  change f.jet.1 (relabelConfiguration b σ X) = f.jet.1 X
  rw [show f.jet.1 (relabelConfiguration b σ X) = f.toFun (relabelConfiguration b σ X) from hσX,
    hf σ X, show f.jet.1 X = f.toFun X from hX]

/-- A smooth permutation-invariant test gives a vector in the bosonic
quadratic form domain. -/
def SmoothTest.toBosonicFormTrial {b : Box} {v : Interaction} (f : SmoothTest b v)
    (hf : ∀ σ : Equiv.Perm (Fin b.particles), ∀ X, f.toFun (relabelConfiguration b σ X) = f.toFun X) :
    hilbertFormDomain b v :=
  ⟨(hilbertJetEquiv b).symm f.jet, (mem_hilbertFormDomain b v _).2 (by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨subset_closure ⟨f, rfl⟩, smoothTest_isBosonic_of_invariant f hf⟩)⟩

theorem SmoothTest.formEmbedding_toBosonicFormTrial {b : Box} {v : Interaction} (f : SmoothTest b v)
    (hf : ∀ σ : Equiv.Perm (Fin b.particles), ∀ X, f.toFun (relabelConfiguration b σ X) = f.toFun X) :
    (formEmbedding b v (f.toBosonicFormTrial hf)).val = f.jet.1 := by
  rw [formEmbedding_val]
  exact congrArg Prod.fst ((hilbertJetEquiv b).apply_symm_apply f.jet)

private theorem pairEnergy_eq_zero_of_separated (b : Box) (v : Interaction) (X : Configuration b)
    (h : ∀ i j, i ≠ j → confinementRange v < torusDistance b.side (X i) (X j)) :
    v.pairEnergy b X = 0 := by
  cases v with
  | hardSphere a => rfl
  | bounded w =>
    unfold Interaction.pairEnergy
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j hj
    exact boundedRepulsion_periodize_eq_zero_of_range_lt b.side w _ _
      (h i j (Finset.mem_filter.1 hj).2.ne)

/-- There is no interaction contribution when the smooth trial is supported
on configurations separated by more than the interaction range. -/
theorem SmoothTest.quadraticEnergy_eq_gradient_of_separated {b : Box} {v : Interaction} (f : SmoothTest b v)
    (hsep : ∀ X ∈ Function.support f.toFun, ∀ i j, i ≠ j →
      confinementRange v < torusDistance b.side (X i) (X j)) :
    quadraticEnergy b v f.jet = ∑ p : Direction b, ‖f.jet.2 p‖ ^ 2 := by
  unfold quadraticEnergy
  suffices (∫ X, v.pairEnergy b X * ‖f.jet.1 X‖ ^ 2) = 0 by rw [this, add_zero]
  calc
    _ = ∫ _ : Configuration b, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [f.memLp.coeFn_toLp] with X hX
      rw [show f.jet.1 X = f.toFun X from hX]
      by_cases hz : f.toFun X = 0
      · simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      · rw [pairEnergy_eq_zero_of_separated b v X (hsep X hz), zero_mul]
    _ = _ := by rw [integral_zero]

/-- A finite Bessel family of symmetric smooth trials supported on
separated configurations bounds the physical trace using their
kinetic energies. -/
theorem interactionPartitionFunction_ge_of_smoothBesselTrials {Ω : Type*} [Fintype Ω]
    (b : Box) (v : Interaction) (T : Temperature) (f : Ω → SmoothTest b v) (energy : Ω → ℝ)
    (hsymm : ∀ α (σ : Equiv.Perm (Fin b.particles)) X, (f α).toFun (relabelConfiguration b σ X) = (f α).toFun X)
    (hsep : ∀ α, ∀ X ∈ Function.support (f α).toFun, ∀ i j, i ≠ j →
      confinementRange v < torusDistance b.side (X i) (X j))
    (hBessel : ∀ x : ConfigurationL2 b, (∑ α, ‖⟪(f α).jet.1, x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2)
    (hEnergy : ∀ α, (∑ p : Direction b, ‖(f α).jet.2 p‖ ^ 2) ≤ energy α) :
    (∑ α, trialBoltzmannWeight T (‖(f α).jet.1‖ ^ 2) (energy α)) ≤ interactionPartitionFunction b v T := by
  let trial (α : Ω) := (f α).toBosonicFormTrial (hsymm α)
  have hPhysical (α : Ω) : (formEmbedding b v (trial α)).val = (f α).jet.1 :=
    (f α).formEmbedding_toBosonicFormTrial (hsymm α)
  have hNorm (α : Ω) : ‖formEmbedding b v (trial α)‖ = ‖(f α).jet.1‖ :=
    congrArg (fun x : ConfigurationL2 b ↦ ‖x‖) (hPhysical α)
  have hB (x : BosonicL2 b) : (∑ α, ‖⟪formEmbedding b v (trial α), x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
    change (∑ α, ‖⟪(formEmbedding b v (trial α)).val, x.val⟫_ℂ‖ ^ 2) ≤ ‖x.val‖ ^ 2
    simpa only [hPhysical] using hBessel x.val
  have hE (α : Ω) : quadraticEnergy b v (hilbertJetEquiv b (trial α).val) ≤ energy α := by
    change quadraticEnergy b v (hilbertJetEquiv b ((hilbertJetEquiv b).symm (f α).jet)) ≤ _
    rw [ContinuousLinearEquiv.apply_symm_apply, (f α).quadraticEnergy_eq_gradient_of_separated (hsep α)]
    exact hEnergy α
  simpa only [hNorm] using interactionPartitionFunction_ge_of_besselFormTrials b v T trial energy hB hE

end
end BoseEinstein
