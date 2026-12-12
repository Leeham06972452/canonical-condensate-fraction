import BoseEinstein.SingletonInsertionMass

/-!
# Removing one bath singleton changes the insertion mass by a bounded amount
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem singletonBranchMeanEnergy_split (b : Box) (w : BoundedRepulsion) {m : ℕ}
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (ω : ConfigurationPath b.particles b.side)
    (η : ConfigurationPath 1 b.side) :
    singletonBranchMeanEnergy b w ω η =
      singletonBranchMeanEnergy (b.withParticles m) w
        (restrictConfigurationPath b (fun i ↦ e (.inl i)) ω) η +
      singletonBranchMeanEnergy (b.withParticles 1) w
        (restrictConfigurationPath b (fun i ↦ e (.inr i)) ω) η := by
  let A := b.withParticles m
  let B := b.withParticles 1
  let X := restrictConfigurationPath b (fun i ↦ e (.inl i)) ω
  let Y := restrictConfigurationPath b (fun i ↦ e (.inr i)) ω
  have hE (u : Time) : singletonPairEnergy b w (ω u) (η u 0) =
      singletonPairEnergy A w (X u) (η u 0) + singletonPairEnergy B w (Y u) (η u 0) := by
    calc
      _ = ∑ i : Fin m ⊕ Fin 1, w.periodize b.side (ω u (e i) - η u 0) :=
        (e.sum_comp (fun i ↦ w.periodize b.side (ω u i - η u 0))).symm
      _ = _ := by rw [Fintype.sum_sum_type]; rfl
  unfold singletonBranchMeanEnergy
  simp_rw [hE]
  exact integral_add (integrable_singletonBranchEnergy A w X η) (integrable_singletonBranchEnergy B w Y η)

set_option maxHeartbeats 700000 in
/-- The extra interaction action is precisely the cross-action with the removed singleton. -/
theorem singletonCrossAction_split_bath (b : Box) (w : BoundedRepulsion) (t : ℝ) {m : ℕ}
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : σ (e (.inr 0)) = e (.inr 0))
    (p : LoopPathSample b) (η : LoopPathSample (b.withParticles 1)) :
    let A := b.withParticles m
    let B := b.withParticles 1
    let q := splitLoopPathSample b e p
    singletonCrossAction b w t (σ, p) η =
      singletonCrossAction A w t (τ, q.1) η + singletonCrossAction B w t (1, q.2) η := by
  let P : LabelledEndpoints b := (p.1.1, relabelConfiguration b σ p.1.2)
  let E := splitLoopEndpoints b e
  let F := splitLoopBranch b e
  let A := b.withParticles m
  let B := b.withParticles 1
  let q := splitLoopPathSample b e p
  let X₁ := loopBranchPath b t p.1 p.2.1
  let X₂ := loopBranchPath b t P p.2.2
  let Y := singletonInsertedBranches b t η
  let a := fun i : Fin m ↦ e (.inl i)
  let c := fun i : Fin 1 ↦ e (.inr i)
  have hB : (E P).1 = ((E p.1).1.1, relabelConfiguration A τ (E p.1).1.2) := by
    simp only [E, splitLoopEndpoints_fst, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b a σ τ hb]
  have hS (i : Fin 1) : σ (c i) = c ((1 : Equiv.Perm (Fin 1)) i) := by
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hc
  have hC : (E P).2 = (E p.1).2 := by
    simp only [E, splitLoopEndpoints_snd, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b c σ 1 hS]
    rfl
  have hA₁ : restrictConfigurationPath b a X₁ = (singletonBathBranches A t (τ, q.1)).1 := by
    change restrictConfigurationPath b a (loopBranchPath b t p.1 p.2.1) =
      loopBranchPath A t (E p.1).1 (F p.2.1).1
    rw [loopBranchPath_restrict, splitLoopEndpoints_fst, splitLoopBranch_fst]
  have hA₂ : restrictConfigurationPath b a X₂ = (singletonBathBranches A t (τ, q.1)).2 := by
    change restrictConfigurationPath b a (loopBranchPath b t P p.2.2) =
      loopBranchPath A t ((E p.1).1.1, relabelConfiguration A τ (E p.1).1.2) (F p.2.2).1
    rw [← hB, loopBranchPath_restrict, splitLoopEndpoints_fst, splitLoopBranch_fst]
  have hC₁ : restrictConfigurationPath b c X₁ = (singletonBathBranches B t (1, q.2)).1 := by
    change restrictConfigurationPath b c (loopBranchPath b t p.1 p.2.1) =
      loopBranchPath B t (E p.1).2 (F p.2.1).2
    rw [loopBranchPath_restrict, splitLoopEndpoints_snd, splitLoopBranch_snd]
  have hC₂ : restrictConfigurationPath b c X₂ = (singletonBathBranches B t (1, q.2)).2 := by
    change restrictConfigurationPath b c (loopBranchPath b t P p.2.2) =
      loopBranchPath B t (E p.1).2 (F p.2.2).2
    rw [← hC, loopBranchPath_restrict, splitLoopEndpoints_snd, splitLoopBranch_snd]
  have h₁ := singletonBranchMeanEnergy_split b w e X₁ Y.1
  have h₂ := singletonBranchMeanEnergy_split b w e X₂ Y.2
  change singletonBranchMeanEnergy b w X₁ Y.1 = _ at h₁
  change singletonBranchMeanEnergy b w X₂ Y.2 = _ at h₂
  rw [show (fun i ↦ e (.inl i)) = a from rfl, show (fun i ↦ e (.inr i)) = c from rfl, hA₁, hC₁] at h₁
  rw [show (fun i ↦ e (.inl i)) = a from rfl, show (fun i ↦ e (.inr i)) = c from rfl, hA₂, hC₂] at h₂
  change t * singletonBranchMeanEnergy b w X₁ Y.1 + t * singletonBranchMeanEnergy b w X₂ Y.2 = _
  rw [h₁, h₂]
  let g₁ := singletonBranchMeanEnergy A w (singletonBathBranches A t (τ, q.1)).1 Y.1
  let g₂ := singletonBranchMeanEnergy A w (singletonBathBranches A t (τ, q.1)).2 Y.2
  let h₁ := singletonBranchMeanEnergy B w (singletonBathBranches B t (1, q.2)).1 Y.1
  let h₂ := singletonBranchMeanEnergy B w (singletonBathBranches B t (1, q.2)).2 Y.2
  change t * (g₁ + h₁) + t * (g₂ + h₂) = (t * g₁ + t * g₂) + (t * h₁ + t * h₂)
  ring

private theorem exp_neg_sub_exp_neg_add {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ Real.exp (-a) - Real.exp (-(a + d)) ∧
      Real.exp (-a) - Real.exp (-(a + d)) ≤ d := by
  have hg : 0 ≤ 1 - Real.exp (-d) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))
  have h : Real.exp (-a) - Real.exp (-(a + d)) =
      Real.exp (-a) * (1 - Real.exp (-d)) := by rw [neg_add, Real.exp_add]; ring
  rw [h]
  refine ⟨mul_nonneg (Real.exp_nonneg _) hg, ?_⟩
  calc
    _ ≤ 1 * (1 - Real.exp (-d)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)) hg
    _ ≤ d := by linarith [Real.add_one_le_exp (-d)]

set_option maxHeartbeats 750000 in
theorem singletonInsertionMass_split_difference (b : Box) (w : BoundedRepulsion)
    {t : ℝ} (ht : 0 < t) {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : σ (e (.inr 0)) = e (.inr 0))
    (p : LoopPathSample b) :
    let q := splitLoopPathSample b e p
    let A := b.withParticles m
    let f := singletonInsertionMass A w t (τ, q.1) - singletonInsertionMass b w t (σ, p)
    0 ≤ f ∧ f ≤ (freeSingletonLoopMeasure b t univ).toReal * (2 * t * w.integralValue / b.volume) := by
  let q := splitLoopPathSample b e p
  let A := b.withParticles m
  let B := b.withParticles 1
  let μ := freeSingletonLoopMeasure b t
  let a := singletonCrossAction A w t (τ, q.1)
  let d := singletonCrossAction B w t (1, q.2)
  let F := singletonCrossAction b w t (σ, p)
  let f (η : LoopPathSample B) := Real.exp (-a η) - Real.exp (-F η)
  have ha : Integrable (fun η ↦ Real.exp (-a η)) μ := integrable_singletonCrossWeight_real A w ht (τ, q.1)
  have hF : Integrable (fun η ↦ Real.exp (-F η)) μ := integrable_singletonCrossWeight_real b w ht (σ, p)
  have hd : Integrable d μ := integrable_singletonCrossAction B w ht (1, q.2)
  have h (η : LoopPathSample B) : 0 ≤ f η ∧ f η ≤ d η := by
    have hsplit : F η = a η + d η := singletonCrossAction_split_bath b w t e σ τ hb hc p η
    change 0 ≤ Real.exp (-a η) - Real.exp (-F η) ∧ Real.exp (-a η) - Real.exp (-F η) ≤ d η
    rw [hsplit]
    exact exp_neg_sub_exp_neg_add (singletonCrossAction_nonneg A w ht.le (τ, q.1) η)
      (singletonCrossAction_nonneg B w ht.le (1, q.2) η)
  change 0 ≤ (∫ η, Real.exp (-a η) ∂μ) - (∫ η, Real.exp (-F η) ∂μ) ∧
    (∫ η, Real.exp (-a η) ∂μ) - (∫ η, Real.exp (-F η) ∂μ) ≤ _
  rw [← integral_sub ha hF]
  refine ⟨integral_nonneg (fun η ↦ (h η).1), (integral_mono (ha.sub hF) hd (fun η ↦ (h η).2)).trans ?_⟩
  have hA := integral_singletonCrossAction_le B w ht (1, q.2)
  change (∫ η, d η ∂μ) ≤ (μ univ).toReal * (2 * t * ((1 : ℕ) : ℝ) * w.integralValue / b.volume) at hA
  rw [Nat.cast_one, mul_one] at hA
  exact hA

end
end BoseEinstein
