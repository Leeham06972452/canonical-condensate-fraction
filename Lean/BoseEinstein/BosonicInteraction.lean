import BoseEinstein.BosonicSpace
import BoseEinstein.InteractionEnergy

/-!
# The interaction on the symmetric sector

The bounded pair energy is a permutation-invariant multiplication operator.
Its restriction gives the interaction term in the bosonic Hamiltonian.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace

noncomputable section

theorem twice_sum_unordered {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : ι → ι → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * (∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j) =
      ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
  simp only [Finset.sum_filter]
  have hswap : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    calc
      (∑ i, ∑ j, if j < i then f i j else 0) =
          ∑ i, ∑ j, if i < j then f j i else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hf j i]
  calc
    _ = (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if j < i then f i j else 0) := by rw [hswap]; ring
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with hij | hij | hij
      · simp [hij, hij.ne, hij.not_gt]
      · subst j
        simp
      · simp [hij, hij.ne', hij.not_gt]

/-- The pair energy written as a sum over both orders of the distinct labels. -/
theorem twice_boundedPairEnergy (b : Box) (w : BoundedRepulsion) (X : Configuration b) :
    2 * (Interaction.bounded w).pairEnergy b X =
      ∑ i : Fin b.particles, ∑ j : Fin b.particles,
        if i ≠ j then w.periodize b.side (X i - X j) else 0 := by
  let f (i j : Fin b.particles) := w.periodize b.side (X i - X j)
  exact twice_sum_unordered f (fun i j ↦ by dsimp only [f]; rw [← neg_sub, w.periodize_neg])

theorem Interaction.pairEnergy_relabel (v : Interaction) (b : Box)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    v.pairEnergy b (relabelConfiguration b σ X) = v.pairEnergy b X := by
  cases v with
  | hardSphere _ => rfl
  | bounded w =>
    let f (Y : Configuration b) (i j : Fin b.particles) :=
      w.periodize b.side (Y i - Y j)
    apply mul_left_cancel₀ (a := (2 : ℝ)) (by norm_num)
    rw [twice_boundedPairEnergy, twice_boundedPairEnergy]
    let g (i j : Fin b.particles) := if i ≠ j then f X i j else 0
    calc
      (∑ i, ∑ j, if i ≠ j then f (relabelConfiguration b σ X) i j else 0) =
          ∑ i, ∑ j, g (σ i) (σ j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp [f, g]
      _ = ∑ i, ∑ j, g (σ i) j := Finset.sum_congr rfl (fun i _ ↦ Equiv.sum_comp σ (g (σ i)))
      _ = _ := Equiv.sum_comp σ fun i ↦ ∑ j, g i j

theorem pairInteractionOperator_preserves_bosonic (b : Box) (v : Interaction)
    (ψ : ConfigurationL2 b) (hψ : IsBosonic b ψ) :
    IsBosonic b (pairInteractionOperator b v ψ) := by
  intro σ
  have hV := pairInteractionOperator_ae_eq b v ψ
  have hrel := hV.comp_tendsto
    (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hV, hrel, hψ σ] with X hX hσX hψX
  have heq : relabelConfiguration b σ X = fun i ↦ X (σ i) :=
    funext (relabelConfiguration_apply b σ X)
  change (pairInteractionOperator b v ψ) (fun i ↦ X (σ i)) = (pairInteractionOperator b v ψ) X
  change (pairInteractionOperator b v ψ) (relabelConfiguration b σ X) =
    (v.pairEnergy b (relabelConfiguration b σ X) : ℂ) * ψ (relabelConfiguration b σ X) at hσX
  rw [← heq, hσX, hX, v.pairEnergy_relabel, heq, hψX]

/-- The bounded pair-potential term on the actual symmetric Hilbert space. -/
def bosonicPairOperator (b : Box) (v : Interaction) : BosonicL2 b →L[ℂ] BosonicL2 b :=
  ((pairInteractionOperator b v).comp (bosonicSubmodule b).subtypeL).codRestrict
    (bosonicSubmodule b) fun ψ ↦ (mem_bosonicSubmodule b _).2
      (pairInteractionOperator_preserves_bosonic b v ψ.val ((mem_bosonicSubmodule b _).1 ψ.property))

theorem isSelfAdjoint_bosonicPairOperator (b : Box) (v : Interaction) :
    IsSelfAdjoint (bosonicPairOperator b v) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  change ⟪pairInteractionOperator b v ψ.val, φ.val⟫_ℂ =
    ⟪ψ.val, pairInteractionOperator b v φ.val⟫_ℂ
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
    (isSelfAdjoint_pairInteractionOperator b v)) ψ.val φ.val

theorem bosonicPairOperator_inner_nonneg (b : Box) (v : Interaction) (ψ : BosonicL2 b) :
    0 ≤ (⟪ψ, bosonicPairOperator b v ψ⟫_ℂ).re := by
  change 0 ≤ (⟪ψ.val, pairInteractionOperator b v ψ.val⟫_ℂ).re
  rw [pairInteractionOperator_inner_re]
  exact integral_nonneg (fun X ↦ mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _))

end
end BoseEinstein
