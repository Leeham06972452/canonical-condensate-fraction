import BoseEinstein.OpenCyclePosition
import BoseEinstein.PathRelabel

/-! # Pointwise symmetry of the canonical open-cycle kernel -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Relabel both pins of the actual weighted bridge kernel. The winding and
noise changes of coordinates preserve the density pointwise in the pins. -/
theorem interactionKernel_relabel (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (X Y : Configuration b) :
    interactionKernel b v t (relabelConfiguration b σ X, relabelConfiguration b σ Y) =
      interactionKernel b v t (X, Y) := by
  let e : Direction b ≃ Direction b := σ.prodCongr (Equiv.refl (Fin 3))
  let R := relabelConfiguration b σ
  let B := MeasurableEquiv.piCongrLeft (fun _ : Direction b ↦ C(Time, ℝ)) e.symm
  let N := Equiv.piCongrLeft (fun _ : Direction b ↦ ℤ) e.symm
  let w := interactionPathWeight b v t
  have hB : MeasurePreserving B (coordinateBridge b.particles) (coordinateBridge b.particles) :=
    measurePreserving_piCongrLeft (fun _ : Direction b ↦ bridgeLaw) e.symm
  have hB_apply (β : CoordinatePaths b.particles) (j : Direction b) : B β j = β (e j) := by
    simp [B, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hN_apply (n : Direction b → ℤ) (j : Direction b) : N n j = n (e j) := by
    simp [N, Equiv.piCongrLeft_apply_eq_cast]
  have hw (ω : ConfigurationPath b.particles b.side) : w (relabelPath b σ ω) = w ω := by
    cases v with
    | bounded u =>
      exact congrArg ENNReal.ofReal (softPathWeight_relabel b u σ t ω)
    | hardSphere a =>
      classical
      simp only [w, interactionPathWeight, Set.indicator_apply, relabelPath_mem_staysAllowed]
  let F (p : LabelledEndpoints b) (n : Direction b → ℤ) :=
    displacementPDF b t (windingDisplacement b p n) *
      bridgeWeightAverage b t w p.1 (windingDisplacement b p n)
  change (∑' n, F (R X, R Y) n).toReal = (∑' n, F (X, Y) n).toReal
  apply congrArg ENNReal.toReal
  calc
    _ = ∑' n, F (R X, R Y) (N n) := (N.tsum_eq (F (R X, R Y))).symm
    _ = _ := by
      apply tsum_congr
      intro n
      let z := windingDisplacement b (X, Y) n
      let z' := windingDisplacement b (R X, R Y) (N n)
      have hZ (j : Direction b) : z' j = z (e j) := by
        rcases j with ⟨i, j⟩
        simp only [z', z, windingDisplacement, configurationFlat_apply, Pi.sub_apply,
          R, relabelConfiguration_apply, hN_apply]
        rfl
      have hPDF : displacementPDF b t z' = displacementPDF b t z := by
        unfold displacementPDF
        simp only [hZ]
        exact e.prod_comp (fun j ↦ gaussianPDF 0 (2 * t).toNNReal (z j))
      have hPath (β : CoordinatePaths b.particles) :
          bridgeTrajectory b t ((z', B β), R X) = relabelPath b σ (bridgeTrajectory b t ((z, β), X)) := by
        apply ContinuousMap.ext
        intro u
        funext i j
        simp only [bridgeTrajectory, ContinuousMap.coe_mk, displaceConfiguration, relabelPath_apply,
          R, relabelConfiguration_apply, hZ, hB_apply]
        rfl
      have hAvg : bridgeWeightAverage b t w (R X) z' = bridgeWeightAverage b t w X z := by
        unfold bridgeWeightAverage
        rw [← hB.lintegral_comp_emb B.measurableEmbedding
          (fun β ↦ w (bridgeTrajectory b t ((z', β), R X)))]
        apply lintegral_congr
        intro β
        rw [hPath, hw]
      exact congrArg₂ (· * ·) hPDF hAvg

/-- Interchanging the two open ends inverts the closing permutation. This
identity holds at every pair of fixed root positions. -/
theorem openRootDensity_symm_perm (b : Box) (v : Interaction) (t : ℝ)
    (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    openRootDensity b v t root σ x y = openRootDensity b v t root σ.symm y x := by
  let R := relabelConfiguration b σ
  let S := relabelConfiguration b σ.symm
  have hInv (U : Configuration b) : R (S U) = U := by
    funext i
    simp [R, S]
  let F (X : Configuration b) :=
    ∫⁻ Y : BathConfiguration b root, ENNReal.ofReal (openRootPair b v t root σ X Y x y)
  change (∫⁻ X, F X) = _
  rw [← (measurePreserving_relabelConfiguration b σ).lintegral_comp_emb R.measurableEmbedding F]
  apply lintegral_congr
  intro X
  apply lintegral_congr
  intro Y
  let U := (splitRootConfiguration b root).symm (x, Y)
  let V := (splitRootConfiguration b root).symm (y, Y)
  have hU : interactionKernel b v t (R X, U) = interactionKernel b v t (X, S U) := by
    have h := interactionKernel_relabel b v t σ X (S U)
    change interactionKernel b v t (R X, R (S U)) = _ at h
    rw [hInv U] at h
    exact h
  have hV : interactionKernel b v t (R X, R V) = interactionKernel b v t (X, V) :=
    interactionKernel_relabel b v t σ X V
  change ENNReal.ofReal (interactionKernel b v t (R X, U) * interactionKernel b v t (R X, R V)) =
    ENNReal.ofReal (interactionKernel b v t (X, V) * interactionKernel b v t (X, S U))
  rw [hU, hV, mul_comm]

/-- The physical canonical open-cycle kernel is symmetric pointwise. -/
theorem canonicalOpenCycleKernel_symm (b : Box) (v : Interaction) (T : Temperature)
    (x y : Torus b.side) :
    canonicalOpenCycleKernel b v T x y = canonicalOpenCycleKernel b v T y x := by
  let E : Equiv.Perm (Equiv.Perm (Fin b.particles)) :=
    ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩
  let t := T.val⁻¹ / 2
  unfold canonicalOpenCycleKernel
  congr 1
  apply Finset.sum_congr rfl
  intro root _
  calc
    _ = ∑ σ : Equiv.Perm (Fin b.particles), openRootDensity b v t root (E σ) y x :=
      Finset.sum_congr rfl (fun σ _ ↦ openRootDensity_symm_perm b v t root σ x y)
    _ = _ := Equiv.sum_comp E (fun σ ↦ openRootDensity b v t root σ y x)

end
end BoseEinstein
