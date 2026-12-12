import BoseEinstein.OpenCycleBathBound

/-!
# Open-cycle bounds with fixed spatial endpoints
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem measurable_fix_right {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {F : A × (B × C) → D}
    (hF : Measurable F) (c : C) :
    Measurable (fun p : A × B ↦ F (p.1, p.2, c)) :=
  hF.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- The unnormalized one-particle kernel for one closing permutation and a specified root. -/
def openRootDensity (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) : ℝ≥0∞ :=
  ∫⁻ X : Configuration b, ∫⁻ Y : BathConfiguration b root, ENNReal.ofReal (openRootPair b v t root σ X Y x y)

set_option maxHeartbeats 550000 in
/-- For fixed endpoints the bath still factors out and the open cycle retains its heat kernel. -/
theorem openRootDensity_le_bath (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) {m n : ℕ}
    (e : Fin m ⊕ Fin (n + 1) ≃ Fin b.particles) (hr : e (.inr 0) = root)
    (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i)))
    (hc : ∀ i, σ (e (.inr i)) = e (.inr (finRotate (n + 1) i)))
    (x y : Torus b.side) :
    openRootDensity b v t root σ x y ≤
      (fixedPermutationLoopMeasure (b.withParticles m) v t τ) univ *
        freeTorusHeatKernel b.side ((n + 1 : ℕ) * (2 * t)) x y := by
  let P := Configuration (b.withParticles (n + 1)) × Configuration (b.withParticles n)
  let G (p : P) := freeOpenCycleWeight b.side t n p.1 p.2 x y
  have hG : Measurable G := measurable_fix_right (measurable_freeOpenCycleWeight b.side t n) (x, y)
  let H (X : Configuration b) (Y : BathConfiguration b root) :=
    ENNReal.ofReal (openRootPair b v t root σ X Y x y)
  let bathMass := fixedPermutationLoopMeasure (b.withParticles m) v t τ univ
  have hPoint (X : Configuration b) (Y : BathConfiguration b root) :
      let u := splitCycleConfiguration b e X
      let w := splitOpenCycleConfiguration b root e hr Y
      H X Y ≤ ENNReal.ofReal (permutationLoopPair (b.withParticles m) v t τ (u.1, w.1)) * G (u.2, w.2) :=
    openRootPair_le_splitCycle b v ht root σ e hr τ hb hc X Y x y
  have hMass : (∫⁻ M : Configuration (b.withParticles (n + 1)),
      ∫⁻ Y : Configuration (b.withParticles n), G (M, Y)) =
      freeTorusHeatKernel b.side ((n + 1 : ℕ) * (2 * t)) x y :=
    lintegral_freeOpenCycle_atEndpoints b.side ht n x y
  calc
    _ ≤ bathMass * (∫⁻ M : Configuration (b.withParticles (n + 1)),
      ∫⁻ Y : Configuration (b.withParticles n), G (M, Y)) :=
      lintegral_openRootBath_le b v ht root e hr τ H G hG hPoint
    _ = _ := congrArg (fun z : ℝ≥0∞ ↦ bathMass * z) hMass

end
end BoseEinstein
