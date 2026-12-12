import BoseEinstein.BoundedRealMultiplication
import BoseEinstein.FormHilbert
import BoseEinstein.BosonicSpace
import BoseEinstein.SmoothCutoff

/-!
# Smooth multiplication on the physical form domain

Multiplication by a bounded smooth real cutoff extends to the closed
form domain. The bounded derivatives give the product rule in L².
Permutation-invariant cutoffs preserve the bosonic part of the domain.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Multiply the wave component of a jet and apply the product rule
to its derivative components. -/
def multiplyFormJet (b : Box) (c : Configuration b → ℝ)
    (hc : MemLp (fun X ↦ (c X : ℂ)) ∞ volume)
    (d : Direction b → Configuration b → ℝ)
    (hd : ∀ p, MemLp (fun X ↦ (d p X : ℂ)) ∞ volume) : Jet b →L[ℂ] Jet b :=
  let V := ConfigurationL2 b
  let C := boundedRealMultiplication c hc
  let P := ContinuousLinearMap.fst ℂ V (Direction b → V)
  let Q := ContinuousLinearMap.snd ℂ V (Direction b → V)
  (C.comp P).prod (ContinuousLinearMap.pi (fun p : Direction b ↦
    C.comp ((ContinuousLinearMap.proj p).comp Q) + (boundedRealMultiplication (d p) (hd p)).comp P))

set_option maxHeartbeats 850000 in
private theorem multiplyFormJet_smoothTest (b : Box) (v : Interaction)
    (c : Configuration b → ℝ) (hc : MemLp (fun X ↦ (c X : ℂ)) ∞ volume)
    (d : Direction b → Configuration b → ℝ) (hd : ∀ p, MemLp (fun X ↦ (d p X : ℂ)) ∞ volume)
    (hSmooth : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ (c (projectConfiguration b X) : ℂ)))
    (hDer : ∀ p X, coordinateDerivative b (fun Y ↦ (c Y : ℂ)) p X = (d p X : ℂ))
    (f : SmoothTest b v) :
    ∃ g : SmoothTest b v, g.jet = multiplyFormJet b c hc d hd f.jet := by
  let u (X : Configuration b) := (c X : ℂ) * f.toFun X
  have hSupp : tsupport u ⊆ tsupport f.toFun := by
    apply closure_mono
    intro X hX hn
    apply hX
    change (c X : ℂ) * f.toFun X = 0
    rw [show f.toFun X = 0 from hn, mul_zero]
  let g := SmoothTest.ofContDiff b v u (hSmooth.mul f.smooth) (hSupp.trans f.support_allowed)
  refine ⟨g, Prod.ext ?_ (funext fun p ↦ ?_)⟩
  · change g.jet.1 = boundedRealMultiplication c hc f.jet.1
    apply Lp.ext
    filter_upwards [g.memLp.coeFn_toLp, f.memLp.coeFn_toLp, boundedRealMultiplication_ae c hc f.jet.1]
      with X hg hf hC
    change g.jet.1 X = u X at hg
    change f.jet.1 X = f.toFun X at hf
    rw [hg, hC, hf]
  · let A := boundedRealMultiplication c hc (f.jet.2 p)
    let B := boundedRealMultiplication (d p) (hd p) f.jet.1
    change g.jet.2 p = A + B
    apply Lp.ext
    filter_upwards [(g.partial_memLp p).coeFn_toLp, (f.partial_memLp p).coeFn_toLp, f.memLp.coeFn_toLp,
      boundedRealMultiplication_ae c hc (f.jet.2 p),
      boundedRealMultiplication_ae (d p) (hd p) f.jet.1, Lp.coeFn_add A B]
      with X hg hGrad hf hC hD hAB
    change g.jet.2 p X = coordinateDerivative b u p X at hg
    change f.jet.2 p X = coordinateDerivative b f.toFun p X at hGrad
    change f.jet.1 X = f.toFun X at hf
    change A X = (c X : ℂ) * f.jet.2 p X at hC
    change B X = (d p X : ℂ) * f.jet.1 X at hD
    change (A + B) X = A X + B X at hAB
    rw [hg, hAB, hC, hD, hGrad, hf]
    dsimp only [u, coordinateDerivative]
    rw [fderiv_fun_mul (hSmooth.differentiable (by simp)).differentiableAt
      (f.smooth.differentiable (by simp)).differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul, project_liftConfiguration]
    change (c X : ℂ) * coordinateDerivative b f.toFun p X +
      f.toFun X * coordinateDerivative b (fun Y ↦ (c Y : ℂ)) p X = _
    rw [hDer]
    exact congrArg (fun z : ℂ ↦ (c X : ℂ) * coordinateDerivative b f.toFun p X + z)
      (mul_comm (f.toFun X) (d p X : ℂ))

set_option maxHeartbeats 750000 in
/-- The product rule extends by closure to every vector in the bosonic
physical quadratic form domain. -/
theorem multiplyFormJet_mem_formDomain (b : Box) (v : Interaction)
    (c : Configuration b → ℝ) (hc : MemLp (fun X ↦ (c X : ℂ)) ∞ volume)
    (d : Direction b → Configuration b → ℝ) (hd : ∀ p, MemLp (fun X ↦ (d p X : ℂ)) ∞ volume)
    (hSmooth : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ (c (projectConfiguration b X) : ℂ)))
    (hDer : ∀ p X, coordinateDerivative b (fun Y ↦ (c Y : ℂ)) p X = (d p X : ℂ))
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b), c (relabelConfiguration b σ X) = c X)
    {u : Jet b} (hu : u ∈ formDomain b v) :
    multiplyFormJet b c hc d hd u ∈ formDomain b v := by
  let M := multiplyFormJet b c hc d hd
  have hS : Set.range (SmoothTest.jet (b := b) (v := v)) ⊆ M ⁻¹'
      closure (Set.range (SmoothTest.jet (b := b) (v := v))) := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨g, h⟩ := multiplyFormJet_smoothTest b v c hc d hd hSmooth hDer f
    exact subset_closure ⟨g, h⟩
  refine ⟨closure_minimal hS (isClosed_closure.preimage M.continuous) hu.1, ?_⟩
  change IsBosonic b (boundedRealMultiplication c hc u.1)
  intro σ
  let P := relabelConfiguration b σ
  let F := boundedRealMultiplication c hc u.1
  have hF := boundedRealMultiplication_ae c hc u.1
  have hP := (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae hF
  filter_upwards [hF, hP, hu.2 σ] with X hX hPX hUX
  have hEq : (fun i ↦ X (σ i)) = P X := funext fun i ↦ (relabelConfiguration_apply b σ X i).symm
  change F (fun i ↦ X (σ i)) = F X
  change u.1 (fun i ↦ X (σ i)) = u.1 X at hUX
  rw [hEq] at hUX ⊢
  change F (P X) = (c (P X) : ℂ) * u.1 (P X) at hPX
  rw [hPX, hX, hUX, hSym σ X]

end
end BoseEinstein
