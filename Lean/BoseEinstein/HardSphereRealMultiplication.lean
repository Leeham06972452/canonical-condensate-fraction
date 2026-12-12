import BoseEinstein.BoundedRealMultiplication
import BoseEinstein.HardSphereHeat

/-!
# Symmetric multiplication in the hard-sphere sector

A bounded real symmetric multiplier preserves both bosonic symmetry
and support on the allowed configurations.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section

theorem bosonic_boundedRealMultiplication (b : Box)
    (c : Configuration b → ℝ) (hc : MemLp (fun X ↦ (c X : ℂ)) ∞ volume)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, c (relabelConfiguration b σ X) = c X)
    (f : BosonicL2 b) :
    boundedRealMultiplication c hc f.val ∈ bosonicSubmodule b := by
  apply (mem_bosonicSubmodule b _).mpr
  intro σ
  let R := relabelConfiguration b σ
  let u := boundedRealMultiplication c hc f.val
  have hU := boundedRealMultiplication_ae c hc f.val
  have hR := (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae hU
  have hf := (mem_bosonicSubmodule b f.val).mp f.property σ
  filter_upwards [hU, hR, hf] with X hX hRX hfX
  have hEq : R X = fun i ↦ X (σ i) := funext (relabelConfiguration_apply b σ X)
  change u (fun i ↦ X (σ i)) = u X
  rw [← hEq, hRX, hX, hSym σ X, hEq, hfX]

/-- Real multiplication compressed to the physical hard-sphere sector. -/
def hardSphereRealMultiplication (b : Box) (a : {a : ℝ // 0 < a}) (c : Configuration b → ℝ)
    (hc : MemLp (fun X ↦ (c X : ℂ)) ∞ volume)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, c (relabelConfiguration b σ X) = c X) :
    HardSphereL2 b a.val →L[ℂ] HardSphereL2 b a.val := by
  let A := boundedRealMultiplication c hc
  let E := hardSphereZeroExtension b a
  let B := (A.comp E).codRestrict (bosonicSubmodule b) (fun f ↦ bosonic_boundedRealMultiplication b c hc hSym f.val)
  refine B.codRestrict (hardSphereSubmodule b a.val) (fun f ↦ ?_)
  apply (mem_hardSphereSubmodule b a.val (B f)).mpr
  have hf := (mem_hardSphereSubmodule b a.val f.val).mp f.property
  filter_upwards [boundedRealMultiplication_ae c hc f.val.val, hf] with X hX hfX hDom
  change A f.val.val X = 0
  rw [hX, hfX hDom, mul_zero]

theorem hardSphereRealMultiplication_val (b : Box) (a : {a : ℝ // 0 < a}) (c : Configuration b → ℝ)
    (hc : MemLp (fun X ↦ (c X : ℂ)) ∞ volume)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, c (relabelConfiguration b σ X) = c X)
    (f : HardSphereL2 b a.val) :
    (hardSphereRealMultiplication b a c hc hSym f).val.val = boundedRealMultiplication c hc f.val.val := rfl

theorem isSelfAdjoint_hardSphereRealMultiplication (b : Box) (a : {a : ℝ // 0 < a})
    (c : Configuration b → ℝ) (hc : MemLp (fun X ↦ (c X : ℂ)) ∞ volume)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, c (relabelConfiguration b σ X) = c X) :
    IsSelfAdjoint (hardSphereRealMultiplication b a c hc hSym) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_boundedRealMultiplication c hc)) f.val.val g.val.val

theorem norm_hardSphereRealMultiplication_le (b : Box) (a : {a : ℝ // 0 < a})
    (c : Configuration b → ℝ) (hc : MemLp (fun X ↦ (c X : ℂ)) ∞ volume)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, c (relabelConfiguration b σ X) = c X)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ᵐ X ∂(volume : Measure (Configuration b)), |c X| ≤ M) :
    ContinuousLinearMap.opNorm (hardSphereRealMultiplication b a c hc hSym) ≤ M := by
  let A := boundedRealMultiplication c hc
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  change ‖A f.val.val‖ ≤ M * ‖f.val.val‖
  exact (A.le_opNorm f.val.val).trans
    (mul_le_mul_of_nonneg_right (norm_boundedRealMultiplication_le c hc hM hB) (norm_nonneg _))

end
end BoseEinstein
