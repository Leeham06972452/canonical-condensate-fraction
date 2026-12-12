import BoseEinstein.VacancyLabelledMesh
import BoseEinstein.SupportedTrace

/-!
# Bosonic and physical vacancy traces

The labelled vacancy step is self-adjoint and sends symmetric waves
into the supported sector. Its dyadic trace can be read in either
the occupation basis or the hard-sphere eigenbasis.
-/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere
open scoped ENNReal
noncomputable section

theorem isSelfAdjoint_labelledVacancyStep (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ) (z : Torus b.side)
    {t : ℝ} (ht : 0 < t) : IsSelfAdjoint (labelledVacancyStep b a r z t) := by
  let c := vacancyHoleIndicator b r z
  let M := boundedRealMultiplication c (vacancyHoleIndicator_memLp b r z)
  let K := killedTransition b.particles b.side a.val t
  have hM : IsSelfAdjoint M := isSelfAdjoint_boundedRealMultiplication c (vacancyHoleIndicator_memLp b r z)
  have hK : IsSelfAdjoint K := isSelfAdjoint_labelledHeat b (.hardSphere a) ht
  change star (M * K * M) = M * K * M
  rw [star_mul, star_mul, hM.star_eq, hK.star_eq, ← mul_assoc]

set_option maxHeartbeats 850000 in
private theorem exists_hardSphereL2_labelledVacancyStep (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ)
    (z : Torus b.side) (t : ℝ) (f : BosonicL2 b) :
    ∃ x : HardSphereL2 b a.val, hardSphereZeroExtension b a x = labelledVacancyStep b a r z t f.val := by
  let P := hardSphereHoleMask b a r z
  let c := vacancyHoleIndicator b r z
  let hc := vacancyHoleIndicator_memLp b r z
  let M := boundedRealMultiplication c hc
  let g : BosonicL2 b := ⟨M f.val, bosonic_boundedRealMultiplication b c hc (vacancyHoleIndicator_relabel b r z) f⟩
  obtain ⟨x, hx⟩ := exists_hardSphereL2_killedTransition b a t g
  refine ⟨P x, ?_⟩
  change M x.val.val = M (killedTransition b.particles b.side a.val t g.val)
  rw [hx]

set_option maxHeartbeats 850000 in
/-- The trace of the observed half-period has the same value on
occupation vectors and on the hard-sphere energy eigenvectors. -/
theorem occupationTrace_labelledVacancyHalf_eq_physical (b : Box) (a : {a : ℝ // 0 < a}) (r : ℝ) (z : Torus b.side)
    (T : Temperature) (n : ℕ) :
    let t := (vacancyStepTemperature T n).val⁻¹
    let A := labelledVacancyStep b a r z t ^ (2 ^ n : ℕ)
    (∑' k : Occupation b.particles, ENNReal.ofReal (‖A ((occupationBasis b) k).val‖ ^ 2)) =
      ENNReal.ofReal (∑' i, ‖(hardSphereVacancyStep b a r z T n ^ (2 ^ n : ℕ)) (hardSphereEigenbasis b a i)‖ ^ 2) := by
  intro t A
  let L := labelledVacancyStep b a r z t
  let K := hardSphereVacancyStep b a r z T n
  let B := hardSphereEigenbasis b a
  let J : HardSphereL2 b a.val →ₗᵢ[ℂ] BosonicL2 b := (hardSphereSubmodule b a.val).subtypeₗᵢ
  have ht : 0 < t := inv_pos.mpr (vacancyStepTemperature T n).property
  have hA : IsSelfAdjoint A := (isSelfAdjoint_labelledVacancyStep b a r z ht).pow _
  have hJ (f : HardSphereL2 b a.val) : A (J f).val = (J ((K ^ (2 ^ n : ℕ)) f)).val :=
    labelledVacancyStep_pow_comp_hardSphereZeroExtension b a r z T n (2 ^ n) f
  have hR (f : BosonicL2 b) : ∃ x, (J x).val = A f.val := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show (2 ^ n : ℕ) ≠ 0 by positivity)
    obtain ⟨y, hy⟩ := exists_hardSphereL2_labelledVacancyStep b a r z t f
    have hS := labelledVacancyStep_pow_comp_hardSphereZeroExtension b a r z T n m y
    refine ⟨(K ^ m) y, ?_⟩
    change hardSphereZeroExtension b a ((K ^ m) y) = (L ^ (2 ^ n : ℕ)) f.val
    rw [← hS, hy, hm, pow_succ]
    rfl
  rw [occupationTrace_eq_isometricSubspaceTrace b B J A hA (K ^ (2 ^ n : ℕ)) hR hJ,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (summable_hardSphereVacancyHalfTrace b a r z T n)]

end
end BoseEinstein
