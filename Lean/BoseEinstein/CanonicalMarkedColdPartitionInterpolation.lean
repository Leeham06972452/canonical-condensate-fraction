import BoseEinstein.CanonicalMarkedColdSmearedArcBound
import BoseEinstein.CanonicalColdPartitionInterpolation
import BoseEinstein.AdjacentFreeEnergyThermodynamic

/-! # Partition-normalized interpolation for the physical cold cut -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private summable_coldDiagonalTraceTerm from BoseEinstein.CanonicalMarkedColdSpectralInterpolation
noncomputable section

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The physical removed-arc term is bounded by an affine average of Gibbs
moments in their own sectors times the geometric partition factor. -/
theorem coldRemovedArcSmearedProductIntegral_le_partition_interpolation (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Fin k → Torus b.side → ℂ)
    (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) (hgEq : ∀ i, g i =ᵐ[volume] g₀ i)
    (hA : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles m) a) T)
    (hB : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (m + k)) a) T) :
    let A := b.withParticles m
    let B := b.withParticles (m + k)
    letI := completeSpace_hardSphereSector A a.val
    letI := completeSpace_hardSphereSector B a.val
    let D : HardSphereL2 B a.val →L[ℂ] HardSphereL2 A a.val :=
      hardSphereSmearedAnnihilationProduct b a.val m k g
    let D' := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardSphereL2 B a.val) (F := HardSphereL2 A a.val) D
    let r := s / T.val⁻¹
    let ZA := partitionFunction (hardSphereEigenenergy A a) T
    let ZB := partitionFunction (hardSphereEigenenergy B a) T
    ((m + k).descFactorial k : ℝ) * (coldRemovedArcSmearedProductIntegral b m k a s (T.val⁻¹ - s) g₀).re / ZB ≤
      (ZA / ZB) ^ r * ((1 - r) * ((∑' j, boltzmannWeight (hardSphereEigenenergy B a) T j * ‖D (hardSphereEigenbasis B a j)‖ ^ 2) / ZB) +
      r * ((∑' i, boltzmannWeight (hardSphereEigenenergy A a) T i * ‖D' (hardSphereEigenbasis A a i)‖ ^ 2) / ZA)) := by
  intro A B D D' r ZA ZB
  have := completeSpace_hardSphereSector A a.val
  have := completeSpace_hardSphereSector B a.val
  let x := boltzmannWeight (hardSphereEigenenergy A a) T
  let y := boltzmannWeight (hardSphereEigenenergy B a) T
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg hs.le hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  have hEq := descFactorial_mul_integral_coldArcSmearedProductTest_eq_trace b m k a T hs hShort g g₀ hg hM hgB hgEq hA hB
  dsimp only at hEq
  rw [← coldRemovedArcSmearedProductIntegral_eq_endpointTest b m k a hs (sub_pos.mpr hShort) hg hM hgB] at hEq
  simp_rw [bufferedSpectralEntry_self_eq_ofReal] at hEq
  have hSum := tsum_coldDiagonalTraceTerm_le_partition_interpolation (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
    x y (fun i ↦ (boltzmannWeight_pos (hardSphereEigenenergy A a) T i).le)
    (fun j ↦ (boltzmannWeight_pos (hardSphereEigenenergy B a) T j).le)
    (hardSphereBoltzmannTrace A a T).1 (hardSphereBoltzmannTrace B a T).1 hA hB D hr hr'
  have hSumm := summable_coldDiagonalTraceTerm (hardSphereEigenbasis A a) (hardSphereEigenbasis B a) x y
    (fun i ↦ (boltzmannWeight_pos (hardSphereEigenenergy A a) T i).le)
    (fun j ↦ (boltzmannWeight_pos (hardSphereEigenenergy B a) T j).le)
    (hardSphereBoltzmannTrace A a T).1 (hardSphereBoltzmannTrace B a T).1 hA hB D hr hr'
  change ((m + k).descFactorial k : ℂ) * (coldRemovedArcSmearedProductIntegral b m k a s (T.val⁻¹ - s) g₀) =
    ∑' p, ((coldDiagonalTraceTerm (hardSphereEigenbasis A a) (hardSphereEigenbasis B a) x y D r p : ℝ) : ℂ) at hEq
  have hCast := Complex.ofRealCLM.map_tsum hSumm
  change ((∑' p, coldDiagonalTraceTerm (hardSphereEigenbasis A a) (hardSphereEigenbasis B a) x y D r p : ℝ) : ℂ) =
    ∑' p, ((coldDiagonalTraceTerm (hardSphereEigenbasis A a) (hardSphereEigenbasis B a) x y D r p : ℝ) : ℂ) at hCast
  rw [← hCast] at hEq
  have hRe := congrArg Complex.re hEq
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.ofReal_re] at hRe
  rw [hRe]
  exact hSum

/-- A bound on the adjacent free-energy difference controls the partition
factor at the duration of the removed segment. -/
theorem canonicalPartitionRatio_rpow_le_of_freeEnergy_difference
    (A B : Box) (v : Interaction) (T : Temperature) {s M : ℝ} (hs : 0 ≤ s)
    (hA : 0 < interactionPartitionFunction A v T)
    (hB : 0 < interactionPartitionFunction B v T)
    (hF : canonicalFreeEnergy B v T - canonicalFreeEnergy A v T ≤ M) :
    (interactionPartitionFunction A v T / interactionPartitionFunction B v T) ^ (s / T.val⁻¹) ≤
      Real.exp (s * M) := by
  rw [Real.rpow_def_of_pos (div_pos hA hB), Real.log_div hA.ne' hB.ne']
  apply Real.exp_le_exp.mpr
  convert mul_le_mul_of_nonneg_left hF hs using 1
  rw [canonicalFreeEnergy, canonicalFreeEnergy, div_inv_eq_mul]
  ring

end
end BoseEinstein
