import BoseEinstein.CanonicalMarkedColdPartitionInterpolation
import BoseEinstein.CanonicalColdSingletonAntiHeat

/-! # Affine interpolation after shifting the removed sector -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private summable_coldDiagonalTraceTerm from BoseEinstein.CanonicalMarkedColdSpectralInterpolation

noncomputable section

/-- A scalar on the removed sector contributes with its strip power to the
mixed trace and with its full weight to the anti-normal endpoint. -/
theorem tsum_coldDiagonalTraceTerm_le_shifted_affine
    {I J H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (u : HilbertBasis I ℂ H) (v : HilbertBasis J ℂ K) (x : I → ℝ) (y : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hxs : Summable x) (hys : Summable y)
    (hX : 0 < ∑' i, x i) (hY : 0 < ∑' j, y j) {χ : ℝ} (hχ : 0 < χ)
    (D : K →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    χ ^ r * (∑' p, coldDiagonalTraceTerm u v x y D r p) ≤
      (1 - r) * (∑' j, y j * ‖D (v j)‖ ^ 2) +
        r * (χ * (∑' i, x i * ‖D.adjoint (u i)‖ ^ 2)) := by
  let X (i : I) := χ * x i
  have hXpos : 0 < ∑' i, X i := by
    simp only [X, tsum_mul_left]
    exact mul_pos hχ hX
  have h := tsum_coldDiagonalTraceTerm_le_affine u v X y (fun i ↦ mul_nonneg hχ.le (hx i)) hy
    (hxs.mul_left χ) hys hXpos hY D hr hr₁
  have hScale (p : I × J) : coldDiagonalTraceTerm u v X y D r p =
      χ ^ r * coldDiagonalTraceTerm u v x y D r p := by
    simp only [coldDiagonalTraceTerm, X, Real.mul_rpow hχ.le (hx p.1)]
    ring
  have hAnti (i : I) : X i * ‖D.adjoint (u i)‖ ^ 2 = χ * (x i * ‖D.adjoint (u i)‖ ^ 2) :=
    mul_assoc _ _ _
  simpa only [hScale, hAnti, tsum_mul_left] using h

/-- Affine endpoint test with the removed-sector weight applied to the
anti-normal contribution. Both endpoints share the full-sector denominator. -/
def coldSmearedProductShiftedAffineMoment (b : Box) (m k : ℕ) (a : {a : ℝ // 0 < a})
    (T : Temperature) (s χ : ℝ) (g : Fin k → ColdTorusL2 b.side) : ℝ :=
  let r := s / T.val⁻¹
  (1 - r) * coldSmearedProductNormalMoment b m k a T g +
    r * (χ * coldSmearedProductAntiNormalMoment b m k a T g)

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The actual removed-arc kernel obeys the affine bound with a shifted
bath sector and the original full-sector partition denominator. -/
theorem coldRemovedArcSmearedProductIntegral_le_shifted_affine (b : Box) (m k : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) {s : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹)
    (g : Fin k → Lp ℂ 2 (volume : Measure (Torus b.side))) (g₀ : Fin k → Torus b.side → ℂ)
    (hg : ∀ i, Measurable (g₀ i)) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ i x, ‖g₀ i x‖ ≤ M) (hgEq : ∀ i, g i =ᵐ[volume] g₀ i)
    (hA : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles m) a) T)
    (hB : 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (m + k)) a) T)
    {χ : ℝ} (hχ : 0 < χ) :
    χ ^ (s / T.val⁻¹) * (((m + k).descFactorial k : ℝ) *
      (coldRemovedArcSmearedProductIntegral b m k a s (T.val⁻¹ - s) g₀).re /
        partitionFunction (hardSphereEigenenergy (b.withParticles (m + k)) a) T) ≤
      coldSmearedProductShiftedAffineMoment b m k a T s χ g := by
  let A := b.withParticles m
  let B := b.withParticles (m + k)
  let D := hardSphereSmearedAnnihilationProduct b a.val m k g
  let r := s / T.val⁻¹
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
  have hSum := tsum_coldDiagonalTraceTerm_le_shifted_affine (hardSphereEigenbasis A a) (hardSphereEigenbasis B a)
    x y (fun i ↦ (boltzmannWeight_pos (hardSphereEigenenergy A a) T i).le)
    (fun j ↦ (boltzmannWeight_pos (hardSphereEigenenergy B a) T j).le)
    (hardSphereBoltzmannTrace A a T).1 (hardSphereBoltzmannTrace B a T).1 hA hB hχ D hr hr'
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
  have h := div_le_div_of_nonneg_right hSum hB.le
  rw [mul_div_assoc] at h
  refine h.trans_eq ?_
  unfold coldSmearedProductShiftedAffineMoment coldSmearedProductNormalMoment coldSmearedProductAntiNormalMoment
  dsimp only
  change _ = (1 - r) * (_ / _) + r * (χ * (_ / _))
  ring

end
end BoseEinstein
