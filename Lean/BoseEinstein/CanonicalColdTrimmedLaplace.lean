import BoseEinstein.CanonicalColdTrimmedCut
import BoseEinstein.StaticProbePhysicalPressure

/-! Laplace control on the same trimmed cut regions used by the physical shortage test. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness
open scoped ENNReal Classical

open private coldStaticField_measurable coldStaticField_nonneg from BoseEinstein.StaticProbePhysicalPressure

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 1300000 in
/-- The inner quarter-cell static barrier and the actual short-time
spectral diagonal yield the Laplace input for the outer half-cell shortage. -/
theorem exists_canonicalColdTrimmedLaplace_of_diagonals :
    ∃ (C : ℝ) (hC : 0 < C), ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
      (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) {m : ℕ},
      0 < m → ∀ (S : Finset (Child m)) {ε γ : ℝ} (hε : 0 < ε),
      let radius := torusMeshWidth b.side m
      let field := ε / radius ^ 2
      let K := C / radius ^ 2
      let hfield : 0 ≤ field := div_nonneg hε.le (sq_nonneg _)
      let hK : 0 ≤ K := div_nonneg hC.le (sq_nonneg _)
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
      T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      γ * (S.card : ℝ) * radius ≤ -canonicalStaticFieldPressure b (.hardSphere a) T
        (inner.indicator (fun _ ↦ (1 : ℝ))) (-field) →
      (∀ (η : Torus b.side → ℝ) (hMeas : Measurable η)
        (hSmooth : ContDiff ℝ smoothOrder (coldProbeLift b.side η)) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
        (hGrad : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K),
        (∀ x ∈ inner, η x = 1) → (∀ x ∉ U, η x = 0) →
        let s := coldCutGibbsTrial b a T hMeas hSmooth hη hK hGrad zero_le_one hZ
        let e := coldProbeTrialEnergy b a T hMeas hSmooth hη hK hGrad hZ (field := field)
        ∀ i, HasDerivWithinAt (staticProbePathDiagonal b (.hardSphere a)
          (coldStaticField_measurable hMeas (field := field)) (coldStaticField_nonneg (η := η) hfield)
          (formEmbedding b (.hardSphere a) (s.state i))) (-e i) (Ici 0) 0) →
      ∃ η : Torus b.side → ℝ, Measurable η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∉ U, η x = 0) ∧
        (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b (.hardSphere a) T) ≤
          Real.exp (-(S.card : ℝ) * (γ / (2 * (ε + C)) * radius ^ 3)) := by
  obtain ⟨C, hC, hCutoff⟩ := exists_canonicalColdTrimmedCutoff
  refine ⟨C, hC, ?_⟩
  intro b a T hZ m hm S ε γ hε radius field K hfield hK inner U hTemp hBarrier hDiagonal
  have hRadius : 0 < radius := div_pos b.side.property (Nat.cast_pos.mpr hm)
  let N := (S.card : ℝ)
  let density := (b.particles : ℝ) / b.side.val ^ 3
  let meanBound := density * (N * (radius / 2) ^ 3)
  let barrier := γ * N * radius
  obtain ⟨η, hCont, hSmooth, hη, hPlateau, hSupport, hGrad⟩ := hCutoff b.side hm S
  have hMeas := hCont.measurable
  have hInnerMeas : MeasurableSet inner := measurableSet_coldProbeHalfRegion _ _ _ _
  have hCost : 0 < field + K := add_pos_of_pos_of_nonneg (div_pos hε (by positivity)) hK
  have hTemp' : T.val * meanBound ≤ barrier / 2 := by
    have hPos : 0 ≤ N * radius / 8 := by positivity
    have h := mul_le_mul_of_nonneg_right hTemp hPos
    dsimp only [meanBound, barrier] at ⊢
    change T.val * density * radius ^ 2 * (N * radius / 8) ≤ 4 * γ * (N * radius / 8) at h
    linarith only [h, show T.val * (density * (N * (radius / 2) ^ 3)) =
      T.val * density * radius ^ 2 * (N * radius / 8) by ring, show γ * N * radius / 2 =
      4 * γ * (N * radius / 8) by ring]
  have hMean := integral_canonicalCutLaw_trimmedField_le b (.hardSphere a) T hZ hm S hMeas hη hSupport
  have hBarrier' : barrier ≤ -canonicalStaticFieldPressure b (.hardSphere a) T (fun x ↦ η x ^ 2) (-field) :=
    coldProbe_repulsiveBarrier_le b (.hardSphere a) T hZ hMeas hInnerMeas hη hPlateau hfield hBarrier
  have hLaplace := canonicalColdCut_laplace_le_of_physicalDiagonals b a T hMeas hSmooth hη hK hGrad hZ
    hfield hCost hTemp' (hDiagonal η hMeas hSmooth hη hGrad hPlateau hSupport) hMean hBarrier'
  refine ⟨η, hMeas, hη, hSupport, hLaplace.trans_eq ?_⟩
  congr 1
  dsimp only [barrier, field, K, N]
  field_simp [hRadius.ne', (add_pos hε hC).ne']

end
end BoseEinstein
