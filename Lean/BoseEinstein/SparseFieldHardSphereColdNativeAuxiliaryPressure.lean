import BoseEinstein.SparseFieldHardSphereColdPressure
import BoseEinstein.ExchangeCoarseTiltedDensity

/-! Cold hard-sphere pressure with the manuscript inverse temperature for the auxiliary exchange. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open OAI.HardSphere GoodSiteRouting
open scoped ENNReal

open private sparseTorusEnvelopeReal_mem_Icc from BoseEinstein.SparseThinPressureMesh

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The auxiliary rough estimate for an attractive sector trial, with the exact simultaneous
plateau readout on a family of healing cells. -/
def hardSphereColdNativeAuxiliaryDefectBound (b : Box) (a H : SideLength) (T : Temperature)
    (m : ℕ) (f : Torus b.side → ℝ) (μ u K l₀ D : ℝ) : Prop :=
  let d := torusMeshWidth b.side m
  let n := exchangeCoarseMeshSubdivision b.side m l₀
  let l := torusMeshWidth b.side (m * n)
  let base : Fin 3 → ℝ := fun _ ↦ (H.val - d) / 2
  let E := staticFieldSectorExcess b (.hardSphere a) T f 1 μ
  ∀ (j : Fin (b.particles + 1)) (U : SectorSpectralTrial (b.withParticles j) (.hardSphere a)),
    E j = U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T +
      μ * ((b.particles : ℝ) - j.val) →
    ∀ (hn : 0 < n) (cells : Finset (Child m)), cells.Nonempty →
      ∃ auxiliary : Child m → FockSpectralTrial H (.hardSphere a),
        (∀ i ∈ cells, Summable (auxiliary i).weightedSectorEnergy) ∧
        (∑ i ∈ exchangeCoarseMeshRefinement hn cells,
          ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂U.exchangePositionMeasure) =
            ∑ i ∈ cells, (auxiliary i).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
        (∑ i ∈ cells, (auxiliary i).massiveReferenceDefect (T.val⁻¹ / rescaledKineticCoefficient) u) ≤
          D * (E j + (cells.card : ℝ) * K + u * ∫ X,
            (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂U.exchangePositionMeasure)

set_option maxHeartbeats 3400000 in
/-- The actual hard-sphere attractive pressure at a cold dyadic clock follows from the
native auxiliary plateau and massive-reference defect estimates. -/
theorem exists_hardSphereColdStaticFieldMaxSectorRatio_sparseEnvelope_log_le_of_nativeAuxiliaryDefect
    {growth : ℝ≥0∞} (hGrowth : growth ≠ ∞) {ν M D O β₀ : ℝ}
    (hν : ν < 1) (hM : 0 ≤ M) (hD : 0 ≤ D) (hO : 0 ≤ O) (hβ₀ : 0 < β₀) :
    ∃ l₀ u₀ gain A : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < u₀ ∧ 0 < gain ∧ 0 ≤ A ∧
      ∀ (b : Box) (a H : SideLength) (T : Temperature)
        (_hSectors : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T)
        {m : ℕ} [NeZero m] {r K u ε : ℝ},
        H.val = 24 * K → 0 < u → u ≤ u₀ → u ≤ (l₀ / 2) ^ 2 → u / 2 ≤ l₀ / 4 → u ≤ a.val →
        β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient → u * K ^ 2 = 1 → 1 ≤ K → K ^ 2 ≤ T.val⁻¹ → 4 * K < b.side.val →
        0 < r → r ≤ K → K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 2 * K →
        0 ≤ ε → ε ≤ gain → ∀ μ : ℝ, μ ≤ M / K ^ 2 →
        ∀ {ι : Type*} [Fintype ι] (z : ι → Torus b.side), SparseTorusGrowth b.side z r K growth ν →
        ∀ overlap : ℕ, growth * ENNReal.ofReal ((torusMeshWidth b.side m / r) ^ ν) ≤ (overlap : ℝ≥0∞) →
        (overlap : ℝ) ≤ O * (K / r) ^ ν → T.val * Real.exp (-1) ≤ (Fintype.card ι : ℝ) * r →
        (∀ j : Fin (b.particles + 1), canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
        let f (x : Torus b.side) := (ε / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
        hardSphereColdNativeAuxiliaryDefectBound b a H T m f μ u K l₀ D →
        T.val * Real.log (staticFieldMaxSectorRatio b (.hardSphere a) T f 1 μ) ≤
          ε / r ^ 2 * (4 * A * (Fintype.card ι : ℝ) * r ^ 3) := by
  obtain ⟨l₀, D', u₀, hl₀, hl₀', hD', hu₀, hCoarse⟩ :=
    exists_staticFieldCutOneBodyDensity_attractive_hardSphere_coarse_le_of_auxiliaryDefect hβ₀ hD
  obtain ⟨gain, hGain, A, hA, hPressure⟩ :=
    exists_hardSphereColdStaticFieldMaxSectorRatio_sparseEnvelope_log_le hGrowth hν hM hD' hO
  refine ⟨l₀, u₀, gain, A, hl₀, hl₀', hu₀, hGain, hA, ?_⟩
  intro b a H T hSectors m _ r K u ε hH hu huSmall huL huL' ha hβ hScale hK hLong hSide hr hrK
    hWidth hWidth' hε hεGain μ hμ ι _ z hList overlap hOverlap hOverlap' hTemp hSupport f hAux
  let v := Interaction.hardSphere a
  have hZ : 0 < interactionPartitionFunction b v T := by
    have hSame : b.withParticles b.particles = b := by cases b; rfl
    simpa only [hSame] using hSectors b.particles le_rfl
  have hScale' : u * K ^ 3 = K := by
    rw [pow_succ, ← mul_assoc, hScale, one_mul]
  have hCont : Continuous (sparseTorusEnvelopeReal b.side r z) := by
    unfold sparseTorusEnvelopeReal
    apply continuous_finsetSum _
    intro i _
    simp_rw [torusDistance_comm b.side (z i)]
    exact Real.continuous_exp.comp ((continuous_torusDistance_right b.side (z i)).neg.div_const r)
  have hf : Continuous f := hCont.const_mul _
  have hf₀ (x : Torus b.side) : 0 ≤ f x :=
    mul_nonneg (div_nonneg hε (sq_nonneg _)) (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).1
  have hfC (x : Torus b.side) : f x ≤ (ε / r ^ 2) * (Fintype.card ι : ℝ) :=
    mul_le_mul_of_nonneg_left (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).2 (div_nonneg hε (sq_nonneg _))
  have hWidth'' : torusMeshWidth b.side m ≤ 4 * K := hWidth'.trans (by linarith only [hK])
  have h := hCoarse b a H T hf.measurable (Eventually.of_forall fun _ ↦ hf.continuousAt) hf₀ hfC μ hZ
    (fun j _ ↦ hSupport j) (m := m) hH hu huSmall huL huL' ha hβ hK hWidth hWidth' hScale' hAux
  exact hPressure b a T hSectors hK hLong hSide hr hrK hWidth hWidth'' hu hScale hε hεGain μ hμ z hList
    overlap hOverlap hOverlap' hTemp hSupport (fun j cells _ ↦ h j cells)

end
end BoseEinstein
