import BoseEinstein.ColdNativePressureFromCoarse
import BoseEinstein.SparseFieldHardSphereColdNativeAuxiliaryPressure

/-! # Native hard-sphere auxiliary defects and attractive pressure -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteWitness OAI.HardSphere
open scoped ENNReal

open private continuous_sparseTorusEnvelopeReal_cold from BoseEinstein.SparseFieldBoundedColdUniformSmoothing
open private sparseTorusEnvelopeReal_mem_Icc from BoseEinstein.SparseThinPressureMesh

noncomputable section

/-- The auxiliary torus containing one buffered healing-scale exchange chart. -/
def coldExchangeAuxiliarySide (K : ℝ) (hK : 0 < K) : SideLength :=
  ⟨24 * K, mul_pos (by norm_num) hK⟩

set_option maxHeartbeats 2600000 in
/-- The hard-sphere auxiliary defect and plateau identity give the exact
native witness pressure with either cold healing clock. The auxiliary
defect uses the inverse temperature of the physical exchange normalization. -/
theorem exists_coldNativeHardSphereUpperSparsePressureBound_of_auxiliary
    {ζ M D β₀ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hβ₀ : 0 < β₀) :
    ∃ l₀ u₀ gain mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < u₀ ∧ 0 < gain ∧ 0 ≤ mass ∧
      ∀ (b : Box) (a : SideLength) (T : Temperature) {K μ : ℝ} (hK : 1 ≤ K),
      let H := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
      let u := a.val
      u ≤ u₀ → u ≤ (l₀ / 2) ^ 2 → u / 2 ≤ l₀ / 4 →
      1 ≤ T.val⁻¹ → β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient → 4 * K < b.side.val →
      u * K ^ 2 = 1 → 0 ≤ μ → μ * K ^ 2 ≤ M →
      (∀ j ≤ b.particles,
        0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T) →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      ∀ {m n N : ℕ} (_hm : 0 < m) (_hMesh : m = n * N)
        (V : Finset GoodSiteWitness.Position),
      BalancedPeriodicSites n N (4 * K / torusMeshWidth b.side m) ζ V →
      ∀ hValid : ∀ w ∈ V, ∀ j, w j < m,
      let S := subperiodWitnessSites V hValid
      let R := torusMeshWidth b.side m
      let r := (Real.pi / 2) * R
      1 ≤ R → r ≤ K →
      (∀ (_ : S.Nonempty), ∃ coarse : ℕ, 0 < coarse ∧
        K ≤ torusMeshWidth b.side coarse ∧ torusMeshWidth b.side coarse ≤ 2 * K ∧
        hardSphereColdNativeAuxiliaryDefectBound b a H T coarse
          (fun x ↦ (gain / r ^ 2) *
            sparseTorusEnvelopeReal b.side r (fun i : S ↦ torusMeshCenter b.side i.val) x)
          μ u K l₀ D) →
      coldNativeUpperSparsePressureBound b (.hardSphere a) T S gain μ mass := by
  obtain ⟨l₀, C, u₀, hl₀, hl₁, hC, hu₀, hCount⟩ :=
    exists_staticFieldCutOneBodyDensity_attractive_hardSphere_coarse_le_of_auxiliaryDefect hβ₀ hD
  obtain ⟨gain, hGain, mass, hMass, hPressure⟩ :=
    exists_coldNativeUpperSparsePressureBound_of_coarse hζ hζ₁ hM hC
  refine ⟨l₀, u₀, gain, mass, hl₀, hl₁, hu₀, hGain, hMass, ?_⟩
  intro b a T K μ hK H u huSmall huMesh huRange hβ hβNative hSide huK hμ hμK hSectors hSupport
    m n N hm hMesh V hV hValid S R r hR hrK hAux
  refine hPressure b (.hardSphere a) T hK hβ hSide a.property huK hμ hμK hSectors hSupport
    hm hMesh V hV hValid hR hrK ?_
  intro hS
  obtain ⟨coarse, hCoarse, hLo, hHi, hAux⟩ := hAux hS
  refine ⟨coarse, hCoarse, hLo, hHi, ?_⟩
  let : NeZero coarse := ⟨hCoarse.ne'⟩
  let z (i : S) := torusMeshCenter b.side i.val
  let f (x : Torus b.side) := (gain / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
  have hr : 0 < r := mul_pos (by positivity) (zero_lt_one.trans_le hR)
  have hf : Continuous f := (continuous_sparseTorusEnvelopeReal_cold b.side r z).const_mul _
  have hg : 0 ≤ gain / r ^ 2 := div_nonneg hGain.le (sq_nonneg _)
  have hf₀ (x : Torus b.side) : 0 ≤ f x :=
    mul_nonneg hg (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).1
  have hfC (x : Torus b.side) : f x ≤ (gain / r ^ 2) * (Fintype.card S : ℝ) :=
    mul_le_mul_of_nonneg_left (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).2 hg
  have hZ : 0 < interactionPartitionFunction b (.hardSphere a) T := by
    have hSame : b.withParticles b.particles = b := by cases b; rfl
    simpa only [hSame] using hSectors b.particles le_rfl
  have huScale : u * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, huK, one_mul]
  intro j cells _
  exact hCount b a H T hf.measurable (Filter.Eventually.of_forall fun _ ↦ hf.continuousAt) hf₀ hfC
    μ hZ (fun j _ ↦ hSupport j) rfl a.property huSmall huMesh huRange le_rfl
    hβNative hK hLo hHi huScale hAux j cells

end
end BoseEinstein
