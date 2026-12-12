import BoseEinstein.ColdSparsePressureGeometry
import BoseEinstein.SparseFieldColdPressureAllRegimes

/-! # Attractive pressure on the native cold witness sets -/

namespace BoseEinstein

open MeasureTheory GoodSiteWitness OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- The coarse-cell occupation estimate for the same tilted canonical sectors
that define the attractive pressure. -/
def ColdSparseCoarseOccupancy (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (μ u D : ℝ) (m count : ℕ) : Prop :=
  let q := staticFieldSectorWeight b v T f 1 μ
  let E := staticFieldSectorExcess b v T f 1 μ
  ∀ (j : Fin (b.particles + 1)) (s : Finset (Fin 3 → Fin m)), s.card ≤ count →
    (∑ c ∈ s, ∫⁻ y in torusMeshCell b.side c,
      ENNReal.ofReal (q j) * canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f 1 y) ≤
      (s.card : ℝ≥0∞) * ENNReal.ofReal (D * torusMeshWidth b.side m ^ 3) +
        ENNReal.ofReal (D * (q j * E j / u))

private theorem staticFieldMaxSectorRatio_zeroField (b : Box) (v : Interaction)
    (T : Temperature) (μ : ℝ) (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : ∀ j : Fin (b.particles + 1),
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) v T) :
    staticFieldMaxSectorRatio b v T (fun _ ↦ 0) 1 μ = 1 := by
  have h := staticFieldMaxSectorRatio_zero b v T (f := fun _ ↦ 0)
    measurable_const (C := 0) (by simp) μ hZ hSupport
  rw [← h]
  unfold staticFieldMaxSectorRatio
  congr 1
  funext j
  simp [staticFieldSectorRatio, canonicalStaticFieldLoopMeasure, canonicalStaticFieldOccupation,
    staticFieldHalfOccupation]

set_option maxHeartbeats 2400000 in
/-- On any native balanced witness, coarse-cell occupation on one healing-scale
mesh suffices for the enlarged-field pressure. The gain and mass constant
are uniform in the fine mesh and the box. -/
theorem exists_coldNativeUpperSparsePressureBound_of_coarse {ζ M D : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ∃ gain > (0 : ℝ), ∃ massDensity ≥ (0 : ℝ),
      ∀ (b : Box) (v : Interaction) (T : Temperature) {K u μ : ℝ},
      1 ≤ K → 1 ≤ T.val⁻¹ → 4 * K < b.side.val →
      0 < u → u * K ^ 2 = 1 → 0 ≤ μ → μ * K ^ 2 ≤ M →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T) →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) v T) →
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
        ColdSparseCoarseOccupancy b v T
          (fun x ↦ (gain / r ^ 2) *
            sparseTorusEnvelopeReal b.side r (fun i : S ↦ torusMeshCenter b.side i.val) x)
          μ u D coarse S.card) →
      coldNativeUpperSparsePressureBound b v T S gain μ massDensity := by
  obtain ⟨gain, hGain, A, hA, hPressure⟩ :=
    exists_coldStaticFieldMaxSectorRatio_sparseEnvelope_log_le_allRegimes
      (growth := 108) (by norm_num) hζ₁ hM hD
      (O := 108 * (2 : ℝ) ^ ζ + 1) (by positivity)
  let massDensity := 4 * A * (Real.pi / 2) ^ 3
  refine ⟨gain, hGain, massDensity, by positivity, ?_⟩
  intro b v T K u μ hK hβ hSide hu huK hμ hμK hSectors hSupport m n N hm hMesh V hV hValid
    S R r hR hrK hCoarse
  let z (i : S) := torusMeshCenter b.side i.val
  let f (x : Torus b.side) := (gain / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
  change T.val * Real.log (staticFieldMaxSectorRatio b v T f 1 μ) ≤
    gain / r ^ 2 * (massDensity * ((S.card : ℝ) * R ^ 3))
  by_cases hS : S.Nonempty
  · have hπ : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hr₁ : 1 ≤ r := one_le_mul_of_one_le_of_one_le hπ hR
    have hr : 0 < r := zero_lt_one.trans_le hr₁
    obtain ⟨coarse, hCoarse₀, hLo, hHi, hOcc⟩ := hCoarse hS
    let : NeZero coarse := ⟨hCoarse₀.ne'⟩
    obtain ⟨overlap, hOverlap, hOverlap'⟩ :=
      exists_coldSparsePressureOverlap b.side coarse hr hrK hζ hLo hHi
    have hT : T.val ≤ 1 := by
      have h := (le_div_iff₀ T.property).1 (by simpa [one_div] using hβ : 1 ≤ 1 / T.val)
      simpa only [one_mul] using h
    have hCard : 1 ≤ (Fintype.card S : ℝ) := by
      exact_mod_cast (Fintype.card_coe S).symm ▸ Finset.one_le_card.mpr hS
    have hTemp : T.val * Real.exp (-1) ≤ (Fintype.card S : ℝ) * r := calc
      _ ≤ T.val := mul_le_of_le_one_right T.property.le (Real.exp_le_one_iff.mpr (by norm_num))
      _ ≤ 1 := hT
      _ ≤ _ := one_le_mul_of_one_le_of_one_le hCard hr₁
    have hGrowth : SparseTorusGrowth b.side z r K 108 ζ :=
      sparseTorusGrowth_subperiodWitnessSites_wide b.side hm hMesh hζ hζ₁.le V hV hValid
    have hPhysical := hPressure b v T hSectors hK hβ hSide hr hrK hLo
      (by linarith only [hHi, hK]) hu huK hGain.le le_rfl μ hμ hμK z hGrowth
      overlap hOverlap hOverlap' hTemp hSupport
      (by simpa only [ColdSparseCoarseOccupancy, Fintype.card_coe] using hOcc)
    have hScale : 4 * A * (Fintype.card S : ℝ) * r ^ 3 =
        massDensity * ((S.card : ℝ) * R ^ 3) := by
      rw [Fintype.card_coe]
      dsimp only [massDensity, r]
      ring
    rw [← hScale]
    exact hPhysical
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    let : IsEmpty S := ⟨fun x ↦ hS ⟨x.val, x.property⟩⟩
    have hf : f = fun _ ↦ 0 := by
      funext x
      simp [f, sparseTorusEnvelopeReal]
    have hZ : 0 < interactionPartitionFunction b v T := by
      have hSame : b.withParticles b.particles = b := by cases b; rfl
      simpa only [hSame] using hSectors b.particles le_rfl
    rw [hf, staticFieldMaxSectorRatio_zeroField b v T μ hZ hSupport, Real.log_one, hemp]
    simp

end
end BoseEinstein
