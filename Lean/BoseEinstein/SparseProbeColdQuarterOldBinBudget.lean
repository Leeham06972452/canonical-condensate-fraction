import BoseEinstein.SparseProbeColdQuarterBinClock
import BoseEinstein.SparseProbeColdQuarterBinReference
import BoseEinstein.SparseProbeBoundedQuarterBathCaps
import BoseEinstein.SparseProbeOrientedReferenceBathBudget

/-! A cubic contact bound on the actual old cold bath with the common reference. -/

namespace BoseEinstein

open Set MeasureTheory ProbabilityTheory GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 3000000 in
/-- At a fixed quarter offset and relative anchor cell, the common
Gaussian reference sees at most cubic microscopic contact from the
same cold subperiod bath, after summing all old physical labels. -/
theorem exists_sparseProbeColdQuarter_oldBinBudget {Mμ R₀ : ℝ} (hMμ : 0 ≤ Mμ) (hR₀ : 0 ≤ R₀) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {I : Type*} [Fintype I] (full : Box) (a : BoundedRepulsion) (T : Temperature)
      {n m : ℕ} (hm : m + 1 ≤ full.particles) (S : Finset (Child n)) {ε μ A l t u H R : ℝ},
      0 ≤ ε → μ ≤ Mμ → 0 ≤ A → 1 ≤ T.val⁻¹ → 2 ≤ full.side.val ^ 2 →
      ∀ (hl : 0 < l) (ht : 0 < t), l + t = T.val⁻¹ / 2 →
      0 < u → u ≤ 1 / 2 → 8 * u ^ 2 ≤ t → 1 ≤ H → 0 ≤ R → R ≤ u * R₀ →
      ∀ (origin : I → Point) (x : I → Torus full.side) (cell : SparseProbeAnchorOffset H),
      BoundedQuarterWideDensityCaps full a T S ε μ (6 * H)
        (fun i ↦ localTorusPositionProject full.side (origin i)) A →
      (∀ i k, dist (localTorusPositionProject full.side (origin i) k) (x i k) ≤ 3 * H / 2) →
      ∀ (side : Fin 2) (j : Fin (sparseProbeWarmBathEvenMesh u t)),
    let b := full.withParticles (m + 1)
    let v := Interaction.bounded a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ ⟨m + 1, by omega⟩)
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    let N := sparseProbeWarmBathEvenMesh u t
    let s := sparseProbePhaseMeshTime N j.castSucc
    let e := sparseProbePhaseMeshTime N j.succ
    let ρ (i : I) := (sparseProbeColdQuarterBinReference b.side t s e (origin i) cell (x i)).law b.side
    q * ((Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      ∫⁻ p, (∑ r : Fin b.particles, ∑ i : I,
        ∫⁻ γ, (sparseProbeBinContact b.side R).indicator 1
          (γ, sparseProbeColdBathTrim b.side j (onePathAt r (sparseProbeQuarterSubperiodIncomingPath b t side p))) ∂ρ i)
        ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤
      ENNReal.ofReal (u ^ 3) * (((Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A)) * K) := by
  obtain ⟨C, hC, hBath⟩ := exists_sparseProbeBoundedQuarterBath_le_uniform_of_wideDensityCaps
    (b₀ := 1) (by norm_num) hMμ
  obtain ⟨K, hK, hRef⟩ := exists_sparseProbe_sum_orientedReferenceBinBathContact_le hR₀ (Γ := 3) (by norm_num)
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, ?_⟩
  intro I _ full a T n m hm S ε μ A l t u H R hε hμ hA hβ hSide hl ht hClock hu hu₁ hMesh hH hR hRadius
    origin x cell hWide hx side j b v w q Z c N s e ρ
  let a₀ := suffixTime (subperiodCutTime l t hl ht) s
  let d := sparseProbePhaseMeshBathSuffix j
  let τ := sparseProbeBathBinDuration T a₀ d
  have hS : (s : ℝ) < 1 := by
    change (j.val : ℝ) / (N : ℝ) < 1
    exact (div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt))).mpr (by exact_mod_cast j.isLt)
  have ha₀ := sparseProbeColdQuarterBathWindow_start_lt_one hl ht s hS
  have hd := sparseProbeColdQuarterBinMesh_suffix_pos j
  have hGeo := sparseProbeColdQuarterBinMesh_geometry hu hMesh j
  have hTime : τ ≤ u ^ 2 := by
    change sparseProbeBathBinDuration T _ _ ≤ _
    rw [sparseProbeColdQuarterBinMesh_duration T hl ht hClock j]
    have h := hGeo.2.2.2
    change t * ((e : ℝ) - (s : ℝ)) ≤ _ at h
    rw [sparseProbeColdQuarterBinMesh_width j, mul_one_div] at h
    exact h
  have hSmall : τ ≤ 1 / 4 := hTime.trans (by nlinarith only [hu.le, hu₁, mul_nonneg hu.le (sub_nonneg.mpr hu₁)])
  obtain ⟨buffer, _, _, hDom, hCap⟩ := hBath full a T hm S hε hμ hA hβ (by simpa only [mul_one] using hSide)
    (fun i ↦ localTorusPositionProject full.side (origin i)) hWide (side = 1) a₀ d ha₀ hd hSmall
  let qPrev := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μ ⟨m, by omega⟩)
  let D := sparseProbeSmoothedBathDensity b v T w buffer q qPrev
  let bath := sparseProbeBathIntensity b v T w q (side = 1) a₀ d
  let Rf (i : I) := sparseProbeColdQuarterBinReference b.side t s e (origin i) cell (x i)
  let r₀ := sparseProbeColdQuarterBinReference b.side t s e (0 : Point) cell (0 : Torus b.side)
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hwAbs (y : Torus full.side) : |w y| ≤ ε / (torusMeshWidth full.side n) ^ 2 := by
    rw [abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε y)]
    exact sparseProbeQuarterField_le full.side S hε y
  have hD : Measurable D := measurable_sparseProbeSmoothedBathDensity b v T hw buffer q qPrev
  have : SFinite ((volume : Measure (Torus b.side)).withDensity D) := Measure.withDensity.instSFinite
  have hNear (i : I) : torusDistance b.side (localTorusPositionProject b.side (origin i))
      (localTorusPositionProject b.side (Rf i).center) ≤ 6 * H :=
    sparseProbeColdQuarterBinReference_near b.side t s e hH (origin i) cell (x i) (hx i)
  have hMic := sparseProbeColdQuarterBinReference_microscopic b.side ht.le hu.le s e (sparseProbePhaseMeshTime_le j)
    hGeo.2.2.2 0 cell 0
  have hK' := hRef b.side hu hR hRadius hTime (fun i ↦ (Rf i).center) r₀.startVariance r₀.incrementVariance r₀.bridgeScale
    hMic.1 hMic.2 r₀.reverse bath hD ((Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A)) C
    (hCap (fun i ↦ localTorusPositionProject b.side (Rf i).center) hNear) hDom
  let test (γ η : ConfigurationPath 1 b.side) : ℝ≥0∞ := (sparseProbeBinContact b.side R).indicator 1 (γ, η)
  let F (η : ConfigurationPath 1 b.side) := ∑ i : I, ∫⁻ γ, test γ η ∂ρ i
  have hTest : Measurable (fun p : ConfigurationPath 1 b.side × ConfigurationPath 1 b.side ↦ test p.1 p.2) :=
    measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)
  have hρ (i : I) : SFinite (ρ i) := by
    let ref := Rf i
    let read := sparseProbeOrientBin b.side ref.reverse ∘ sparseProbeReadBinRecord b.side
    have hM : Measurable read := (measurable_sparseProbeOrientBin _ _).comp (measurable_sparseProbeReadBinRecord _)
    change SFinite ((sparseProbeReferenceBinRecord ref.center ref.startVariance ref.incrementVariance ref.bridgeScale).map read)
    rw [← map_sparseProbeReferenceRecordFromNoise, Measure.map_map hM (measurable_sparseProbeReferenceRecordFromNoise _ _ _ _)]
    infer_instance
  have hF : Measurable F := by
    apply Finset.measurable_fun_sum
    intro i _
    let _ := hρ i
    exact hTest.lintegral_prod_left'
  have hRead := lintegral_sparseProbeColdQuarterBathWindow_eq_intensity b v T
    (boundedPartitionFunction_pos b a T) hl ht hClock hw hwAbs side s d hF
  have hTrim (η : ConfigurationPath 1 b.side) : sparseProbeColdQuarterBathWindow b.side s d η =
      sparseProbeColdBathTrim b.side j η := sparseProbeColdQuarterBathWindow_mesh b.side j η
  simp_rw [hTrim] at hRead
  change q * ((Z⁻¹ * c ^ 2) * ∑ τ, ∑ σ, ∫⁻ p, (∑ r, F
    (sparseProbeColdBathTrim b.side j (onePathAt r (sparseProbeQuarterSubperiodIncomingPath b t side p))))
      ∂staticProbeSubperiodLiftedBranch b v l ht τ σ w) ≤ _
  rw [hRead, lintegral_sparseProbeBathIntensity b v T w 1 (side = 1) a₀ d hF, one_mul,
    ← lintegral_sparseProbeBathIntensity b v T w q (side = 1) a₀ d hF]
  change (∫⁻ η, F η ∂bath) ≤ _
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T (boundedPartitionFunction_pos b a T)
  let _ : IsProbabilityMeasure (canonicalStaticFieldTiltedLaw b v T w (-1)) :=
    isProbabilityMeasure_staticFieldTiltedLaw _ (measurable_canonicalStaticFieldOccupation b T hw)
      (abs_canonicalStaticFieldOccupation_le b T hwAbs) _
  have hBathSF : SFinite bath := by unfold bath sparseProbeBathIntensity; infer_instance
  have hEq : (∫⁻ η, F η ∂bath) = ∑ i, sparseProbeBinContactExpectation b.side R (ρ i) bath := by
    unfold F sparseProbeBinContactExpectation
    have hMeas (i : I) : Measurable (fun η ↦ ∫⁻ γ, test γ η ∂ρ i) := by
      let _ := hρ i
      exact hTest.lintegral_prod_left'
    rw [lintegral_finsetSum _ (fun i _ ↦ hMeas i)]
    apply Finset.sum_congr rfl
    intro i _
    let _ := hρ i
    exact (lintegral_lintegral_swap hTest.aemeasurable).symm
  rw [hEq]
  refine hK'.trans_eq ?_
  ac_rfl

end
end BoseEinstein
