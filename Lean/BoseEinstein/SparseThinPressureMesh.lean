import BoseEinstein.SparseThinPressure
import BoseEinstein.SparseFieldTorusGrowthMesh
import BoseEinstein.SparseFieldSmoothingScale

/-! Integration of the physical sparse envelope over translated mesh probes. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.GaussianPacking
open scoped Classical ENNReal

open private latticeShift latticeWeight sparseTorusEnvelope_le_weighted_count
  katoCubeCount_sparseTorusSiteLift_le from BoseEinstein.SparseSiteTorusEnvelope
open private katoCubeIndicator_add from BoseEinstein.LongProbeBridgeKatoSparse
open private sparseField_torusDistance_add_right from BoseEinstein.SparseFieldTorusGrowthMesh

noncomputable section

private theorem sparseTorusEnvelope_le_tsum_shiftedProbe {I : Type*} [Fintype I]
    (L : SideLength) {r : ℝ} (hr : 0 < r) (hSide : 2 * r < L.val) (z : I → Torus L) (x : Torus L) :
    sparseTorusEnvelope L r z x ≤
      ∑' k, latticeWeight k * ∑ i, {y | torusDistance L (z i + localTorusPositionProject L
        (latticeShift r k)) y ≤ 2 * r}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
  let p := localTorusPositionLift L x
  have hx : localTorusPositionProject L p = x := localTorusPositionProject_lift L x
  refine (hx ▸ sparseTorusEnvelope_le_weighted_count L hr z p).trans (ENNReal.tsum_le_tsum fun k ↦ ?_)
  apply mul_le_mul_of_nonneg_left _ zero_le
  let d := latticeShift r k
  have hTranslate : katoCubeCount (fun i ↦ sparseTorusSiteLift L z i + d) r p =
      katoCubeCount (sparseTorusSiteLift L z) r (p - d) := by
    simp only [katoCubeCount, katoCubeIndicator_add]
  rw [hTranslate]
  refine (katoCubeCount_sparseTorusSiteLift_le L z (p - d) hr.le hSide).trans_eq ?_
  rw [localTorusPositionProject_sub, hx]
  have hDist (i : I) : torusDistance L (x - localTorusPositionProject L d) (z i) =
      torusDistance L (z i + localTorusPositionProject L d) x := by
    rw [torusDistance_comm L (z i + localTorusPositionProject L d) x]
    simpa only [sub_add_cancel] using (sparseField_torusDistance_add_right L
      (x - localTorusPositionProject L d) (z i) (localTorusPositionProject L d)).symm
  simp_rw [hDist, indicator_apply, mem_ofPred_eq, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact congrArg (fun a : ℕ ↦ (a : ℝ≥0∞)) (congrArg Finset.card (Finset.filter_congr (fun _ _ ↦ Iff.rfl)))

/-- Summing the exponential envelope costs the finite lattice weight once
each common translate satisfies the same probe-mass bound. -/
theorem lintegral_sparseTorusEnvelope_mul_le_of_probeMass {I : Type*} [Fintype I]
    (L : SideLength) {r : ℝ} (hr : 0 < r) (hSide : 2 * r < L.val) (z : I → Torus L)
    {ρ : Torus L → ℝ≥0∞} (hρ : Measurable ρ) {B : ℝ≥0∞}
    (hProbe : ∀ v : Torus L, (∑ i, ∫⁻ x in {y | torusDistance L (z i + v) y ≤ 2 * r}, ρ x) ≤ B) :
    (∫⁻ x, sparseTorusEnvelope L r z x * ρ x) ≤ sparseTorusEnvelopeWeight * B := by
  let P (v : Torus L) (i : I) := {y | torusDistance L (z i + v) y ≤ 2 * r}
  let V (k : Fin 3 → ℤ) := localTorusPositionProject L (latticeShift r k)
  let F (k : Fin 3 → ℤ) (x : Torus L) := latticeWeight k * ∑ i, (P (V k) i).indicator ρ x
  have hP (v : Torus L) (i : I) : MeasurableSet (P v i) :=
    measurableSet_le (measurable_torusDistance_at L (z i + v)) measurable_const
  have hF (k : Fin 3 → ℤ) : Measurable (F k) :=
    (Finset.measurable_fun_sum _ fun i _ ↦ hρ.indicator (hP (V k) i)).const_mul _
  have hDom (x : Torus L) : sparseTorusEnvelope L r z x * ρ x ≤ ∑' k, F k x := by
    refine (mul_le_mul_of_nonneg_right (sparseTorusEnvelope_le_tsum_shiftedProbe L hr hSide z x) zero_le).trans_eq ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    unfold F
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (P (V k) i).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * ρ x = (P (V k) i).indicator ρ x
    by_cases hx : x ∈ P (V k) i <;> simp [hx]
  refine (lintegral_mono hDom).trans ?_
  rw [lintegral_tsum (fun k ↦ (hF k).aemeasurable), sparseTorusEnvelopeWeight, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k ↦ ?_
  unfold F
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ ↦ hρ.indicator (hP (V k) i)),
    lintegral_finsetSum _ (fun i _ ↦ hρ.indicator (hP (V k) i))]
  simp_rw [lintegral_indicator (hP (V k) _)]
  exact mul_le_mul_of_nonneg_left (hProbe (V k)) zero_le

/-- The weighted envelope convolution obeys the periodic coarse-cell bound
with the same overlap in every translated list of fine probes. -/
theorem exists_lintegral_sparseTorusEnvelope_mul_le_of_smoothing {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (L : SideLength) {m : ℕ} [NeZero m] {t : ℝ},
      0 < t → t ≤ L.val ^ 2 → torusMeshWidth L m / κ ≤ Real.sqrt t →
      Real.sqrt t ≤ κ * torusMeshWidth L m →
      ∀ {I J : Type*} [Fintype I] [Fintype J]
      {r K : ℝ}, 0 < r → 2 * r < L.val → r ≤ torusMeshWidth L m → torusMeshWidth L m ≤ 4 * K →
      ∀ (z : I → Torus L) {C : ℝ≥0∞} {ν : ℝ}, SparseTorusGrowth L z r K C ν →
      ∀ (ρ : Torus L → ℝ≥0∞), Measurable ρ →
      ∀ (density : J → Torus L → ℝ≥0∞), (∀ j, Measurable (density j)) →
      ∀ (overlap : ℕ) (cellVolume base gain : ℝ≥0∞) (energy : J → ℝ≥0∞),
      C * ENNReal.ofReal ((torusMeshWidth L m / r) ^ ν) ≤ (overlap : ℝ≥0∞) →
      (∀ᵐ x ∂volume, ρ x ≤ base + gain * ∑ j, ∫⁻ y, freeTorusHeatKernel L t x y * density j y) →
      (∀ j (s : Finset (Fin 3 → Fin m)), s.card ≤ Fintype.card I →
        (∑ c ∈ s, ∫⁻ y in torusMeshCell L c, density j y) ≤ (s.card : ℝ≥0∞) * cellVolume + energy j) →
      (∫⁻ x, sparseTorusEnvelope L r z x * ρ x) ≤
        sparseTorusEnvelopeWeight * ENNReal.ofReal (32 * Real.pi * r ^ 3) *
          ((Fintype.card I : ℝ≥0∞) * base + gain * ENNReal.ofReal (A / torusMeshWidth L m ^ 3) *
            ∑ j, ((Fintype.card I : ℝ≥0∞) * cellVolume + (overlap : ℝ≥0∞) * energy j)) := by
  obtain ⟨A, hA, hMesh⟩ := exists_sparseField_sum_freeHeat_probeMass_le hκ
  refine ⟨A, hA, ?_⟩
  intro L m _ t ht htL ht₀ ht₁ I J _ _ r K hr hSide hWidth hWidth' z C ν hGrowth ρ hρ density hDensity
    overlap cellVolume base gain energy hOverlap hSmooth hCoarse
  let F (x : Torus L) := base + gain * ∑ j, ∫⁻ y, freeTorusHeatKernel L t x y * density j y
  let ρ' (x : Torus L) := min (ρ x) (F x)
  have hF : Measurable F := (Finset.measurable_fun_sum _ fun j _ ↦
    ((measurable_freeTorusHeatKernel L t).mul ((hDensity j).comp measurable_snd)).lintegral_prod_right').const_mul gain
      |>.const_add base
  have hρ' : Measurable ρ' := hρ.min hF
  have hSame : ρ =ᵐ[(volume : Measure (Torus L))] ρ' := hSmooth.mono fun _ hx ↦ (min_eq_left hx).symm
  have hInt : (∫⁻ x, sparseTorusEnvelope L r z x * ρ x) = ∫⁻ x, sparseTorusEnvelope L r z x * ρ' x :=
    lintegral_congr_ae (hSame.mono fun x hx ↦ congrArg (sparseTorusEnvelope L r z x * ·) hx)
  rw [hInt, mul_assoc sparseTorusEnvelopeWeight]
  apply lintegral_sparseTorusEnvelope_mul_le_of_probeMass L hr hSide z hρ'
  intro v
  choose home hHome using fun i : I ↦ exists_mem_torusMeshCell L (NeZero.pos m) (z i + v)
  let P (i : I) := {x | torusDistance L (z i + v) x ≤ 2 * r}
  have hGeo (i : I) := sparseField_probeBall_geometry (NeZero.pos m) hr.le hWidth (fun j ↦ z j + v) home hHome i
  exact hMesh L ht htL ht₀ ht₁ volume home P (fun i ↦ (hGeo i).1) ρ' density hDensity
    overlap cellVolume _ base gain energy (fun i ↦ (hGeo i).2.1) (fun i ↦ (hGeo i).2.2)
    (fun _ _ _ ↦ min_le_right _ _)
    (sparseField_torusMesh_homeMultiplicity_le_growth (NeZero.pos m) hGrowth hWidth hWidth' v home hHome
      overlap hOverlap) hCoarse

private theorem measurable_sparseTorusEnvelopeReal' {I : Type*} [Fintype I] (L : SideLength) (r : ℝ)
    (z : I → Torus L) : Measurable (sparseTorusEnvelopeReal L r z) :=
  Finset.measurable_fun_sum _ (fun i _ ↦ ((measurable_torusDistance_at L (z i)).neg.div_const r).exp)

private theorem sparseTorusEnvelopeReal_mem_Icc {I : Type*} [Fintype I]
    (L : SideLength) {r : ℝ} (hr : 0 < r) (z : I → Torus L) (x : Torus L) :
    sparseTorusEnvelopeReal L r z x ∈ Icc 0 (Fintype.card I : ℝ) := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _, ?_⟩
  calc
    _ ≤ ∑ _i : I, (1 : ℝ) := Finset.sum_le_sum (fun _ _ ↦ Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hr.le))
    _ = _ := by simp

private theorem measurable_canonicalStaticFieldCutOneBodyDensity' (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f) (s : ℝ) :
    Measurable (canonicalStaticFieldCutOneBodyDensity b v T f s) :=
  Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity b v T hf s).comp
      (splitRootConfiguration b i).symm.measurable).lintegral_prod_right'

/-- In the actual canonical sector the field work is bounded by the integrated
weighted cut density, with strength `ε/r²` and the exact sector weight. -/
theorem staticFieldWeightedWork_le_of_envelopeIntegral {I : Type*} [Fintype I] (b : Box)
    (v : Interaction) (T : Temperature) (z : I → Torus b.side) (μ : ℝ)
    (hZ : 0 < interactionPartitionFunction b v T) (j : Fin (b.particles + 1))
    {r ε B : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hB : 0 ≤ B) :
    let a := ε / r ^ 2
    let f (x : Torus b.side) := a * sparseTorusEnvelopeReal b.side r z x
    let q := staticFieldSectorWeight b v T f 1 μ j
    let D := canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f 1
    (∫⁻ x, sparseTorusEnvelope b.side r z x * (ENNReal.ofReal q * D x)) ≤ ENNReal.ofReal B →
    q * canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f 1 ≤ a * B := by
  intro a f q D hMass
  let F := sparseTorusEnvelopeReal b.side r z
  have ha : 0 ≤ a := div_nonneg hε (sq_nonneg r)
  have hF := measurable_sparseTorusEnvelopeReal' b.side r z
  have hf : Measurable f := hF.const_mul a
  have hfB (x : Torus b.side) : |f x| ≤ a * (Fintype.card I : ℝ) := by
    have hx := sparseTorusEnvelopeReal_mem_Icc b.side hr z x
    change |a * F x| ≤ _
    rw [abs_of_nonneg (mul_nonneg ha hx.1)]
    exact mul_le_mul_of_nonneg_left hx.2 ha
  have hq : 0 ≤ q := (staticFieldSectorWeight_nonneg_le_one b v T hf hfB 1 μ j hZ).1
  by_cases hZj : 0 < interactionPartitionFunction (b.withParticles j) v T
  swap
  · have hqZero : q = 0 := by
      unfold q staticFieldSectorWeight
      rw [staticFieldSectorRatio_eq_zero_of_partition_nonpos b v T f 1 μ j (le_of_not_gt hZj), zero_div]
    rw [hqZero, zero_mul]
    exact mul_nonneg ha hB
  have hD : Measurable D := measurable_canonicalStaticFieldCutOneBodyDensity' (b.withParticles j) v T hf 1
  have hRead := canonicalStaticFieldTiltedOccupation_eq_density (b.withParticles j) v T hf hfB hZj 1
  change canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f 1 = ∫ x, f x * (D x).toReal at hRead
  rw [hRead]
  change q * (∫ x, a * F x * (D x).toReal) ≤ _
  simp_rw [mul_assoc, integral_const_mul]
  rw [mul_left_comm q a]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [← integral_const_mul]
  have hP : Measurable (fun x ↦ q * (F x * (D x).toReal)) := (hF.mul hD.ennreal_toReal).const_mul q
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun x ↦
    mul_nonneg hq (mul_nonneg (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).1 ENNReal.toReal_nonneg)))
    hP.aestronglyMeasurable, ← ENNReal.toReal_ofReal hB]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  refine (lintegral_mono (fun x ↦ ?_)).trans hMass
  rw [ENNReal.ofReal_mul hq, ENNReal.ofReal_mul (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).1,
    ← sparseTorusEnvelope_eq_ofReal, mul_left_comm]
  gcongr
  exact ENNReal.ofReal_toReal_le

/-- The Step 3 pressure cap on the actual periodic mesh. The two inputs
are the physical cut-density smoothing bound and the coarse cell mass bound. -/
theorem exists_staticFieldMaxSectorRatio_sparseEnvelope_log_le {κ B G D O : ℝ}
    (hκ : 1 ≤ κ) (hB : 0 ≤ B) (hG : 0 ≤ G) (hD : 0 ≤ D) (hO : 0 ≤ O) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : Box) (v : Interaction) (T : Temperature)
      (_hZ : 0 < interactionPartitionFunction b v T) {m : ℕ} [NeZero m] {t r K u ν ε : ℝ},
      0 < t → t ≤ b.side.val ^ 2 → torusMeshWidth b.side m / κ ≤ Real.sqrt t →
      Real.sqrt t ≤ κ * torusMeshWidth b.side m → 0 < r → r ≤ K →
      K ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ 4 * K →
      2 * r < b.side.val → 0 < u → u * K ^ 2 = 1 → ν ≤ 1 → 0 ≤ ε →
      ∀ {I : Type*} [Fintype I] (z : I → Torus b.side) {C : ℝ≥0∞},
      SparseTorusGrowth b.side z r K C ν →
      ∀ overlap : ℕ, C * ENNReal.ofReal ((torusMeshWidth b.side m / r) ^ ν) ≤ (overlap : ℝ≥0∞) →
      (overlap : ℝ) ≤ O * (K / r) ^ ν → T.val * Real.exp (-1) ≤ (Fintype.card I : ℝ) * r →
      A * ε * (r / K) ^ (1 - ν) ≤ 1 / 2 → ∀ μ : ℝ,
      (∀ j : Fin (b.particles + 1), 0 < interactionPartitionFunction (b.withParticles j) v T →
        canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤ canonicalFreeEnergy (b.withParticles j) v T) →
      let f (x : Torus b.side) := (ε / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
      let q := staticFieldSectorWeight b v T f 1 μ
      let E := staticFieldSectorExcess b v T f 1 μ
      let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
        canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f 1 x
      (∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
        ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
          ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side t x y * ρ (bath k) y) →
      (∀ (j : Fin (b.particles + 1)) (s : Finset (Fin 3 → Fin m)), s.card ≤ Fintype.card I →
        (∑ c ∈ s, ∫⁻ y in torusMeshCell b.side c, ρ j y) ≤
          (s.card : ℝ≥0∞) * ENNReal.ofReal (D * torusMeshWidth b.side m ^ 3) +
            ENNReal.ofReal (D * (q j * E j / u))) →
      T.val * Real.log (staticFieldMaxSectorRatio b v T f 1 μ) ≤
        ε / r ^ 2 * (4 * A * (Fintype.card I : ℝ) * r ^ 3) := by
  obtain ⟨H, hH, hMesh⟩ := exists_lintegral_sparseTorusEnvelope_mul_le_of_smoothing hκ
  let W := sparseTorusEnvelopeWeight.toReal * (32 * Real.pi)
  let A := W * (B + 2 * G * H * D + 2 * G * H * D * O)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro b v T hZ m _ t r K u ν ε ht htL htLo htHi hr hrK hKwidth hWidth hSide hu huK hν hε I _ z C
    hGrowth overlap hOverlap hOverlap' hTemp hSmall μ hSupport f q E ρ hSmooth hCoarse
  let d := torusMeshWidth b.side m
  let n : ℝ := Fintype.card I
  let a := ε / r ^ 2
  let κ' := (r / K) ^ (1 - ν)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have ha : 0 ≤ a := div_nonneg hε (sq_nonneg _)
  have hK : 0 < K := hr.trans_le hrK
  have hd : 0 < d := hK.trans_le hKwidth
  have hf : Measurable f := (measurable_sparseTorusEnvelopeReal' b.side r z).const_mul a
  have hf₀ (x : Torus b.side) : 0 ≤ f x := mul_nonneg ha (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).1
  have hfB (x : Torus b.side) : |f x| ≤ a * n := by
    rw [abs_of_nonneg (hf₀ x)]
    exact mul_le_mul_of_nonneg_left (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).2 ha
  have hρ (j : Fin (b.particles + 1)) : Measurable (ρ j) :=
    (measurable_canonicalStaticFieldCutOneBodyDensity' (b.withParticles j) v T hf 1).const_mul _
  refine staticFieldMaxSectorRatio_attractive_log_le_of_smoothing b v T hf hfB hf₀ (by norm_num) μ hZ hr hrK hν
    (by dsimp [A]; positivity) hε hTemp hSmall hSupport ?_
  intro e he j
  have he₀ : 0 ≤ e := by
    let j₀ := Fin.last b.particles
    exact (mul_nonneg (staticFieldSectorWeight_nonneg_le_one b v T hf hfB 1 μ j₀ hZ).1
      (staticFieldSectorExcess_nonneg b v T hf hfB 1 μ j₀ hZ (hSupport j₀ hZ))).trans (he j₀)
  obtain ⟨bath, hBath⟩ := hSmooth j
  let x₀ := n * r
  let x₁ := κ' * e
  let U := D * d ^ 3
  let V := D * (e / u)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hM := hMesh b.side ht htL htLo htHi hr hSide (hrK.trans hKwidth) hWidth z hGrowth (ρ j) (hρ j)
    (fun k : Fin 2 ↦ ρ (bath k)) (fun k ↦ hρ (bath k)) overlap (ENNReal.ofReal U)
    (ENNReal.ofReal B) (ENNReal.ofReal G) (fun _ ↦ ENNReal.ofReal V) hOverlap hBath (by
      intro k s hs
      refine (hCoarse (bath k) s hs).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (he (bath k)) hu.le) hD)
  let p : ℝ := overlap
  let raw := W * r ^ 3 * (n * B + G * (H / d ^ 3) * (2 * (n * U + p * V)))
  have hRaw : (∫⁻ x, sparseTorusEnvelope b.side r z x * ρ j x) ≤ ENNReal.ofReal raw := by
    refine hM.trans_eq ?_
    let Q := n * U + p * V
    let R := n * B + (G * (H / d ^ 3)) * (2 * Q)
    have hp : 0 ≤ p := Nat.cast_nonneg _
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hN : ENNReal.ofReal n = (Fintype.card I : ℝ≥0∞) := ENNReal.ofReal_natCast _
    have hP : ENNReal.ofReal p = (overlap : ℝ≥0∞) := ENNReal.ofReal_natCast _
    have hEqQ : ENNReal.ofReal Q = (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal U +
        (overlap : ℝ≥0∞) * ENNReal.ofReal V := by
      dsimp only [Q]
      rw [ENNReal.ofReal_add (mul_nonneg hn hU) (mul_nonneg hp hV), ENNReal.ofReal_mul hn,
        ENNReal.ofReal_mul hp, hN, hP]
    have hEqR : ENNReal.ofReal R = (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal B +
        ENNReal.ofReal G * ENNReal.ofReal (H / d ^ 3) *
          ∑ _ : Fin 2, ((Fintype.card I : ℝ≥0∞) * ENNReal.ofReal U + (overlap : ℝ≥0∞) * ENNReal.ofReal V) := by
      dsimp only [R]
      rw [ENNReal.ofReal_add (mul_nonneg hn hB) (by positivity), ENNReal.ofReal_mul hn, hN,
        ENNReal.ofReal_mul (show 0 ≤ G * (H / d ^ 3) by positivity), ENNReal.ofReal_mul hG,
        two_mul, ENNReal.ofReal_add hQ hQ, hEqQ, Fin.sum_univ_two]
    have hFactor : raw = sparseTorusEnvelopeWeight.toReal * (32 * Real.pi * r ^ 3) * R := by
      unfold raw W R Q
      ring
    rw [hFactor, ENNReal.ofReal_mul (show 0 ≤ sparseTorusEnvelopeWeight.toReal * (32 * Real.pi * r ^ 3) by positivity),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal sparseTorusEnvelopeWeight_ne_top, hEqR]
  have hOverlapRate : r * (p * (e / u) / d ^ 3) ≤ O * x₁ := by
    calc
      _ ≤ r * ((O * (K / r) ^ ν) * (e / u) / K ^ 3) := by gcongr
      _ = _ := by
        dsimp only [x₁, κ']
        rw [← sparseField_overlap_scale hr hK hu huK]
        ring
  have hSimple : raw ≤ r ^ 2 * (A * (x₀ + x₁)) := by
    have hx₀ : 0 ≤ x₀ := mul_nonneg hn hr.le
    have hx₁ : 0 ≤ x₁ := by dsimp [x₁, κ']; positivity
    have hAlg : raw = r ^ 2 * (W * ((B + 2 * G * H * D) * x₀ +
        (2 * G * H * D) * (r * (p * (e / u) / d ^ 3)))) := by
      dsimp [raw, U, V, x₀]
      field_simp [hd.ne']
      ring
    rw [hAlg]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [show A * (x₀ + x₁) = W * ((B + 2 * G * H * D + 2 * G * H * D * O) * (x₀ + x₁)) from
      mul_assoc _ _ _]
    apply mul_le_mul_of_nonneg_left _ hW
    have hRate := mul_le_mul_of_nonneg_left hOverlapRate (by positivity : 0 ≤ 2 * G * H * D)
    nlinarith only [hRate, mul_nonneg (by positivity : 0 ≤ B + 2 * G * H * D) hx₁,
      mul_nonneg (by positivity : 0 ≤ 2 * G * H * D * O) hx₀]
  have hRead := staticFieldWeightedWork_le_of_envelopeIntegral b v T z μ hZ j hr hε
    (B := r ^ 2 * (A * (x₀ + x₁))) (by dsimp [A, x₀, x₁, κ']; positivity)
    (hRaw.trans (ENNReal.ofReal_le_ofReal hSimple))
  simp only [one_mul]
  refine hRead.trans_eq ?_
  change ε / r ^ 2 * (r ^ 2 * (A * (x₀ + x₁))) = A * ε * (x₀ + x₁)
  field_simp [hr.ne']

end
end BoseEinstein
