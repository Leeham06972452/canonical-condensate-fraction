import BoseEinstein.CanonicalVacancyHalves
import BoseEinstein.DeletionTransportTorusExclusions
import BoseEinstein.OpenArmCanonicalInteraction
import BoseEinstein.SparseFieldTiltedStationarity
import BoseEinstein.SparseFieldWeightedSector
import BoseEinstein.UniformRootContact
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import OAI.Analysis.HardSphere.PathBounds.FreeVisitTravel

/-! Bath contacts of an inserted probe, measured against the actual static-field FK law. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open ProbabilityTheory
open scoped ENNReal

open private measurePreserving_torus_add_right from BoseEinstein.UniformRootContact

noncomputable section

private abbrev BathPath (L : SideLength) := ConfigurationPath 1 L

/-- The one-label path on the normalized interval
`[a, a + (1 - a) * d]` of either physical half branch. -/
def sparseProbeBathBin (b : Box) (T : Temperature) (branch : Bool) (a d : Time)
    (j : Fin b.particles) (p : CanonicalLoopSample b) : BathPath b.side :=
  onePathAt j (configurationPrefix b.particles b.side d
    (configurationSuffix b.particles b.side a (canonicalLoopHalfPath b T branch p)))

theorem measurable_sparseProbeBathBin (b : Box) (T : Temperature) (branch : Bool)
    (a d : Time) (j : Fin b.particles) :
    Measurable (sparseProbeBathBin b T branch a d j) :=
  (onePathAt_continuous j).measurable.comp
    ((configurationPrefix_continuous _ _ d).measurable.comp
      ((configurationSuffix_continuous _ _ a).measurable.comp
        (measurable_canonicalLoopHalfPath b T branch)))

/-- Count every old label in the bin with its sector weight. The tilted law
at `-1` is the FK law with the repulsive one-body action of `w`. -/
def sparseProbeBathIntensity (b : Box) (v : Interaction) (T : Temperature) (w : Torus b.side → ℝ)
    (q : ℝ≥0∞) (branch : Bool) (a d : Time) : Measure (BathPath b.side) :=
  q • ∑ j : Fin b.particles, (canonicalStaticFieldTiltedLaw b v T w (-1)).map
    (sparseProbeBathBin b T branch a d j)

theorem lintegral_sparseProbeBathIntensity (b : Box) (v : Interaction) (T : Temperature)
    (w : Torus b.side → ℝ) (q : ℝ≥0∞) (branch : Bool) (a d : Time)
    {F : BathPath b.side → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ γ, F γ ∂sparseProbeBathIntensity b v T w q branch a d) =
      q * ∫⁻ p, (∑ j : Fin b.particles, F (sparseProbeBathBin b T branch a d j p))
        ∂canonicalStaticFieldTiltedLaw b v T w (-1) := by
  have hG (j : Fin b.particles) : Measurable (fun p ↦ F (sparseProbeBathBin b T branch a d j p)) :=
    hF.comp (measurable_sparseProbeBathBin b T branch a d j)
  rw [sparseProbeBathIntensity, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure,
    lintegral_finsetSum _ (fun j _ ↦ hG j)]
  simp_rw [lintegral_map hF (measurable_sparseProbeBathBin b T branch a d _)]

/-- Test contact at an equal physical time of the inserted and old bin paths. -/
def sparseProbeBinContact (L : SideLength) (R : ℝ) : Set (BathPath L × BathPath L) :=
  {p | ∃ t : Time, torusDistance L (p.1 t 0) (p.2 t 0) ≤ R}

theorem measurableSet_sparseProbeBinContact (L : SideLength) (R : ℝ) :
    MeasurableSet (sparseProbeBinContact L R) := by
  let S : Set (Time × Time) := {t | t.1 = t.2}
  have hS : IsClosed S := isClosed_eq continuous_fst continuous_snd
  have hE : sparseProbeBinContact L R = openArmCanonicalContact L (fun _ ↦ S) R := by
    ext p
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨0, (t, t), rfl, ht⟩
    · rintro ⟨n, ⟨t, s⟩, ht, hp⟩
      change t = s at ht
      subst s
      exact ⟨t, hp⟩
  rw [hE]
  exact measurableSet_openArmCanonicalContact L (fun _ ↦ hS) R

/-- After filtering close anchors, a contact in the initial bin forces the
old path to move if the new path stays within its prescribed anchor radius. -/
theorem sparseProbe_initialContact_forcesBathDisplacement (L : SideLength)
    (root : Torus L) (new old : BathPath L) {R a d : ℝ}
    (hGap : R + a + d < torusDistance L root (old 0 0))
    (hStay : ∀ t : Time, torusDistance L root (new t 0) ≤ a)
    (hContact : (new, old) ∈ sparseProbeBinContact L R) :
    ∃ t : Time, d < torusDistance L (old 0 0) (old t 0) := by
  obtain ⟨t, ht⟩ := hContact
  have h₁ := torusDistance_triangle L root (new t 0) (old 0 0)
  have h₂ := torusDistance_triangle L (new t 0) (old t 0) (old 0 0)
  change torusDistance L (new t 0) (old t 0) ≤ R at ht
  rw [torusDistance_comm L (old t 0) (old 0 0)] at h₂
  exact ⟨t, by linarith only [hGap, h₁, h₂, hStay t, ht]⟩

/-- The free torus path with lifted increment `f` and base point `x`. -/
def sparseProbeFreeBathPath (L : SideLength) (x : Torus L) (f : HalfIncrementPath) :
    BathPath L :=
  ⟨fun t ↦ oneConfiguration (torusIncrementPath L x f t), by
    unfold oneConfiguration torusIncrementPath
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    exact continuous_const.add (AddCircle.continuous_mk' _ |>.comp (f k).continuous)⟩

theorem measurable_sparseProbeFreeBathPath (L : SideLength) :
    Measurable (fun p : Torus L × HalfIncrementPath ↦ sparseProbeFreeBathPath L p.1 p.2) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  unfold sparseProbeFreeBathPath oneConfiguration torusIncrementPath
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  exact ((continuous_apply k).comp continuous_fst.fst).add
    ((AddCircle.continuous_mk' _).comp (continuous_eval.comp
      (((continuous_apply k).comp continuous_fst.snd).prodMk continuous_snd)))

/-- Free paths started under (D(x)\,dx), with the option of reading the
result in reverse order. This represents the two terms in the buffered
one-path density estimate. -/
def sparseProbeFreeBathLaw (L : SideLength) (s : ℝ) (D : Torus L → ℝ≥0∞) (rev : Bool) :
    Measure (BathPath L) :=
  ((volume.withDensity D).prod (freeHalfIncrementLaw s)).map fun p : Torus L × HalfIncrementPath ↦
    if rev then reverseConfigurationPath 1 L (sparseProbeFreeBathPath L p.1 p.2)
    else sparseProbeFreeBathPath L p.1 p.2

/-- Expected number of contacts for an independent inserted path law. The
inserted law may be a finite measure majorizing many bridge proposals. -/
def sparseProbeBinContactExpectation (L : SideLength) (R : ℝ)
    (ρ σ : Measure (BathPath L)) : ℝ≥0∞ :=
  ∫⁻ γ, ∫⁻ η, (sparseProbeBinContact L R).indicator 1 (γ, η) ∂σ ∂ρ

theorem sparseProbeBinContactExpectation_eq_tilted (b : Box) (v : Interaction)
    (T : Temperature) (w : Torus b.side → ℝ) (q : ℝ≥0∞) (branch : Bool) (a d : Time)
    (R : ℝ) (ρ : Measure (BathPath b.side)) :
    sparseProbeBinContactExpectation b.side R ρ (sparseProbeBathIntensity b v T w q branch a d) =
      ∫⁻ γ, q * ∫⁻ p, (∑ j : Fin b.particles,
        (sparseProbeBinContact b.side R).indicator 1 (γ, sparseProbeBathBin b T branch a d j p))
        ∂canonicalStaticFieldTiltedLaw b v T w (-1) ∂ρ := by
  apply lintegral_congr
  intro γ
  exact lintegral_sparseProbeBathIntensity b v T w q branch a d
    ((measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)).comp
      (measurable_const.prodMk measurable_id))

/-- Apply the forward and backward free-path domination at the level of
the exact contact expectation. -/
theorem sparseProbeBinContactExpectation_le_dominated (L : SideLength) (R : ℝ)
    (ρ σ μ ν : Measure (BathPath L)) [SFinite μ] [SFinite ν]
    (C : ℝ≥0∞) (hσ : σ ≤ C • (μ + ν)) :
    sparseProbeBinContactExpectation L R ρ σ ≤
      C * (sparseProbeBinContactExpectation L R ρ μ +
        sparseProbeBinContactExpectation L R ρ ν) := by
  let H (p : BathPath L × BathPath L) := (sparseProbeBinContact L R).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
  have hH : Measurable H := measurable_const.indicator (measurableSet_sparseProbeBinContact L R)
  have hSlices (η : Measure (BathPath L)) [SFinite η] :
      Measurable (fun γ ↦ ∫⁻ ζ, H (γ, ζ) ∂η) := hH.lintegral_prod_right'
  have hMon : sparseProbeBinContactExpectation L R ρ σ ≤
      sparseProbeBinContactExpectation L R ρ (C • (μ + ν)) :=
    lintegral_mono fun γ ↦ lintegral_mono' hσ le_rfl
  refine hMon.trans_eq ?_
  unfold sparseProbeBinContactExpectation
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_add_measure]
  let F (γ : BathPath L) := ∫⁻ η, H (γ, η) ∂μ
  let G (γ : BathPath L) := ∫⁻ η, H (γ, η) ∂ν
  change (∫⁻ γ, C * (F γ + G γ) ∂ρ) = C * ((∫⁻ γ, F γ ∂ρ) + ∫⁻ γ, G γ ∂ρ)
  have hFG : Measurable (fun γ ↦ F γ + G γ) := (hSlices μ).add (hSlices ν)
  rw [lintegral_const_mul _ hFG, lintegral_add_left (show Measurable F from hSlices μ)]

private theorem sparseProbe_torusDistance_translate (L : SideLength) (x y z : Torus L) :
    torusDistance L (x + z) (y + z) = torusDistance L x y := by
  simp only [torusDistance, Pi.add_apply, dist_add_right]

/-- Common translations of the start positions can be integrated with the
same displacement in the radius-`U` ball. -/
theorem sparseProbe_sum_lintegral_ball_le {I : Type*} [Fintype I]
    (L : SideLength) (center : I → Torus L) {D : Torus L → ℝ≥0∞} (hD : Measurable D)
    {U : ℝ} (hU : 0 ≤ U) (A : ℝ≥0∞)
    (hCap : ∀ z : Torus L, ∑ i, D (z + center i) ≤ A) :
    (∑ i, ∫⁻ x in deletionTorusExclusionBall L (center i) U, D x) ≤
      A * ENNReal.ofReal (4 * Real.pi * U ^ 3) := by
  let B := deletionTorusExclusionBall L 0 U
  have hB : MeasurableSet B := measurableSet_deletionTorusExclusionBall _ _ _
  have hF (i : I) : Measurable (fun z : Torus L ↦ D (z + center i)) :=
    hD.comp (measurable_id.add_const _)
  have hShift (i : I) : (∫⁻ x in deletionTorusExclusionBall L (center i) U, D x) =
      ∫⁻ z in B, D (z + center i) := by
    have hBi := measurableSet_deletionTorusExclusionBall L (center i) U
    rw [← lintegral_indicator hBi, ← lintegral_indicator hB,
      ← (measurePreserving_torus_add_right L (center i)).lintegral_comp (hD.indicator hBi)]
    apply lintegral_congr
    intro z
    have hz : (z + center i) ∈ deletionTorusExclusionBall L (center i) U ↔ z ∈ B := by
      change torusDistance L (center i) (z + center i) ≤ U ↔ torusDistance L 0 z ≤ U
      have hDist : torusDistance L (center i) (z + center i) = torusDistance L 0 z := by
        simpa only [zero_add] using sparseProbe_torusDistance_translate L 0 z (center i)
      rw [hDist]
    by_cases hp : z ∈ B
    · rw [indicator_of_mem (hz.mpr hp), indicator_of_mem hp]
    · rw [indicator_of_notMem (hz.not.mpr hp), indicator_of_notMem hp]
  simp_rw [hShift]
  rw [← lintegral_finsetSum _ (fun i _ ↦ hF i)]
  refine (lintegral_mono hCap).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal (measure_ne_top volume B)]
  exact mul_le_mul' le_rfl
    (ENNReal.ofReal_le_ofReal (volume_deletionTorusExclusionBall_le L 0 hU))

/-- A common-translate cap on the coarse cells extends to coupled starting
positions using any common finite list of translated cells that covers their
relative offsets. -/
theorem sparseProbe_densityCap_of_cover {I J : Type*} [Fintype I] [Fintype J]
    (L : SideLength) (D : Torus L → ℝ≥0∞) (Q : I → Set (Torus L))
    (hNonempty : ∀ i, (Q i).Nonempty) (A : ℝ≥0∞)
    (hCap : ∀ z : Torus L, ∀ c : I → Torus L, (∀ i, c i ∈ Q i) →
      ∑ i, D (c i + z) ≤ A)
    (center : I → Torus L) (shift : J → Torus L)
    (hCover : ∀ i, ∃ j, center i - shift j ∈ Q i) (z : Torus L) :
    ∑ i, D (z + center i) ≤ (Fintype.card J : ℝ≥0∞) * A := by
  classical
  choose index hindex using hCover
  choose fallback hfallback using hNonempty
  let c (j : J) (i : I) := if index i = j then center i - shift j else fallback i
  have hc (j : J) (i : I) : c j i ∈ Q i := by
    by_cases hi : index i = j
    · subst j
      simpa [c] using hindex i
    · simpa [c, hi] using hfallback i
  have hTerm (i : I) : D (z + center i) ≤ ∑ j, D (c j i + (z + shift j)) := by
    have hEq : c (index i) i + (z + shift (index i)) = z + center i := by
      simp only [c, ite_true]
      abel
    rw [← hEq]
    exact Finset.single_le_sum (fun j _ ↦ zero_le (a := D (c j i + (z + shift j))))
      (Finset.mem_univ (index i))
  calc
    _ ≤ ∑ i, ∑ j, D (c j i + (z + shift j)) :=
      Finset.sum_le_sum fun i _ ↦ hTerm i
    _ = ∑ j, ∑ i, D (c j i + (z + shift j)) := Finset.sum_comm
    _ ≤ ∑ _ : J, A := Finset.sum_le_sum fun j _ ↦ hCap (z + shift j) (c j) (hc j)
    _ = _ := by simp [nsmul_eq_mul]

private def orientedFreeBathPath (L : SideLength) (rev : Bool)
    (p : Torus L × HalfIncrementPath) : BathPath L :=
  if rev then reverseConfigurationPath 1 L (sparseProbeFreeBathPath L p.1 p.2)
  else sparseProbeFreeBathPath L p.1 p.2

private theorem measurable_orientedFreeBathPath (L : SideLength) (rev : Bool) :
    Measurable (orientedFreeBathPath L rev) := by
  cases rev
  · exact measurable_sparseProbeFreeBathPath L
  · exact (reversePathEquiv 1 L).measurable.comp (measurable_sparseProbeFreeBathPath L)

private theorem torusDistance_sparseProbeFreeBathPath (L : SideLength) (x : Torus L)
    (f : HalfIncrementPath) (t : Time) :
    torusDistance L x (sparseProbeFreeBathPath L x f t 0) =
      torusDistance L 0 (torusIncrementPath L 0 f t) := by
  have hPath : sparseProbeFreeBathPath L x f t 0 = torusIncrementPath L 0 f t + x := by
    funext j
    simp only [sparseProbeFreeBathPath, oneConfiguration, ContinuousMap.coe_mk, torusIncrementPath,
      Pi.add_apply, Pi.zero_apply, zero_add]
    exact add_comm _ _
  rw [hPath]
  simpa only [zero_add] using sparseProbe_torusDistance_translate L 0
    (torusIncrementPath L 0 f t) x

private theorem sparseProbeBinContact_mem_ball (L : SideLength) (R : ℝ)
    (rev : Bool) (γ : BathPath L) (z x : Torus L) (f : HalfIncrementPath) (A B : ℝ)
    (hγ : ∀ t : Time, torusDistance L z (γ t 0) ≤ A)
    (hf : ∀ t : Time, torusDistance L 0 (torusIncrementPath L 0 f t) ≤ B)
    (hC : (γ, orientedFreeBathPath L rev (x, f)) ∈ sparseProbeBinContact L R) :
    x ∈ deletionTorusExclusionBall L z (R + A + B) := by
  obtain ⟨t, ht⟩ := hC
  let η := orientedFreeBathPath L rev (x, f)
  have hNear : torusDistance L x (η t 0) ≤ B := by
    cases rev
    · exact (torusDistance_sparseProbeFreeBathPath L x f t).trans_le (hf t)
    · exact (torusDistance_sparseProbeFreeBathPath L x f (reverseTime t)).trans_le (hf (reverseTime t))
  have h₁ := torusDistance_triangle L z (γ t 0) x
  have h₂ := torusDistance_triangle L (γ t 0) (η t 0) x
  rw [torusDistance_comm L (η t 0) x] at h₂
  change torusDistance L (γ t 0) (η t 0) ≤ R at ht
  change torusDistance L z x ≤ R + A + B
  linarith only [h₁, h₂, hγ t, hNear, ht]

/-- The per-bin contact estimate. Integrate first in the bath start and
then in the common proposal and Wiener samples. The factors are the
common-translate density cap and the cubic volume of the padded ball. -/
theorem sparseProbe_sum_contactExpectation_free_le {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (L : SideLength) {R : ℝ} (hR : 0 ≤ R)
    (s : ℝ) (rev : Bool) (ν : Measure Ω) {D : Torus L → ℝ≥0∞} (hD : Measurable D)
    [SFinite ((volume : Measure (Torus L)).withDensity D)]
    (proposal : I → Ω → BathPath L) (hProposal : ∀ i, Measurable (proposal i))
    (center : I → Ω → Torus L) (proposalRadius : Ω → ℝ) (bathRadius : HalfIncrementPath → ℝ)
    (hProposalRadius : ∀ p, 0 ≤ proposalRadius p) (hBathRadius : ∀ f, 0 ≤ bathRadius f)
    (hNear : ∀ i p (t : Time), torusDistance L (center i p) (proposal i p t 0) ≤ proposalRadius p)
    (hBathNear : ∀ f t, torusDistance L 0 (torusIncrementPath L 0 f t) ≤ bathRadius f)
    (cap : Ω → HalfIncrementPath → ℝ≥0∞)
    (hCap : ∀ p f z, ∑ i, D (z + center i p) ≤ cap p f) :
    (∑ i, sparseProbeBinContactExpectation L R (ν.map (proposal i))
        (sparseProbeFreeBathLaw L s D rev)) ≤
      ∫⁻ p, ∫⁻ f, cap p f * ENNReal.ofReal (4 * Real.pi * (R + proposalRadius p + bathRadius f) ^ 3)
        ∂freeHalfIncrementLaw s ∂ν := by
  let μ := (volume : Measure (Torus L)).withDensity D
  let ξ := freeHalfIncrementLaw s
  let H (p : BathPath L × BathPath L) := (sparseProbeBinContact L R).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
  let path := orientedFreeBathPath L rev
  let F (i : I) (p : Ω × (Torus L × HalfIncrementPath)) := H (proposal i p.1, path p.2)
  have hH : Measurable H := measurable_const.indicator (measurableSet_sparseProbeBinContact L R)
  have hPath : Measurable path := measurable_orientedFreeBathPath L rev
  have hF (i : I) : Measurable (F i) :=
    hH.comp (((hProposal i).comp measurable_fst).prodMk (hPath.comp measurable_snd))
  let σ := sparseProbeFreeBathLaw L s D rev
  have hσ : σ = (μ.prod ξ).map path := rfl
  have : SFinite σ := by rw [hσ]; infer_instance
  have hEq (i : I) : sparseProbeBinContactExpectation L R (ν.map (proposal i)) σ =
      ∫⁻ p, ∫⁻ f, ∫⁻ x, F i (p, (x, f)) ∂μ ∂ξ ∂ν := by
    unfold sparseProbeBinContactExpectation
    change (∫⁻ γ, ∫⁻ η, H (γ, η) ∂σ ∂ν.map (proposal i)) = _
    rw [lintegral_map hH.lintegral_prod_right' (hProposal i)]
    apply lintegral_congr
    intro p
    have hFiber : Measurable (fun ζ : Torus L × HalfIncrementPath ↦ F i (p, ζ)) :=
      (hF i).comp measurable_prodMk_left
    have hSection : Measurable (fun y ↦ H (proposal i p, y)) := hH.comp measurable_prodMk_left
    rw [hσ, lintegral_map hSection hPath]
    exact lintegral_prod_symm' _ hFiber
  change (∑ i, sparseProbeBinContactExpectation L R (ν.map (proposal i)) σ) ≤ _
  simp_rw [hEq]
  have hFx (i : I) (p : Ω) :
      Measurable (fun f ↦ ∫⁻ x, F i (p, (x, f)) ∂μ) :=
    ((hF i).comp measurable_prodMk_left).lintegral_prod_left'
  have hFf (i : I) :
      Measurable (fun p ↦ ∫⁻ f, ∫⁻ x, F i (p, (x, f)) ∂μ ∂ξ) := by
    have hSwap : Measurable (fun q : (Ω × HalfIncrementPath) × Torus L ↦
        F i (q.1.1, (q.2, q.1.2))) :=
      (hF i).comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
    have hInner : Measurable (fun q : Ω × HalfIncrementPath ↦ ∫⁻ x, F i (q.1, (x, q.2)) ∂μ) :=
      hSwap.lintegral_prod_right'
    exact hInner.lintegral_prod_right'
  rw [← lintegral_finsetSum _ (fun i _ ↦ hFf i)]
  apply lintegral_mono
  intro p
  change (∑ i, ∫⁻ f, ∫⁻ x, F i (p, (x, f)) ∂μ ∂ξ) ≤ _
  rw [← lintegral_finsetSum _ (fun i _ ↦ hFx i p)]
  apply lintegral_mono
  intro f
  let U := R + proposalRadius p + bathRadius f
  have hU : 0 ≤ U := add_nonneg (add_nonneg hR (hProposalRadius p)) (hBathRadius f)
  have hOne (i : I) : (∫⁻ x, F i (p, (x, f)) ∂μ) ≤
      ∫⁻ x in deletionTorusExclusionBall L (center i p) U, D x := by
    let B := deletionTorusExclusionBall L (center i p) U
    have hB : MeasurableSet B := measurableSet_deletionTorusExclusionBall _ _ _
    have hPoint (x : Torus L) : F i (p, (x, f)) ≤ B.indicator (fun _ ↦ 1) x := by
      change H (proposal i p, path (x, f)) ≤ _
      unfold H
      by_cases hC : (proposal i p, path (x, f)) ∈ sparseProbeBinContact L R
      · have hx : x ∈ B := sparseProbeBinContact_mem_ball L R rev _ _ _ f _ _
          (hNear i p) (hBathNear f) hC
        rw [indicator_of_mem hC, indicator_of_mem hx]
      · rw [indicator_of_notMem hC]
        exact zero_le
    calc
      _ ≤ ∫⁻ x, B.indicator (fun _ ↦ 1) x ∂μ := lintegral_mono hPoint
      _ = ∫⁻ x in B, D x := by
        rw [lintegral_indicator hB, lintegral_one, Measure.restrict_apply_univ,
          withDensity_apply _ hB]
  exact (Finset.sum_le_sum fun i _ ↦ hOne i).trans
    (sparseProbe_sum_lintegral_ball_le L (fun i ↦ center i p) hD hU (cap p f) (hCap p f))

/-- An anchor picked from the old paths may depend on the entire bath.
A single proposal majorant, multiplied by the cap on the number of
retained anchors, bounds the expectation without a conditional bath law. -/
theorem sparseProbe_correlatedBinContact_le (b : Box) (v : Interaction) (T : Temperature)
    (w : Torus b.side → ℝ) (q : ℝ≥0∞) (branch : Bool) (a d : Time)
    (R : ℝ) (ρ : Measure (BathPath b.side)) [SFinite ρ]
    [SFinite (canonicalStaticFieldTiltedLaw b v T w (-1))]
    (proposal : CanonicalLoopSample b → Measure (BathPath b.side)) (M : ℝ≥0∞)
    (hProposal : ∀ p, proposal p ≤ M • ρ) :
    (q * ∫⁻ p, ∫⁻ γ, (∑ j : Fin b.particles,
        (sparseProbeBinContact b.side R).indicator 1 (γ, sparseProbeBathBin b T branch a d j p))
      ∂proposal p ∂canonicalStaticFieldTiltedLaw b v T w (-1)) ≤
      M * sparseProbeBinContactExpectation b.side R ρ (sparseProbeBathIntensity b v T w q branch a d) := by
  let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
  let F (r : BathPath b.side × CanonicalLoopSample b) : ℝ≥0∞ :=
    ∑ j : Fin b.particles, (sparseProbeBinContact b.side R).indicator (fun _ ↦ 1)
      (r.1, sparseProbeBathBin b T branch a d j r.2)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)).comp
      (measurable_fst.prodMk ((measurable_sparseProbeBathBin b T branch a d j).comp measurable_snd))
  calc
    _ ≤ q * ∫⁻ p, ∫⁻ γ, F (γ, p) ∂(M • ρ) ∂μ :=
      mul_le_mul' le_rfl (lintegral_mono fun p ↦ lintegral_mono' (hProposal p) le_rfl)
    _ = q * (M * ∫⁻ p, ∫⁻ γ, F (γ, p) ∂ρ ∂μ) := by
      simp_rw [lintegral_smul_measure, smul_eq_mul]
      exact congrArg (q * ·) (lintegral_const_mul _ (hF.comp measurable_swap).lintegral_prod_right')
    _ = M * (∫⁻ γ, q * ∫⁻ p, F (γ, p) ∂μ ∂ρ) := by
      rw [lintegral_lintegral_swap (f := fun p γ ↦ F (γ, p)) (hF.comp measurable_swap).aemeasurable,
        lintegral_const_mul _ hF.lintegral_prod_right']
      ac_rfl
    _ = _ := by rw [sparseProbeBinContactExpectation_eq_tilted]; rfl

/-- Extract the cubic bin-scale factor from a moment of the normalized
oscillations. The cap may depend on the same samples as the oscillations. -/
theorem sparseProbe_cubicMoment_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (s : ℝ) {u R R₀ : ℝ} (hu : 0 < u)
    (newRadius newScale : Ω → ℝ) (oldRadius oldScale : HalfIncrementPath → ℝ)
    (hR : 0 ≤ R) (hRange : R ≤ u * R₀)
    (hNew₀ : ∀ p, 0 ≤ newRadius p) (hOld₀ : ∀ f, 0 ≤ oldRadius f)
    (hNew : ∀ p, newRadius p ≤ u * newScale p) (hOld : ∀ f, oldRadius f ≤ u * oldScale f)
    (cap : Ω → HalfIncrementPath → ℝ≥0∞) (K : ℝ≥0∞)
    (hMoment : (∫⁻ p, ∫⁻ f, cap p f * ENNReal.ofReal
      (4 * Real.pi * (R₀ + newScale p + oldScale f) ^ 3) ∂freeHalfIncrementLaw s ∂ν) ≤ K) :
    (∫⁻ p, ∫⁻ f, cap p f * ENNReal.ofReal
      (4 * Real.pi * (R + newRadius p + oldRadius f) ^ 3) ∂freeHalfIncrementLaw s ∂ν) ≤
      ENNReal.ofReal (u ^ 3) * K := by
  let H (p : Ω) (f : HalfIncrementPath) :=
    cap p f * ENNReal.ofReal (4 * Real.pi * (R₀ + newScale p + oldScale f) ^ 3)
  let a := ENNReal.ofReal (u ^ 3)
  have ha : a ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ p, ∫⁻ f, a * H p f ∂freeHalfIncrementLaw s ∂ν := by
      apply lintegral_mono
      intro p
      apply lintegral_mono
      intro f
      have hRad : R + newRadius p + oldRadius f ≤ u * (R₀ + newScale p + oldScale f) := by
        linarith only [hRange, hNew p, hOld f]
      have hPos : 0 ≤ R + newRadius p + oldRadius f := add_nonneg (add_nonneg hR (hNew₀ p)) (hOld₀ f)
      change _ ≤ ENNReal.ofReal (u ^ 3) *
        (cap p f * ENNReal.ofReal (4 * Real.pi * (R₀ + newScale p + oldScale f) ^ 3))
      rw [mul_left_comm (ENNReal.ofReal (u ^ 3)) (cap p f), ← ENNReal.ofReal_mul (pow_nonneg hu.le 3)]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ 4 * Real.pi * (u * (R₀ + newScale p + oldScale f)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPos hRad 3) (by positivity)
        _ = _ := by rw [mul_pow]; ring
    _ = a * (∫⁻ p, ∫⁻ f, H p f ∂freeHalfIncrementLaw s ∂ν) := by
      simp_rw [lintegral_const_mul' _ _ ha]
    _ ≤ a * K := mul_le_mul' le_rfl hMoment

/-- Summing cubic bin losses over a mesh of size at most `B / u²` gives a
linear contact loss. This also permits a time-dependent cap or a sum over
different common-translate cell lists in the prefactor `K`. -/
theorem sparseProbe_sum_meshContact_le {J : Type*} [Fintype J]
    {u B : ℝ} (hu : 0 < u) (K : ℝ≥0∞) (loss : J → ℝ≥0∞)
    (hCard : (Fintype.card J : ℝ) ≤ B / u ^ 2)
    (hLoss : ∀ j, loss j ≤ ENNReal.ofReal (u ^ 3) * K) :
    (∑ j, loss j) ≤ ENNReal.ofReal (B * u) * K := by
  have hScale : (Fintype.card J : ℝ) * u ^ 3 ≤ B * u := by
    have h := (le_div_iff₀ (pow_pos hu 2)).mp hCard
    have h' := mul_le_mul_of_nonneg_right h hu.le
    convert h' using 1
    ring
  calc
    _ ≤ ∑ _ : J, ENNReal.ofReal (u ^ 3) * K := Finset.sum_le_sum fun j _ ↦ hLoss j
    _ = ENNReal.ofReal ((Fintype.card J : ℝ) * u ^ 3) * K := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card J : ℝ))]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hScale) le_rfl

/-- Physical duration of a bin in a canonical loop half. -/
def sparseProbeBathBinDuration (T : Temperature) (a d : Time) : ℝ :=
  T.val⁻¹ / 2 * (1 - (a : ℝ)) * (d : ℝ)

/-- A single physical bin of the tilted FK bath satisfies the cubic
contact bound under its buffered one-path domination and a uniform
moment of the normalized proposal and Wiener oscillations. -/
theorem sparseProbe_sum_contactExpectation_tilted_le {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (b : Box) (v : Interaction) (T : Temperature)
    (w : Torus b.side → ℝ) (q : ℝ≥0∞) (branch : Bool) (a d : Time)
    {u R R₀ : ℝ} (hu : 0 < u) (hR : 0 ≤ R) (hRange : R ≤ u * R₀)
    (ν : Measure Ω) {D : Torus b.side → ℝ≥0∞} (hD : Measurable D)
    [SFinite ((volume : Measure (Torus b.side)).withDensity D)]
    (proposal : I → Ω → BathPath b.side) (hProposal : ∀ i, Measurable (proposal i))
    (center : Bool → I → Ω → Torus b.side) (newRadius newScale : Ω → ℝ)
    (oldRadius oldScale : HalfIncrementPath → ℝ)
    (hNew₀ : ∀ p, 0 ≤ newRadius p) (hOld₀ : ∀ f, 0 ≤ oldRadius f)
    (hNew : ∀ p, newRadius p ≤ u * newScale p) (hOld : ∀ f, oldRadius f ≤ u * oldScale f)
    (hNear : ∀ rev i p (t : Time),
      torusDistance b.side (center rev i p) (proposal i p t 0) ≤ newRadius p)
    (hBathNear : ∀ f t, torusDistance b.side 0 (torusIncrementPath b.side 0 f t) ≤ oldRadius f)
    (cap : Bool → Ω → HalfIncrementPath → ℝ≥0∞)
    (hCap : ∀ rev p f z, ∑ i, D (z + center rev i p) ≤ cap rev p f)
    (C : ℝ≥0∞)
    (hDom : sparseProbeBathIntensity b v T w q branch a d ≤ C •
      (sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) D false +
        sparseProbeFreeBathLaw b.side (sparseProbeBathBinDuration T a d) D true))
    (K : Bool → ℝ≥0∞)
    (hMoment : ∀ rev, (∫⁻ p, ∫⁻ f, cap rev p f * ENNReal.ofReal
      (4 * Real.pi * (R₀ + newScale p + oldScale f) ^ 3)
      ∂freeHalfIncrementLaw (sparseProbeBathBinDuration T a d) ∂ν) ≤ K rev) :
    (∑ i, sparseProbeBinContactExpectation b.side R (ν.map (proposal i))
      (sparseProbeBathIntensity b v T w q branch a d)) ≤
      ENNReal.ofReal (u ^ 3) * (C * (K false + K true)) := by
  let s := sparseProbeBathBinDuration T a d
  let free := sparseProbeFreeBathLaw b.side s D
  let loss (rev : Bool) (i : I) :=
    sparseProbeBinContactExpectation b.side R (ν.map (proposal i)) (free rev)
  have hFree (rev : Bool) : SFinite (free rev) := by unfold free sparseProbeFreeBathLaw; infer_instance
  have hLoss (rev : Bool) : (∑ i, loss rev i) ≤ ENNReal.ofReal (u ^ 3) * K rev :=
    (sparseProbe_sum_contactExpectation_free_le b.side hR s rev ν hD proposal hProposal
      (center rev) newRadius oldRadius hNew₀ hOld₀ (hNear rev) hBathNear (cap rev) (hCap rev)).trans
      (sparseProbe_cubicMoment_le ν s hu newRadius newScale oldRadius oldScale hR hRange
        hNew₀ hOld₀ hNew hOld (cap rev) (K rev) (hMoment rev))
  have hForward : SFinite (free false) := hFree false
  have hBackward : SFinite (free true) := hFree true
  calc
    _ ≤ ∑ i, C * (loss false i + loss true i) := Finset.sum_le_sum fun i _ ↦
      sparseProbeBinContactExpectation_le_dominated b.side R (ν.map (proposal i))
        (sparseProbeBathIntensity b v T w q branch a d) (free false) (free true) C hDom
    _ = C * ((∑ i, loss false i) + ∑ i, loss true i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ C * (ENNReal.ofReal (u ^ 3) * K false + ENNReal.ofReal (u ^ 3) * K true) :=
      mul_le_mul' le_rfl (add_le_add (hLoss false) (hLoss true))
    _ = _ := by rw [← mul_add]; ac_rfl

/-- A Wiener sample bounds the radius of the free path from its spatial base,
including when the path is read in reverse order. -/
theorem sparseProbe_freeBathRadius_le (L : SideLength) (f : HalfIncrementPath) (t : Time) :
    torusDistance L 0 (torusIncrementPath L 0 f t) ≤ 3 * ‖f‖ := by
  apply FreeVisits.torusDistance_le_three_of_coord L _ _ (norm_nonneg _)
  intro j
  have hDist : dist (0 : AddCircle L.val) (f j t : AddCircle L.val) ≤ ‖f j t‖ := by
    rw [dist_comm, dist_zero_right]
    exact QuotientAddGroup.norm_mk_le_norm
  simpa only [torusIncrementPath, Pi.zero_apply, zero_add] using
    hDist.trans ((ContinuousMap.norm_coe_le_norm (f j) t).trans (norm_le_pi_norm f j))

private theorem measurePreserving_sparseProbe_scaleWiener (s : ℝ) :
    MeasurePreserving (fun f : HalfIncrementPath ↦ Real.sqrt (2 * s) • f)
      (Measure.pi fun _ : Fin 3 ↦ wiener) (freeHalfIncrementLaw s) := by
  refine ⟨by fun_prop, ?_⟩
  unfold freeHalfIncrementLaw freeIncrementCoordinateLaw
  exact Measure.pi_map_pi (fun _ ↦ (show Measurable (fun w : C(Time, ℝ) ↦
    Real.sqrt (2 * s) • w) from by fun_prop).aemeasurable)

private theorem measurePreserving_sparseProbeFreeBathPath (L : SideLength) (s : ℝ) :
    MeasurePreserving (fun p : Torus L × HalfIncrementPath ↦ sparseProbeFreeBathPath L p.1 p.2)
      (volume.prod (freeHalfIncrementLaw s)) (freePathLaw 1 L s) := by
  let B : Box := ⟨1, L⟩
  let wien (w : CoordinatePaths 1) : HalfIncrementPath := fun j ↦ w (0, j)
  have hW : MeasurePreserving wien (coordinateWiener 1) (Measure.pi fun _ : Fin 3 ↦ wiener) :=
    measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ wiener) (Equiv.uniqueProd (Fin 3) (Fin 1))
  let scale (w : CoordinatePaths 1) := Real.sqrt (2 * s) • wien w
  have hScale : MeasurePreserving scale (coordinateWiener 1) (freeHalfIncrementLaw s) :=
    (measurePreserving_sparseProbe_scaleWiener s).comp hW
  let V := (volume : Measure (Configuration B))
  let W := coordinateWiener 1
  have hT : MeasurePreserving (fun p : Configuration B × CoordinatePaths 1 ↦ (p.1 0, scale p.2))
      (V.prod W) (volume.prod (freeHalfIncrementLaw s)) :=
    (measurePreserving_singletonConfiguration_apply B).prod hScale
  let E (p : CoordinatePaths 1 × Configuration B) := (p.2 0, scale p.1)
  have hE : MeasurePreserving E (W.prod V) (volume.prod (freeHalfIncrementLaw s)) :=
    hT.comp (Measure.measurePreserving_swap (μ := W) (ν := V))
  let F (p : Torus L × HalfIncrementPath) := sparseProbeFreeBathPath L p.1 p.2
  have hF : Measurable F := measurable_sparseProbeFreeBathPath L
  refine ⟨hF, ?_⟩
  calc
    (volume.prod (freeHalfIncrementLaw s)).map F = ((W.prod V).map E).map F := by rw [hE.map_eq]
    _ = (W.prod V).map (F ∘ E) := Measure.map_map hF hE.measurable
    _ = freePathLaw 1 L s := by
      change (W.prod V).map (F ∘ E) = (W.prod V).map (fun p ↦ freeTrajectory 1 L s p.1 p.2)
      congr 1
      funext p
      ext t i j
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      rfl

private theorem sparseProbe_freeHalfIncrementLaw_start_zero (s : ℝ) :
    ∀ᵐ f ∂freeHalfIncrementLaw s, ∀ j, f j 0 = 0 := by
  let P : Measure HalfIncrementPath := Measure.pi fun _ : Fin 3 ↦ wiener
  have hP : ∀ᵐ f ∂P, ∀ j, f j 0 = 0 := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval (fun _ : Fin 3 ↦ wiener) j).quasiMeasurePreserving.ae wiener_start_zero
  let hMap := measurePreserving_sparseProbe_scaleWiener s
  rw [ae_all_iff]
  intro j
  have hSet : MeasurableSet {f : HalfIncrementPath | f j 0 = 0} :=
    (isClosed_eq ((continuous_eval_const (0 : Time)).comp (continuous_apply j)) continuous_const).measurableSet
  rw [← hMap.map_eq, ae_map_iff hMap.measurable.aemeasurable hSet]
  filter_upwards [hP] with f hf
  change (Real.sqrt (2 * s) • f j) 0 = 0
  simp only [ContinuousMap.smul_apply, hf j, smul_zero]

/-- Forward free baths have a density evaluated at the initial endpoint,
and reversed free baths have the same density at the terminal endpoint. -/
theorem sparseProbeFreeBathLaw_eq_withDensity (L : SideLength) (s : ℝ)
    {D : Torus L → ℝ≥0∞} (hD : Measurable D) (rev : Bool) :
    sparseProbeFreeBathLaw L s D rev = (freePathLaw 1 L s).withDensity
      (fun γ ↦ D (γ (if rev then 1 else 0) 0)) := by
  let F (p : Torus L × HalfIncrementPath) := sparseProbeFreeBathPath L p.1 p.2
  let ν := (volume : Measure (Torus L)).prod (freeHalfIncrementLaw s)
  let μ := freePathLaw 1 L s
  let A (t : Time) (γ : BathPath L) := D (γ t 0)
  have hA (t : Time) : Measurable (A t) :=
    hD.comp ((measurable_pi_apply 0).comp (continuous_eval_const t).measurable)
  have hPres : MeasurePreserving F ν μ := measurePreserving_sparseProbeFreeBathPath L s
  have hStart : (fun p : Torus L × HalfIncrementPath ↦ D p.1) =ᵐ[ν] A 0 ∘ F := by
    have hZero := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Torus L)))
      (ν := freeHalfIncrementLaw s)).ae (sparseProbe_freeHalfIncrementLaw_start_zero s)
    filter_upwards [hZero] with p hp
    have he : F p 0 0 = p.1 := by
      funext j
      simp only [F, sparseProbeFreeBathPath, oneConfiguration, torusIncrementPath,
        ContinuousMap.coe_mk, hp j, AddCircle.coe_zero, add_zero]
    exact (congrArg D he).symm
  have hForward : sparseProbeFreeBathLaw L s D false = μ.withDensity (A 0) := by
    change (((volume : Measure (Torus L)).withDensity D).prod (freeHalfIncrementLaw s)).map F = _
    rw [prod_withDensity_left hD, withDensity_congr_ae hStart]
    exact map_withDensity_comp_of_preserving hPres (hA 0)
  cases rev
  · exact hForward
  · let revPath := reverseConfigurationPath 1 L
    change (((volume : Measure (Torus L)).withDensity D).prod (freeHalfIncrementLaw s)).map (revPath ∘ F) =
      μ.withDensity (A 1)
    have hRev := (reverse_freePath_preserving 1 L s)
    rw [← Measure.map_map hRev.measurable hPres.measurable]
    change (sparseProbeFreeBathLaw L s D false).map revPath = _
    rw [hForward]
    have he : A 0 = A 1 ∘ revPath := by
      funext γ
      change D (γ 0 0) = D (γ (reverseTime 1) 0)
      rw [reverseTime_one]
    rw [he]
    exact map_withDensity_comp_of_preserving hRev (hA 1)

/-- The two oriented free bath measures are precisely the
`D(start) + D(end)` density on the same Wiener path measure. -/
theorem sparseProbeFreeBathLaw_add_eq_withDensity (L : SideLength) (s : ℝ)
    {D : Torus L → ℝ≥0∞} (hD : Measurable D) :
    sparseProbeFreeBathLaw L s D false + sparseProbeFreeBathLaw L s D true =
      (freePathLaw 1 L s).withDensity (fun γ ↦ D (γ 0 0) + D (γ 1 0)) := by
  rw [sparseProbeFreeBathLaw_eq_withDensity L s hD false,
    sparseProbeFreeBathLaw_eq_withDensity L s hD true]
  have h₀ : Measurable (fun γ : BathPath L ↦ D (γ 0 0)) :=
    hD.comp ((measurable_pi_apply 0).comp (continuous_eval_const (0 : Time)).measurable)
  exact (withDensity_add_left h₀ (fun γ : BathPath L ↦ D (γ 1 0))).symm

set_option maxHeartbeats 600000 in
/-- The normalized sixth moment of the free bath radius is uniformly
bounded on bins of duration at most `u²`. This controls the cubic volume
times a cubic cell-cover factor. -/
theorem exists_sparseProbe_freeBathRadius_moment6 :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {s u : ℝ}, 0 < u → s ≤ u ^ 2 →
      (∫⁻ f : HalfIncrementPath, ENNReal.ofReal ((1 + (3 * ‖f‖) / u) ^ 6)
        ∂freeHalfIncrementLaw s) ≤ K := by
  let P : Measure HalfIncrementPath := Measure.pi fun _ : Fin 3 ↦ wiener
  let H (f : HalfIncrementPath) := (1 + 6 * ‖f‖) ^ 6
  have hP : MemLp (id : HalfIncrementPath → HalfIncrementPath) 6 P := by
    apply memLp_pi_iff.mpr
    intro i
    exact (IsGaussian.memLp_id wiener 6 (by norm_num)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 3 ↦ wiener) i)
  have hH : Integrable H P := by
    have hConst : MemLp (fun _ : HalfIncrementPath ↦ (1 : ℝ)) 6 P := memLp_const 1
    have hNorm : MemLp (fun f : HalfIncrementPath ↦ ‖f‖) 6 P := hP.norm
    have hScaled : MemLp (fun f : HalfIncrementPath ↦ 6 * ‖f‖) 6 P := hNorm.const_mul 6
    have hLp : MemLp (fun f : HalfIncrementPath ↦ 1 + 6 * ‖f‖) 6 P := hConst.add hScaled
    have hInt := hLp.integrable_norm_pow (by norm_num : (6 : ℕ) ≠ 0)
    have hEq (f : HalfIncrementPath) : ‖(1 + 6 * ‖f‖ : ℝ)‖ = 1 + 6 * ‖f‖ :=
      Real.norm_of_nonneg (by positivity)
    simpa only [hEq] using hInt
  let K := ∫⁻ f, ENNReal.ofReal (H f) ∂P
  have hK : K ≠ ∞ := by
    unfold K
    rw [← ofReal_integral_eq_lintegral_ofReal hH (ae_of_all _ (fun f ↦ by unfold H; positivity))]
    exact ENNReal.ofReal_ne_top
  refine ⟨K, hK, fun {s u} hu hs ↦ ?_⟩
  have hNorm : Real.sqrt (2 * s) ≤ 2 * u := by
    have hBound : 2 * s ≤ (2 * u) ^ 2 := by nlinarith only [hs, sq_nonneg u]
    exact (Real.sqrt_le_sqrt hBound).trans_eq (Real.sqrt_sq (by positivity))
  have hF : Measurable (fun f : HalfIncrementPath ↦ ENNReal.ofReal ((1 + (3 * ‖f‖) / u) ^ 6)) := by
    fun_prop
  rw [← (measurePreserving_sparseProbe_scaleWiener s).lintegral_comp hF]
  apply lintegral_mono
  intro f
  apply ENNReal.ofReal_le_ofReal
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply pow_le_pow_left₀ (by positivity)
  apply add_le_add (le_refl (1 : ℝ))
  apply (div_le_iff₀ hu).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hNorm (norm_nonneg f)]

/-- The bath Wiener factor in the normalized contact moment is uniform
over all microscopic bins. Only a moment of the independent proposal
variables remains in the bound. -/
theorem exists_sparseProbe_contactMoment_le_of_proposalMoment :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (ν : Measure Ω) {s u R₀ : ℝ}, 0 < u → s ≤ u ^ 2 → 0 ≤ R₀ →
      ∀ (scale : Ω → ℝ), (∀ p, 0 ≤ scale p) →
      ∀ (weight : Ω → ℝ≥0∞) (cap : Ω → HalfIncrementPath → ℝ≥0∞),
      (∀ p f, cap p f ≤ weight p * ENNReal.ofReal ((1 + (3 * ‖f‖) / u) ^ 3)) →
      (∫⁻ p, ∫⁻ f, cap p f * ENNReal.ofReal (4 * Real.pi *
        (R₀ + scale p + (3 * ‖f‖) / u) ^ 3) ∂freeHalfIncrementLaw s ∂ν) ≤
        K * ∫⁻ p, weight p * ENNReal.ofReal ((1 + R₀ + scale p) ^ 3) ∂ν := by
  obtain ⟨A, hA, hMoment⟩ := exists_sparseProbe_freeBathRadius_moment6
  let c := ENNReal.ofReal (4 * Real.pi)
  refine ⟨c * A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA, ?_⟩
  intro Ω _ ν s u R₀ hu hs hR₀ scale hScale weight cap hCap
  let H (p : Ω) := weight p * ENNReal.ofReal ((1 + R₀ + scale p) ^ 3)
  let G (f : HalfIncrementPath) := ENNReal.ofReal ((1 + (3 * ‖f‖) / u) ^ 6)
  have hG : Measurable G := by unfold G; fun_prop
  have hSection (p : Ω) :
      (∫⁻ f, cap p f * ENNReal.ofReal (4 * Real.pi * (R₀ + scale p + (3 * ‖f‖) / u) ^ 3)
        ∂freeHalfIncrementLaw s) ≤ (c * A) * H p := by
    calc
      _ ≤ ∫⁻ f, (c * H p) * G f ∂freeHalfIncrementLaw s := by
        apply lintegral_mono
        intro f
        let x := R₀ + scale p
        let y := (3 * ‖f‖) / u
        have hx : 0 ≤ x := add_nonneg hR₀ (hScale p)
        have hy : 0 ≤ y := by unfold y; positivity
        have hRad : x + y ≤ (1 + x) * (1 + y) := by nlinarith only [mul_nonneg hx hy]
        have hPoly : (1 + y) ^ 3 * (4 * Real.pi * (x + y) ^ 3) ≤
            (4 * Real.pi) * ((1 + x) ^ 3 * (1 + y) ^ 6) := by
          refine (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hx hy) hRad 3)
              (by positivity : 0 ≤ 4 * Real.pi)) (by positivity : 0 ≤ (1 + y) ^ 3)).trans_eq ?_
          rw [mul_pow]
          ring
        calc
          _ ≤ (weight p * ENNReal.ofReal ((1 + y) ^ 3)) *
              ENNReal.ofReal (4 * Real.pi * (x + y) ^ 3) := mul_le_mul' (hCap p f) le_rfl
          _ = weight p * ENNReal.ofReal ((1 + y) ^ 3 * (4 * Real.pi * (x + y) ^ 3)) := by
            rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + y) ^ 3)]
          _ ≤ weight p * ENNReal.ofReal ((4 * Real.pi) * ((1 + x) ^ 3 * (1 + y) ^ 6)) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hPoly)
          _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi),
              ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + x) ^ 3)]
            have hX : 1 + x = 1 + R₀ + scale p := (add_assoc _ _ _).symm
            rw [hX]
            unfold c H G y
            ac_rfl
      _ ≤ _ := by
        rw [lintegral_const_mul _ hG]
        exact (mul_le_mul' le_rfl (hMoment hu hs)).trans_eq (by ac_rfl)
  refine (lintegral_mono hSection).trans_eq ?_
  exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)

/-- The bath density envelope from the two buffered sectors. The
zero-particle predecessor has zero one-body density. -/
def sparseProbeSmoothedBathDensity (b : Box) (v : Interaction) (T : Temperature)
    (w : Torus b.side → ℝ) (buffer : ℝ) (q qPrev : ℝ≥0∞) (x : Torus b.side) : ℝ≥0∞ :=
  1 + ∫⁻ y, freeTorusHeatKernel b.side buffer x y *
    (q * canonicalStaticFieldCutOneBodyDensity b v T w (-1) y +
      qPrev * canonicalStaticFieldCutOneBodyDensity (b.withParticles (b.particles - 1)) v T w (-1) y)

theorem measurable_sparseProbeSmoothedBathDensity (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) (buffer : ℝ) (q qPrev : ℝ≥0∞) :
    Measurable (sparseProbeSmoothedBathDensity b v T w buffer q qPrev) := by
  have hDensity (B : Box) (f : Torus B.side → ℝ) (hf : Measurable f) :
      Measurable (canonicalStaticFieldCutOneBodyDensity B v T f (-1)) :=
    Finset.measurable_sum _ fun root _ ↦
      ((measurable_canonicalStaticFieldCutConfigurationDensity B v T hf (-1)).comp
        (splitRootConfiguration B root).symm.measurable).lintegral_prod_right'
  have hCur := (hDensity b w hw).const_mul q
  have hPrev := (hDensity (b.withParticles (b.particles - 1)) w hw).const_mul qPrev
  have hProd := (measurable_freeTorusHeatKernel b.side buffer).mul
    ((hCur.add hPrev).comp (measurable_snd : Measurable (Prod.snd : Torus b.side × Torus b.side → _)))
  exact measurable_const.add hProd.lintegral_prod_right'

end
end BoseEinstein
