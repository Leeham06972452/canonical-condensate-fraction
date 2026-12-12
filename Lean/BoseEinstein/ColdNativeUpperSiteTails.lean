import BoseEinstein.ColdNativeScoreCaps
import BoseEinstein.ColdNativeCloseProbeMoments
import BoseEinstein.CanonicalSubperiodTerminalJointSiteBounds

/-! # Upper site-test tails for the native repulsive short-arc law -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OpenArmSubperiodFreezeData
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.FreeVisits
open scoped Classical ENNReal

open private sum_testedMeshVisitorWeight_eq from BoseEinstein.CanonicalMarkedJointIrregularity
open private two_mul_coldSiteExp_le_pow from BoseEinstein.CanonicalSubperiodColdBalancedTails
open private two_mul_siteExp_le_of_le_log from BoseEinstein.ColdNativeScoreCaps

noncomputable section

/-- The native one-arm incidence score on a finite list of fine mesh cells. -/
def coldNativeUpperSiteScore (b : Box) {m : ℕ} (S : Finset (Child m)) (R η : ℝ)
    (E : Set (ConfigurationPath 1 b.side)) : ConfigurationPath 1 b.side → ℝ :=
  testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap η E

/-- Exponential moment of the native score on the interaction's actual short arc. -/
def coldNativeUpperSiteScoreMoment (b : Box) (v : Interaction) (T : Temperature) (r R : ℝ)
    {m : ℕ} (S : Finset (Child m)) (η : ℝ) (E : Set (ConfigurationPath 1 b.side)) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b (coldNativeUpperSiteScore b S R η E) ω))
    ∂(freePathLaw b.particles b.side r).withDensity (canonicalSubperiodArcDensity b v T r)

local notation "D" => (Nat.cast ((2 * coldNativeSiteOverlap + 1) ^ 3 : ℕ) : ℝ)

/-- A normalized localized kernel bounds any nonnegative native arc score
with the corresponding singleton bridge majorant. -/
theorem lintegral_canonicalSubperiodArcDensity_expScore_le_of_localizedKernel
    (b : Box) (v : Interaction) (T : Temperature) (r : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) (hF₀ : ∀ ω, 0 ≤ F ω)
    (h : ℝ) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (q : ℝ≥0∞) (Y : ℝ)
    (hMajor : ∀ e, bridgeEndpointKernel (b.withParticles 1) r
      (fun ω ↦ ENNReal.ofReal (Real.exp (F ω) - 1)) e ≤ q * coldSingletonLocalizedHeatTest b h ψ e)
    (hCoeff : ∀ j ≤ b.particles, canonicalColdCloseKernelCoefficient b v T r h ψ q j ≤
      ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp Y)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalSubperiodArcDensity b v T r)) ≤
        ENNReal.ofReal (Real.exp (Y + Real.log 2)) := by
  let U := coldSingletonLocalizedHeatTest b h ψ
  let α : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have hDeg (j : ℕ) (hj : j ≤ b.particles) :
      canonicalNativeColdUnorderedScoreCoefficient b v T α r hr hShort j F ≤
        canonicalColdCloseKernelCoefficient b v T r h ψ q j := by
    have hN := Nat.sub_add_cancel hj
    have hBound := canonicalNativeColdUnorderedScoreCoefficient_le_endpointMajorant b (b.particles - j) j
      v T α r hr hShort hF (fun e ↦ q * U e) hMajor
    dsimp only at hBound
    rw [hN] at hBound
    refine hBound.trans_eq ?_
    congr 2
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
    simp_rw [show ∀ e : LabelledEndpoints (b.withParticles j),
      canonicalSubperiodRemovedArcKernel b (b.particles - j) j v r (T.val⁻¹ - r) e * q ^ j *
        (∏ i, U (coldSingletonEndpoint (b.withParticles j) e i)) =
        q ^ j * (canonicalSubperiodRemovedArcKernel b (b.particles - j) j v r (T.val⁻¹ - r) e *
          (∏ i, U (coldSingletonEndpoint (b.withParticles j) e i))) from fun _ ↦ by ac_rfl]
    have hEnd (i : Fin j) : Measurable (fun e : LabelledEndpoints (b.withParticles j) ↦
        coldSingletonEndpoint (b.withParticles j) e i) :=
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply i).comp measurable_snd)
    have hIntegrand := (measurable_canonicalSubperiodRemovedArcKernel b (b.particles - j) j v r (T.val⁻¹ - r)).mul
      (Finset.measurable_fun_prod (Finset.univ : Finset (Fin j)) fun i _ ↦
        (measurable_coldSingletonLocalizedHeatTest b h hψ).comp (hEnd i))
    exact lintegral_const_mul _ hIntegrand
  exact lintegral_canonicalSubperiodArcDensity_expScore_le_of_geometricCoefficients b v T α r hr hShort
    hF hF₀ Y (fun j hj ↦ (hDeg j hj).trans (hCoeff j hj))

/-- The same normalized localized kernel controls visitor and irregularity moments.
The degree bound enters after applying the singleton majorant on each tested arm. -/
theorem coldNativeUpperSiteScoreMoment_le_of_kernel (b : Box) (v : Interaction) (T : Temperature)
    (r R : ℝ) (hr : 0 < r) (hShort : r < T.val⁻¹ / 2)
    {m : ℕ} (S : Finset (Child m)) (hS : S.Nonempty)
    {η : ℝ} (hη : 0 ≤ η) {E : Set (ConfigurationPath 1 b.side)} (hE : MeasurableSet E)
    (h : ℝ) {ψ : Torus b.side → ℝ} (hψ : Measurable ψ) (q : ℝ≥0∞) (Y : ℝ)
    (hMajor : ∀ e, bridgeEndpointKernel (b.withParticles 1) r
      (fun ω ↦ ENNReal.ofReal (Real.exp (coldNativeUpperSiteScore b S R η E ω) - 1)) e ≤
        q * coldSingletonLocalizedHeatTest b h ψ e)
    (hCoeff : ∀ j ≤ b.particles, canonicalColdCloseKernelCoefficient b v T r h ψ q j ≤
      ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp ((S.card : ℝ) * Y))) :
    coldNativeUpperSiteScoreMoment b v T r R S η E ≤
      ENNReal.ofReal (Real.exp ((S.card : ℝ) * (Y + Real.log 2))) := by
  have hF : Measurable (coldNativeUpperSiteScore b S R η E) :=
    measurable_testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap η hE
  have hF₀ := testedMeshVisitorWeight_nonneg S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap hη E
  have hSum := lintegral_canonicalSubperiodArcDensity_expScore_le_of_localizedKernel b v T r hr hShort
    hF hF₀ h hψ q ((S.card : ℝ) * Y) hMajor hCoeff
  refine hSum.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hCard : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
  rw [mul_add]
  linarith only [le_mul_of_one_le_left (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hCard]

/-- A smaller positive visitor tilt can be compensated by a larger finite cap. -/
theorem exists_coldNativeVisitorCap_of_tilt (Y : ℝ) {η : ℝ} (hη : 0 < η)
    {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∃ cap : ℕ, ∀ anchorCap visitorCap : ℕ, cap ≤ anchorCap → cap ≤ visitorCap →
      2 * ENNReal.ofReal (Real.exp (Y - η * (min anchorCap visitorCap + 1 : ℕ) / (2 * D))) ≤ p := by
  have hD : 0 < 2 * D := by positivity
  let x := Y - Real.log (p.toReal / 2)
  obtain ⟨cap, hCap⟩ := exists_nat_gt (x * (2 * D) / η)
  refine ⟨cap, fun anchorCap visitorCap hA hV ↦ two_mul_siteExp_le_of_le_log hp hp₁ ?_⟩
  have hMin : (cap : ℝ) ≤ (min anchorCap visitorCap + 1 : ℕ) := by
    exact_mod_cast (le_min hA hV).trans (Nat.le_succ _)
  have hBound := (div_le_iff₀ hη).mp (hCap.le.trans hMin)
  have hQuot : x ≤ η * (min anchorCap visitorCap + 1 : ℕ) / (2 * D) :=
    (le_div_iff₀ hD).mpr (by simpa only [mul_comm η] using hBound)
  dsimp only [x] at hQuot
  linarith only [hQuot]

section

variable (b : Box) (v : Interaction) (T : Temperature) {l r : ℝ}
  (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) (R regularity clearance : ℝ)
  (anchorCap visitorCap : ℕ)

local notation "Lift" => CanonicalSubperiodArmArray b
local notation "μ" => canonicalSubperiodLiftedMeasure b v T l hr
local notation "Fz" => canonicalSubperiodFreezeData b r R regularity clearance anchorCap visitorCap
local notation "visitor" => canonicalSubperiodSiteVisitorFailure b r R regularity clearance anchorCap visitorCap
local notation "irregular" => canonicalSubperiodSiteIrregularFailure b r R regularity clearance anchorCap visitorCap
local notation "close" => canonicalSubperiodSiteCloseFailure b r R regularity clearance anchorCap visitorCap
local notation "shortage" => canonicalSubperiodSiteShortageFailure b r R regularity clearance anchorCap visitorCap

include hl ht

private theorem coldNativeUpperSiteCount_le {m : ℕ} (S : Finset (Child m))
    (k : ℕ) {η : ℝ} (hη : 0 ≤ η) {E : Set (ConfigurationPath 1 b.side)} (hE : MeasurableSet E)
    {A : Set Lift} (hLocal : ∀ p ∈ A, ∀ i ∈ S, k ≤
      (canonicalSubperiodOutwardTestedVisitors b r R E (torusMeshCenter b.side i) p 0).card +
        (canonicalSubperiodOutwardTestedVisitors b r R E (torusMeshCenter b.side i) p 1).card)
    {Y : ℝ} (hMoment : coldNativeUpperSiteScoreMoment b v T r R S η E ≤
      ENNReal.ofReal (Real.exp ((S.card : ℝ) * Y))) :
    μ A ≤ 2 * ENNReal.ofReal (Real.exp ((S.card : ℝ) * (Y - η * k / (2 * D)))) := by
  let F := coldNativeUpperSiteScore b S R η E
  let x := (S.card : ℝ) * (η * k / (2 * D))
  let score (s : Fin 2) (p : Lift) := canonicalColdArcTotalScore b F (canonicalSubperiodOutwardArmPath b r s p)
  let H (s : Fin 2) : Set Lift := {p | x ≤ score s p}
  have hF : Measurable F := measurable_testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * R)
    coldNativeSiteOverlap η hE
  have hs (s : Fin 2) : μ (H s) ≤ ENNReal.ofReal (Real.exp ((S.card : ℝ) * (Y - η * k / (2 * D)))) := by
    rw [mul_sub]
    exact measure_canonicalNativeSubperiodOutwardScore_ge_le b v T hl hr ht s hF hMoment
  have hSub : A ⊆ H 0 ∪ H 1 := by
    intro p hp
    let C (i : Child m) (s : Fin 2) : ℝ :=
      (canonicalSubperiodOutwardTestedVisitors b r R E (torusMeshCenter b.side i) p s).card
    have hCount : (S.card : ℝ) * k ≤ ∑ i ∈ S, (C i 0 + C i 1) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi ↦ by have h := hLocal p hp i hi; dsimp only [C]; exact_mod_cast h
    have hScore (s : Fin 2) : score s p = (η / D) * ∑ i ∈ S, C i s :=
      sum_testedMeshVisitorWeight_eq S (torusMeshCenter b.side) (200 * R) coldNativeSiteOverlap η E
        (canonicalSubperiodOutwardArmPath b r s p)
    have hSum : 2 * x ≤ score 0 p + score 1 p := by
      rw [hScore 0, hScore 1, ← mul_add, ← Finset.sum_add_distrib]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hCount (div_nonneg hη (by positivity)))
      dsimp only [x]
      ring_nf
      exact le_rfl
    exact or_iff_not_imp_left.mpr (fun h ↦ by change ¬ x ≤ score 0 p at h; change x ≤ score 1 p; linarith)
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    ((add_le_add (hs 0) (hs 1)).trans_eq (two_mul _).symm))

/-- The actual visitor tail for either repulsive interaction uses a positive
one-arm tilt and the minimum of the two physical caps. -/
theorem coldNativeUpperVisitor_geometric {m : ℕ} (V : Finset GoodSiteWitness.Position)
    (hV : V.Nonempty) (hValid : ∀ w ∈ V, ∀ j, w j < m) {η Y : ℝ} (hη : 0 ≤ η)
    {p : ℝ≥0∞} (hBase : 2 * ENNReal.ofReal (Real.exp (Y - η * (min anchorCap visitorCap + 1 : ℕ) / (2 * D))) ≤ p)
    (hMoment : coldNativeUpperSiteScoreMoment b v T r R (subperiodWitnessSites V hValid) η univ ≤
      ENNReal.ofReal (Real.exp ((V.card : ℝ) * Y))) :
    μ {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) visitor x w} ≤ p ^ V.card := by
  let S := subperiodWitnessSites V hValid
  have hEvent : {p : Lift | ∀ w ∈ V, subperiodFineSiteTest (m := m) visitor p w} =
      {p : Lift | ∀ i ∈ S, visitor i p} := by
    ext p
    exact (forall_mem_subperiodWitnessSites_iff V hValid visitor p).symm
  rw [hEvent]
  have hSize : S.card = V.card := card_subperiodWitnessSites V hValid
  have hTail := coldNativeUpperSiteCount_le b v T hl hr ht R S (min anchorCap visitorCap + 1) hη
    MeasurableSet.univ (A := {p | ∀ i ∈ S, visitor i p})
    (fun p hp i hi ↦ (Nat.succ_le_of_lt (hp i hi)).trans
      (canonicalSubperiod_siteVisitors_card_le_outward b r R regularity clearance anchorCap visitorCap
        p (torusMeshCenter b.side i))) (by simpa only [hSize] using hMoment)
  rw [hSize] at hTail
  exact hTail.trans ((two_mul_coldSiteExp_le_pow (Finset.card_pos.mpr hV) _).trans (pow_le_pow_left' hBase _))

/-- The actual irregular-visitor tail uses the projected score only after each
lifted irregular visitor has been included in the projected exception. -/
theorem coldNativeUpperIrregular_geometric {m : ℕ} (V : Finset GoodSiteWitness.Position)
    (hV : V.Nonempty) (hValid : ∀ w ∈ V, ∀ j, w j < m) {η Y : ℝ} (hη : 0 ≤ η)
    {p : ℝ≥0∞} (hBase : 2 * ENNReal.ofReal (Real.exp (Y - η / (2 * D))) ≤ p)
    (hu : 0 < regularity) (hTime : ∀ j, goodSiteOscillationTime regularity j ≤ r)
    (hSide : ∀ j, goodSiteOscillationCutoff regularity j < b.side.val / 2)
    (hMoment : coldNativeUpperSiteScoreMoment b v T r R (subperiodWitnessSites V hValid) η
      (goodSiteProjectedIrregular b.side r regularity) ≤ ENNReal.ofReal (Real.exp ((V.card : ℝ) * Y))) :
    μ {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) irregular x w} ≤ p ^ V.card := by
  let S := subperiodWitnessSites V hValid
  let E := goodSiteProjectedIrregular b.side r regularity
  have hEvent : {p : Lift | ∀ w ∈ V, subperiodFineSiteTest (m := m) irregular p w} =
      {p : Lift | ∀ i ∈ S, irregular i p} := by
    ext p
    exact (forall_mem_subperiodWitnessSites_iff V hValid irregular p).symm
  rw [hEvent]
  have hSize : S.card = V.card := card_subperiodWitnessSites V hValid
  have hLocal (p : Lift) (hp : p ∈ {p : Lift | ∀ i ∈ S, irregular i p}) (i : Child m) (hi : i ∈ S) :
      1 ≤ (canonicalSubperiodOutwardTestedVisitors b r R E (torusMeshCenter b.side i) p 0).card +
        (canonicalSubperiodOutwardTestedVisitors b r R E (torusMeshCenter b.side i) p 1).card := by
    obtain ⟨⟨j, s⟩, hj, hBad⟩ := hp i hi
    have hVisit := canonicalSubperiod_pieceVisitsSite_outward b r R regularity clearance anchorCap visitorCap
      p (torusMeshCenter b.side i) j s ((Fz).mem_siteVisitors _ _ _ |>.mp hj)
    have hProj := canonicalSubperiod_pieceIrregular_mem_projected b r R regularity clearance anchorCap visitorCap
      hr hu hTime hSide p j s hBad
    let C (t : Fin 2) := canonicalSubperiodOutwardTestedVisitors b r R E (torusMeshCenter b.side i) p t
    have hMem : j ∈ C s := by
      simp only [C, canonicalSubperiodOutwardTestedVisitors, canonicalHalfTestedLabels, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨hProj, hVisit⟩
    have hOne : 1 ≤ (C s).card := Finset.card_pos.mpr ⟨j, hMem⟩
    change 1 ≤ (C 0).card + (C 1).card
    fin_cases s
    · exact hOne.trans (Nat.le_add_right _ _)
    · exact hOne.trans (Nat.le_add_left _ _)
  have hTail := coldNativeUpperSiteCount_le b v T hl hr ht R S 1 hη
    (measurableSet_goodSiteProjectedIrregular b.side r regularity) hLocal (by simpa only [hSize] using hMoment)
  rw [hSize, Nat.cast_one, mul_one] at hTail
  exact hTail.trans ((two_mul_coldSiteExp_le_pow (Finset.card_pos.mpr hV) _).trans (pow_le_pow_left' hBase _))

/-- The two physical path moments, proximity, and shortage yield the native
joint-site fields at a single common geometric base. -/
theorem canonicalSubperiodJointSiteBounds_of_nativeUpperMoments {m n L : ℕ} (hMesh : m = n * L)
    {period ζ quota ηV ηI YV YI : ℝ} {p : ℝ≥0∞} (hηV : 0 ≤ ηV) (hηI : 0 ≤ ηI)
    (hBaseV : 2 * ENNReal.ofReal (Real.exp (YV - ηV * (min anchorCap visitorCap + 1 : ℕ) / (2 * D))) ≤ p)
    (hBaseI : 2 * ENNReal.ofReal (Real.exp (YI - ηI / (2 * D))) ≤ p)
    (hu : 0 < regularity) (hTime : ∀ j, goodSiteOscillationTime regularity j ≤ r)
    (hSide : ∀ j, goodSiteOscillationCutoff regularity j < b.side.val / 2)
    (hMoments : ∀ (V : Finset GoodSiteWitness.Position) (hV : BalancedPeriodicSites n L period ζ V),
      let S := subperiodWitnessSites V (fun w hw j ↦ hMesh ▸ hV.2.1 w hw j)
      coldNativeUpperSiteScoreMoment b v T r R S ηV univ ≤ ENNReal.ofReal (Real.exp ((V.card : ℝ) * YV)) ∧
      coldNativeUpperSiteScoreMoment b v T r R S ηI (goodSiteProjectedIrregular b.side r regularity) ≤
        ENNReal.ofReal (Real.exp ((V.card : ℝ) * YI)))
    (hClose : ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L period ζ V → ∀ phase,
      μ {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) (close phase) x w} ≤ p ^ V.card)
    (hShortage : ∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L period ζ V →
      μ {x | ∀ w ∈ V, subperiodFineSiteTest (m := m) (shortage quota) x w} ≤ p ^ V.card) :
    CanonicalSubperiodJointSiteBounds b r R regularity clearance anchorCap visitorCap (m := m)
      μ n L period ζ quota p := by
  refine ⟨?_, ?_, hClose, hShortage⟩
  · intro V hV
    exact coldNativeUpperVisitor_geometric b v T hl hr ht R regularity clearance anchorCap visitorCap
      V hV.1 (fun w hw j ↦ hMesh ▸ hV.2.1 w hw j) hηV hBaseV (hMoments V hV).1
  · intro V hV
    exact coldNativeUpperIrregular_geometric b v T hl hr ht R regularity clearance anchorCap visitorCap
      V hV.1 (fun w hw j ↦ hMesh ▸ hV.2.1 w hw j) hηI hBaseI hu hTime hSide (hMoments V hV).2

end

end
end BoseEinstein
