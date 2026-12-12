import BoseEinstein.CanonicalSubperiodColdSiteReadout
import BoseEinstein.CanonicalMarkedColdVisitorEstimates
import BoseEinstein.CanonicalColdEligibleSupply

/-! # Joint visitor and regularity tails under the original terminal lift -/

namespace BoseEinstein

open MeasureTheory Set Filter GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.FreeVisits
open scoped ENNReal Classical

open private sum_testedMeshVisitorWeight_eq from BoseEinstein.CanonicalMarkedJointIrregularity
open private measure_exp_score_ge_le from BoseEinstein.CanonicalColdEligibleSupply

noncomputable section

set_option synthInstance.maxSize 512

/-- Sum of a physical one-piece score over the original particle labels on one side. -/
def canonicalColdArcTotalScore (b : Box) (F : ConfigurationPath 1 b.side → ℝ)
    (ω : ConfigurationPath b.particles b.side) : ℝ :=
  ∑ i, F (MarkedSegment.singleSegment ω i)

theorem measurable_canonicalColdArcTotalScore (b : Box) {F : ConfigurationPath 1 b.side → ℝ}
    (hF : Measurable F) : Measurable (canonicalColdArcTotalScore b F) :=
  Finset.measurable_fun_sum _ fun i _ ↦
    hF.comp (continuous_restrictConfigurationPath b (fun _ : Fin 1 ↦ i)).measurable

theorem canonicalColdArcTotalScore_relabel (b : Box) (F : ConfigurationPath 1 b.side → ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (ω : ConfigurationPath b.particles b.side) :
    canonicalColdArcTotalScore b F (relabelPath b σ ω) = canonicalColdArcTotalScore b F ω := by
  have h (i : Fin b.particles) :
      MarkedSegment.singleSegment (relabelPath b σ ω) i = MarkedSegment.singleSegment ω (σ i) := by
    apply ContinuousMap.ext
    intro t
    funext j
    change relabelPath b σ ω t i = ω t (σ i)
    rw [relabelPath_apply, relabelConfiguration_apply]
  unfold canonicalColdArcTotalScore
  simp_rw [h]
  exact Equiv.sum_comp σ fun i ↦ F (MarkedSegment.singleSegment ω i)

/-- Markov's inequality for a one-side score, with the moment taken under
the actual cold arc density using the complementary heat kernel. -/
theorem measure_canonicalSubperiodOutwardScore_ge_le
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) (s : Fin 2)
    {F : ConfigurationPath 1 b.side → ℝ} (hF : Measurable F) {x Y : ℝ}
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤
        ENNReal.ofReal (Real.exp Y)) :
    canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
      {p | x ≤ canonicalColdArcTotalScore b F (canonicalSubperiodOutwardArmPath b r s p)} ≤
        ENNReal.ofReal (Real.exp (Y - x)) := by
  let W : ConfigurationPath b.particles b.side → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))
  have hW : Measurable W := (measurable_canonicalColdArcTotalScore b hF).exp.ennreal_ofReal
  have hSym (σ : Equiv.Perm (Fin b.particles)) (ω : ConfigurationPath b.particles b.side) :
      W (relabelPath b σ ω) = W ω := by simp only [W, canonicalColdArcTotalScore_relabel]
  apply measure_exp_score_ge_le _
    ((measurable_canonicalColdArcTotalScore b hF).comp (measurable_canonicalSubperiodOutwardArmPath b r s))
  exact (lintegral_canonicalSubperiodLiftedMeasure_outwardArmPath_eq_coldArcDensity b a T hl hr ht s hW hSym).le.trans hMoment

variable (b : Box) (r radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "Lift" => CanonicalSubperiodArmArray b

/-- Count projected visitors satisfying an additional one-piece test, with
the same side label used by the actual physical lift. -/
def canonicalSubperiodOutwardTestedVisitors (E : Set (ConfigurationPath 1 b.side))
    (z : Torus b.side) (p : Lift) (s : Fin 2) : Finset (Fin b.particles) :=
  canonicalHalfTestedLabels b (E ∩ {ω | pathVisitsBall b.side (200 * radius) z 0 ω})
    (canonicalSubperiodOutwardArmPath b r s p)

theorem canonicalSubperiod_siteVisitors_card_le_outward (p : Lift) (z : Torus b.side) :
    ((D).siteVisitors (canonicalSubperiodFreezeSample b p) z).card ≤
      (canonicalSubperiodOutwardTestedVisitors b r radius univ z p 0).card +
        (canonicalSubperiodOutwardTestedVisitors b r radius univ z p 1).card := by
  let V (s : Fin 2) := canonicalSubperiodOutwardTestedVisitors b r radius univ z p s
  have hSub : (D).siteVisitors (canonicalSubperiodFreezeSample b p) z ⊆
      V 0 ×ˢ ({0} : Finset (Fin 2)) ∪ V 1 ×ˢ ({1} : Finset (Fin 2)) := by
    rintro ⟨i, s⟩ hj
    have h := canonicalSubperiod_pieceVisitsSite_outward b r radius regularity clearance anchorCap visitorCap
      p z i s ((D).mem_siteVisitors _ _ _ |>.mp hj)
    have hi : i ∈ V s := by
      simp only [V, canonicalSubperiodOutwardTestedVisitors, canonicalHalfTestedLabels, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_univ, Set.mem_ofPred_eq]
      exact h
    fin_cases s
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr ⟨hi, Finset.mem_singleton_self _⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr ⟨hi, Finset.mem_singleton_self _⟩))
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans_eq (by simp [V]))

set_option maxHeartbeats 1800000 in
private theorem measure_canonicalSubperiod_jointSiteCount_le
    (a : {a : ℝ // 0 < a}) (T : Temperature) {l : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    {m : ℕ} (S : Finset (Child m)) (center : Child m → Torus b.side)
    (q k : ℕ) {η : ℝ} (hη : 0 ≤ η)
    {E : Set (ConfigurationPath 1 b.side)} (hE : MeasurableSet E) {A : Set Lift}
    (hLocal : ∀ p ∈ A, ∀ i ∈ S, k ≤
      (canonicalSubperiodOutwardTestedVisitors b r radius E (center i) p 0).card +
        (canonicalSubperiodOutwardTestedVisitors b r radius E (center i) p 1).card)
    {Y : ℝ}
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b
      (testedMeshVisitorWeight S center (200 * radius) q η E) ω))
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤
        ENNReal.ofReal (Real.exp Y)) :
    canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr A ≤
      2 * ENNReal.ofReal (Real.exp (Y - (S.card : ℝ) *
        (η * k / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))))) := by
  let n : ℝ := (↑((2 * q + 1) ^ 3 : ℕ) : ℝ)
  let x := (S.card : ℝ) * (η * k / (2 * n))
  let W := testedMeshVisitorWeight S center (200 * radius) q η E
  let score (s : Fin 2) (p : Lift) := canonicalColdArcTotalScore b W (canonicalSubperiodOutwardArmPath b r s p)
  let H (s : Fin 2) : Set Lift := {p | x ≤ score s p}
  let μ := canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
  have hW : Measurable W := measurable_testedMeshVisitorWeight S center (200 * radius) q η hE
  have hs (s : Fin 2) : μ (H s) ≤ ENNReal.ofReal (Real.exp (Y - x)) :=
    measure_canonicalSubperiodOutwardScore_ge_le b a T hl hr ht s hW hMoment
  have hSub : A ⊆ H 0 ∪ H 1 := by
    intro p hp
    let C (i : Child m) (s : Fin 2) : ℝ :=
      (canonicalSubperiodOutwardTestedVisitors b r radius E (center i) p s).card
    have hCount : (S.card : ℝ) * k ≤ ∑ i ∈ S, (C i 0 + C i 1) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro i hi
      have h := hLocal p hp i hi
      dsimp only [C]
      exact_mod_cast h
    have hScore (s : Fin 2) : score s p = (η / n) * ∑ i ∈ S, C i s :=
      sum_testedMeshVisitorWeight_eq S center (200 * radius) q η E (canonicalSubperiodOutwardArmPath b r s p)
    have hSum : 2 * x ≤ score 0 p + score 1 p := by
      rw [hScore 0, hScore 1, ← mul_add, ← Finset.sum_add_distrib]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hCount (div_nonneg hη (by dsimp [n]; positivity)))
      dsimp only [x]
      ring_nf
      exact le_rfl
    exact or_iff_not_imp_left.mpr (fun h ↦ by change ¬ x ≤ score 0 p at h; change x ≤ score 1 p; linarith)
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    ((add_le_add (hs 0) (hs 1)).trans_eq (two_mul _).symm))

/-- Joint visitor failure of the actual lifted terminal site tests. -/
theorem measure_canonicalSubperiodSiteVisitorFailures_le_coldMoment
    (a : {a : ℝ // 0 < a}) (T : Temperature) {l : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    {m : ℕ} (S : Finset (Child m)) (q : ℕ) {η : ℝ} (hη : 0 ≤ η) {Y : ℝ}
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b
      (testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * radius) q η univ) ω))
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤
        ENNReal.ofReal (Real.exp Y)) :
    canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
      {p | ∀ i ∈ S, canonicalSubperiodSiteVisitorFailure b r radius regularity clearance anchorCap visitorCap i p} ≤
      2 * ENNReal.ofReal (Real.exp (Y - (S.card : ℝ) *
        (η * (min anchorCap visitorCap + 1 : ℕ) / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))))) := by
  exact measure_canonicalSubperiod_jointSiteCount_le b r radius a T hl hr ht S (torusMeshCenter b.side)
    q (min anchorCap visitorCap + 1) hη MeasurableSet.univ (A := {p | ∀ i ∈ S,
      canonicalSubperiodSiteVisitorFailure b r radius regularity clearance anchorCap visitorCap i p})
    (fun p hp i hi ↦ (Nat.succ_le_of_lt (hp i hi)).trans
      (canonicalSubperiod_siteVisitors_card_le_outward b r radius regularity clearance anchorCap visitorCap
        p (torusMeshCenter b.side i))) hMoment

/-- Joint lifted irregularity of the original physical terminal site tests. -/
theorem measure_canonicalSubperiodSiteIrregularFailures_le_coldMoment
    (a : {a : ℝ // 0 < a}) (T : Temperature) {l : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    (hu : 0 < regularity) (hTime : ∀ j, goodSiteOscillationTime regularity j ≤ r)
    (hSide : ∀ j, goodSiteOscillationCutoff regularity j < b.side.val / 2)
    {m : ℕ} (S : Finset (Child m)) (q : ℕ) {η : ℝ} (hη : 0 ≤ η) {Y : ℝ}
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b
      (testedMeshVisitorWeight S (torusMeshCenter b.side) (200 * radius) q η
        (goodSiteProjectedIrregular b.side r regularity)) ω))
      ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r)) ≤
        ENNReal.ofReal (Real.exp Y)) :
    canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
      {p | ∀ i ∈ S, canonicalSubperiodSiteIrregularFailure b r radius regularity clearance anchorCap visitorCap i p} ≤
      2 * ENNReal.ofReal (Real.exp (Y - (S.card : ℝ) *
        (η / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))))) := by
  have hE := measurableSet_goodSiteProjectedIrregular b.side r regularity
  have h := measure_canonicalSubperiod_jointSiteCount_le b r radius a T hl hr ht S (torusMeshCenter b.side)
    q 1 hη hE (A := {p | ∀ i ∈ S, canonicalSubperiodSiteIrregularFailure b r radius regularity
      clearance anchorCap visitorCap i p}) ?_ hMoment
  · simpa only [Nat.cast_one, mul_one] using h
  · intro p hp i hi
    obtain ⟨⟨j, s⟩, hj, hBad⟩ := hp i hi
    have hVisit := canonicalSubperiod_pieceVisitsSite_outward b r radius regularity clearance anchorCap visitorCap
      p (torusMeshCenter b.side i) j s ((D).mem_siteVisitors _ _ _ |>.mp hj)
    have hProj := canonicalSubperiod_pieceIrregular_mem_projected b r radius regularity clearance anchorCap visitorCap
      hr hu hTime hSide p j s hBad
    let C (t : Fin 2) := canonicalSubperiodOutwardTestedVisitors b r radius
      (goodSiteProjectedIrregular b.side r regularity) (torusMeshCenter b.side i) p t
    have hMem : j ∈ C s := by
      simp only [C, canonicalSubperiodOutwardTestedVisitors, canonicalHalfTestedLabels, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨hProj, hVisit⟩
    have hOne : 1 ≤ (C s).card := Finset.card_pos.mpr ⟨j, hMem⟩
    change 1 ≤ (C 0).card + (C 1).card
    fin_cases s
    · exact hOne.trans (Nat.le_add_right _ _)
    · exact hOne.trans (Nat.le_add_left _ _)

end
end BoseEinstein
