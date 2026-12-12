import BoseEinstein.CanonicalSubperiodColdScoreMoments

/-! # Physical cold site tails in the natural witness coordinates -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

/-- The same balanced witness leaves, viewed as fine-mesh cells. -/
def subperiodWitnessSites {m : ℕ} (V : Finset GoodSiteWitness.Position)
    (hValid : ∀ w ∈ V, ∀ j, w j < m) : Finset (Child m) :=
  V.attach.map ⟨fun w j ↦ ⟨w.val j, hValid w.val w.property j⟩, by
    intro w z h
    apply Subtype.ext
    funext j
    exact congrArg (fun i : Child m ↦ (i j).val) h⟩

@[simp] theorem card_subperiodWitnessSites {m : ℕ} (V : Finset GoodSiteWitness.Position)
    (hValid : ∀ w ∈ V, ∀ j, w j < m) : (subperiodWitnessSites V hValid).card = V.card := by
  simp [subperiodWitnessSites]

theorem forall_mem_subperiodWitnessSites_iff {Ω : Type*} {m : ℕ}
    (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
    (test : Child m → Ω → Prop) (p : Ω) :
    (∀ i ∈ subperiodWitnessSites V hValid, test i p) ↔ ∀ w ∈ V, subperiodFineSiteTest test p w := by
  constructor
  · intro h w hw
    let i : Child m := fun j ↦ ⟨w j, hValid w hw j⟩
    have hi : i ∈ subperiodWitnessSites V hValid := Finset.mem_map.mpr ⟨⟨w, hw⟩, by simp, rfl⟩
    exact (subperiodFineSiteTest_of_site test p i).2 (h i hi)
  · intro h i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hi
    exact (subperiodFineSiteTest_of_site test p _).1 (h w.val w.property)

private theorem two_mul_coldSiteExp_le_pow {n : ℕ} (hn : 0 < n) (y : ℝ) :
    2 * ENNReal.ofReal (Real.exp ((n : ℝ) * y)) ≤ (2 * ENNReal.ofReal (Real.exp y)) ^ n := by
  rw [mul_pow, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
  exact mul_le_mul' (by simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    (Nat.succ_le_of_lt hn))) le_rfl

variable (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) {l r : ℝ}
  (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "Lift" => CanonicalSubperiodArmArray b
local notation "μ" => canonicalSubperiodLiftedMeasure b (Interaction.hardSphere a) T l hr
local notation "ν" => Measure.withDensity (freePathLaw b.particles b.side r) (canonicalColdArcDensity b a T r)
local notation "visitor" => canonicalSubperiodSiteVisitorFailure b r radius regularity clearance anchorCap visitorCap
local notation "irregular" => canonicalSubperiodSiteIrregularFailure b r radius regularity clearance anchorCap visitorCap

include hl ht

/-- Visitor failure in the coordinates used by the balanced witness theorem.
The same statement applies directly to a balanced list in an `n * L`
mesh, using its nonempty and in-range fields. -/
theorem measure_subperiodWitness_visitorFailure_le_coldMoment {m : ℕ}
    (V : Finset GoodSiteWitness.Position) (hV : V.Nonempty) (hValid : ∀ w ∈ V, ∀ j, w j < m)
    (q : ℕ) {η : ℝ} (hη : 0 ≤ η) (Y : ℝ)
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b
      (testedMeshVisitorWeight (subperiodWitnessSites V hValid) (torusMeshCenter b.side) (200 * radius) q η univ) ω)) ∂ν) ≤
        ENNReal.ofReal (Real.exp ((V.card : ℝ) * Y))) :
    μ {p | ∀ w ∈ V, subperiodFineSiteTest (m := m) visitor p w} ≤
      (2 * ENNReal.ofReal (Real.exp (Y -
        η * (min anchorCap visitorCap + 1 : ℕ) / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))))) ^ V.card := by
  let S := subperiodWitnessSites V hValid
  have hEvent : {p : Lift | ∀ w ∈ V, subperiodFineSiteTest (m := m) visitor p w} =
      {p : Lift | ∀ i ∈ S, visitor i p} := by
    ext p
    exact (forall_mem_subperiodWitnessSites_iff V hValid visitor p).symm
  rw [hEvent]
  have hTail := measure_canonicalSubperiodSiteVisitorFailures_le_coldMoment b r radius regularity clearance
    anchorCap visitorCap a T hl hr ht S q hη hMoment
  have hSize : S.card = V.card := card_subperiodWitnessSites V hValid
  refine hTail.trans ?_
  rw [hSize, ← mul_sub]
  exact two_mul_coldSiteExp_le_pow (Finset.card_pos.mpr hV) _

/-- Lifted irregularity failure in the coordinates used by the balanced
witness theorem, with the smaller projected exceptional moment. -/
theorem measure_subperiodWitness_irregularFailure_le_coldMoment {m : ℕ}
    (V : Finset GoodSiteWitness.Position) (hV : V.Nonempty) (hValid : ∀ w ∈ V, ∀ j, w j < m)
    (q : ℕ) {η : ℝ} (hη : 0 ≤ η) (Y : ℝ)
    (hu : 0 < regularity) (hTime : ∀ j, goodSiteOscillationTime regularity j ≤ r)
    (hSide : ∀ j, goodSiteOscillationCutoff regularity j < b.side.val / 2)
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b
      (testedMeshVisitorWeight (subperiodWitnessSites V hValid) (torusMeshCenter b.side) (200 * radius) q η
        (goodSiteProjectedIrregular b.side r regularity)) ω)) ∂ν) ≤ ENNReal.ofReal (Real.exp ((V.card : ℝ) * Y))) :
    μ {p | ∀ w ∈ V, subperiodFineSiteTest (m := m) irregular p w} ≤
      (2 * ENNReal.ofReal (Real.exp (Y - η / (2 * (↑((2 * q + 1) ^ 3 : ℕ) : ℝ))))) ^ V.card := by
  let S := subperiodWitnessSites V hValid
  have hEvent : {p : Lift | ∀ w ∈ V, subperiodFineSiteTest (m := m) irregular p w} =
      {p : Lift | ∀ i ∈ S, irregular i p} := by
    ext p
    exact (forall_mem_subperiodWitnessSites_iff V hValid irregular p).symm
  rw [hEvent]
  have hTail := measure_canonicalSubperiodSiteIrregularFailures_le_coldMoment b r radius regularity clearance
    anchorCap visitorCap a T hl hr ht hu hTime hSide S q hη hMoment
  have hSize : S.card = V.card := card_subperiodWitnessSites V hValid
  refine hTail.trans ?_
  rw [hSize, ← mul_sub]
  exact two_mul_coldSiteExp_le_pow (Finset.card_pos.mpr hV) _

end
end BoseEinstein
