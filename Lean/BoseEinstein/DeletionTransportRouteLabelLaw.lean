import BoseEinstein.CondensateProofScalesFine
import BoseEinstein.DeletionTransportEndpointIntensity
import BoseEinstein.DeletionTransportSecondMoment

/-!
# Label choices along two accepted routes

After fixing the common deleted label, choices at the remaining shared sites
are independent. The overlap count is the number of matches at those sites.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- In the whole-period branch the actual odd number of periods gives a
marking mass of order at least the fine-site side. -/
theorem deletionMarkingScale_wholePeriod {η β βmin t₀ r : ℝ}
    (hη : 0 < η) (hβmin : 0 < βmin) (hβ : βmin ≤ β)
    (ht₀ : 0 < t₀) (hr : 0 < r) (hShort : β ≤ t₀ * r ^ 2) :
    let P : ℕ := 2 * ⌊t₀ * r ^ 2 / β⌋₊ + 1
    (η * βmin / (3 * t₀)) * r ≤ (η / (P : ℝ)) * r ^ 3 := by
  intro P
  have hP : 0 < (P : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hDuration : (P : ℝ) * β ≤ 3 * (t₀ * r ^ 2) :=
    (condensate_odd_segment_duration (hβmin.trans_le hβ) hShort).2.2
  have hCap : (P : ℝ) ≤ (3 * t₀ * r ^ 2) / βmin := by
    apply (le_div_iff₀ hβmin).2
    exact (mul_le_mul_of_nonneg_left hβ hP.le).trans (by simpa only [mul_assoc] using hDuration)
  calc
    _ = η * r ^ 3 / ((3 * t₀ * r ^ 2) / βmin) := by
      field_simp [ht₀.ne', hr.ne', hβmin.ne']
    _ ≤ η * r ^ 3 / (P : ℝ) := div_le_div_of_nonneg_left (by positivity) hP hCap
    _ = _ := by ring

/-- In the subperiod branch the marking rate is one. -/
theorem deletionMarkingScale_subperiod {r : ℝ} (hr : 1 ≤ r) : r ≤ r ^ 3 := by
  calc
    r = r * 1 := (mul_one r).symm
    _ ≤ r * (r * r) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hr hr) (zero_le_one.trans hr)
    _ = r ^ 3 := by ring

/-- With at least `a * α * r³ / 2` eligible labels, the interior uniform
selection has each one-label probability at most `2 / (a * c * r)`. -/
theorem deletionInteriorLabelProbability_le {A : Type*} (S : Finset A)
    {a α r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c)
    (hScale : c * r ≤ α * r ^ 3) (hGood : a * α * r ^ 3 / 2 ≤ (S.card : ℝ)) :
    (S.card : ℝ)⁻¹ ≤ (2 / (a * c)) / r := by
  have hLower : a * c * r / 2 ≤ (S.card : ℝ) := by
    apply le_trans _ hGood
    have h := mul_le_mul_of_nonneg_left hScale ha.le
    linarith only [show a * c * r ≤ a * α * r ^ 3 by simpa only [mul_assoc] using h]
  calc
    _ ≤ (a * c * r / 2)⁻¹ := inv_anti₀ (by positivity) hLower
    _ = _ := by rw [inv_div, div_div, mul_assoc a c r, ← mul_assoc]

section TerminalSelection

variable {X A : Type*} [MeasurableSpace X] [DecidableEq A] (μ : Measure X)

/-- Select a terminal label proportionally to its unary mass in the terminal cube. -/
def deletionEndpointLabelLaw (S : Finset A) (T : Set X) (f : A → X → ℝ)
    (hMass : 0 < ∑ i ∈ S, ∫ x in T, f i x ∂μ)
    (hNonneg : ∀ i ∈ S, 0 ≤ ∫ x in T, f i x ∂μ) : PMF A :=
  PMF.ofFinset (fun i ↦ ENNReal.ofReal (deletionEndpointLabelProbability (μ := μ) S T f i)) S (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ by
      simpa only [deletionEndpointLabelProbability, ite_eq_left hi] using
        div_nonneg (hNonneg i hi) hMass.le)]
    have hSum : (∑ i ∈ S, deletionEndpointLabelProbability (μ := μ) S T f i) = 1 := by
      calc
        _ = ∑ i ∈ S, (∫ x in T, f i x ∂μ) / ∑ j ∈ S, ∫ x in T, f j x ∂μ :=
          Finset.sum_congr rfl fun i hi ↦ by simp only [deletionEndpointLabelProbability, ite_eq_left hi]
        _ = _ := by rw [← Finset.sum_div, div_self hMass.ne']
    rw [hSum, ENNReal.ofReal_one]) (fun i hi ↦ by simp [deletionEndpointLabelProbability, hi])

theorem support_deletionEndpointLabelLaw_subset (S : Finset A) (T : Set X) (f : A → X → ℝ)
    (hMass : 0 < ∑ i ∈ S, ∫ x in T, f i x ∂μ)
    (hNonneg : ∀ i ∈ S, 0 ≤ ∫ x in T, f i x ∂μ) :
    (deletionEndpointLabelLaw μ S T f hMass hNonneg).support ⊆ (S : Set A) := by
  rw [deletionEndpointLabelLaw, PMF.support_ofFinset]
  exact Set.inter_subset_left

theorem deletionEndpointLabelLaw_real_singleton [MeasurableSpace A] [MeasurableSingletonClass A]
    (S : Finset A) (T : Set X) (f : A → X → ℝ)
    (hMass : 0 < ∑ i ∈ S, ∫ x in T, f i x ∂μ)
    (hNonneg : ∀ i ∈ S, 0 ≤ ∫ x in T, f i x ∂μ) (i : A) :
    (deletionEndpointLabelLaw μ S T f hMass hNonneg).toMeasure.real {i} =
      deletionEndpointLabelProbability (μ := μ) S T f i := by
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    deletionEndpointLabelLaw, PMF.ofFinset_apply, ENNReal.toReal_ofReal]
  by_cases hi : i ∈ S
  · simpa only [deletionEndpointLabelProbability, ite_eq_left hi] using div_nonneg (hNonneg i hi) hMass.le
  · simp [deletionEndpointLabelProbability, hi]

/-- Lower terminal intensity and the marking scale give the atom cap for
the actual weighted endpoint selection. -/
theorem deletionEndpointLabelLaw_atom_le [MeasurableSpace A] [MeasurableSingletonClass A]
    [IsFiniteMeasure μ] (S : Finset A) (T : Set X) (f : A → X → ℝ)
    (hMass : 0 < ∑ i ∈ S, ∫ x in T, f i x ∂μ)
    (hNonneg : ∀ i ∈ S, 0 ≤ ∫ x in T, f i x ∂μ)
    {α r c G δ : ℝ} (hα : 0 < α) (hr : 0 < r) (hc : 0 < c) (hG : 0 ≤ G) (hδ : 0 < δ)
    (hT : 0 < μ.real T) (hScale : c * r ≤ α * r ^ 3)
    (hf : ∀ i ∈ S, Integrable (f i) μ)
    (hUpper : ∀ i ∈ S, ∀ᵐ x ∂μ, f i x ≤ G / r ^ 3)
    (hIntensity : δ / 2 ≤ deletionEndpointIntensity (μ := μ) S T α f) (i : A) :
    (deletionEndpointLabelLaw μ S T f hMass hNonneg).toMeasure.real {i} ≤ (2 * G / (δ * c)) / r := by
  rw [deletionEndpointLabelLaw_real_singleton]
  exact deletionEndpointLabelProbability_le S T f hα hr hc hG hδ hT hScale hf hUpper hIntensity i

end TerminalSelection

/-- The actual uniform interior law has the inverse-side atom bound. -/
theorem deletionInteriorLabelLaw_atom_le {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (S : Finset A) (hS : S.Nonempty) {a α r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c)
    (hScale : c * r ≤ α * r ^ 3) (hGood : a * α * r ^ 3 / 2 ≤ (S.card : ℝ)) (i : A) :
    (PMF.uniformOfFinset S hS).toMeasure.real {i} ≤ (2 / (a * c)) / r := by
  classical
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  by_cases hi : i ∈ S
  · simpa only [PMF.uniformOfFinset_apply_of_mem hS hi, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      using deletionInteriorLabelProbability_le S ha hr hc hScale hGood
  · rw [PMF.uniformOfFinset_apply_of_notMem hS hi, ENNReal.toReal_zero]
    positivity

/-- A common label of the two routes must have been chosen at the same site.
Erasing the conditioned label corresponds to erasing its site. -/
theorem deletionNoninitialCommonLabels_card_eq_sharedMatches
    {A J : Type*} [DecidableEq A] [DecidableEq J] (S T : Finset J) (initial : J)
    (ℓ k : J → A) (home : A → J)
    (hℓ : ∀ j ∈ S, home (ℓ j) = j) (hk : ∀ j ∈ T, home (k j) = j)
    (hinitial : initial ∈ S) :
    ((S.image ℓ ∩ T.image k).erase (ℓ initial)).card =
      (((S ∩ T).erase initial).filter fun j ↦ ℓ j = k j).card := by
  let matched := ((S ∩ T).erase initial).filter fun j ↦ ℓ j = k j
  have hImage : (S.image ℓ ∩ T.image k).erase (ℓ initial) = matched.image ℓ := by
    ext a
    constructor
    · intro ha
      obtain ⟨hNot, hBoth⟩ := Finset.mem_erase.mp ha
      obtain ⟨hℓa, hka⟩ := Finset.mem_inter.mp hBoth
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hℓa
      obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hka
      have hxy : y = x := (hk y hy).symm.trans ((congrArg home hEq).trans (hℓ x hx))
      subst y
      have hx₀ : x ≠ initial := fun h ↦ hNot (congrArg ℓ h)
      exact Finset.mem_image.mpr ⟨x,
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx₀, Finset.mem_inter.mpr ⟨hx, hy⟩⟩, hEq.symm⟩, rfl⟩
    · intro ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hSite, hEq⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx₀, hxBoth⟩ := Finset.mem_erase.mp hSite
      obtain ⟨hxS, hxT⟩ := Finset.mem_inter.mp hxBoth
      have hNot : ℓ x ≠ ℓ initial := fun h ↦ hx₀
        ((hℓ x hxS).symm.trans ((congrArg home h).trans (hℓ initial hinitial)))
      exact Finset.mem_erase.mpr ⟨hNot, Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem ℓ hxS, Finset.mem_image.mpr ⟨x, hxT, hEq.symm⟩⟩⟩
  rw [hImage]
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  have haS := (Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)).1
  have hbS := (Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1)).1
  exact (hℓ a haS).symm.trans ((congrArg home h).trans (hℓ b hbS))

variable {A J : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A finite selection supported at one site chooses a label from that site almost surely. -/
theorem ae_deletionSiteLabel_home (p : PMF A) (home : A → J) (j : J)
    (h : ∀ a ∈ p.support, home a = j) : ∀ᵐ a ∂p.toMeasure, home a = j := by
  apply ae_iff.2
  refine (p.toMeasure_apply_eq_zero_iff ((Set.to_countable _).measurableSet)).2 ?_
  exact Set.disjoint_left.2 fun a ha hn ↦ hn (h a ha)

omit [Fintype A] [MeasurableSingletonClass A] in
/-- A sitewise product of laws supported at the correct homes chooses
all its route labels at those homes simultaneously. -/
theorem ae_deletionRouteChoices_home [Fintype J]
    (μ ν : J → Measure A) [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (P Q : Finset J) (home : A → J)
    (hμ : ∀ j ∈ P, ∀ᵐ a ∂μ j, home a = j) (hν : ∀ j ∈ Q, ∀ᵐ a ∂ν j, home a = j) :
    ∀ᵐ z ∂(Measure.pi fun j ↦ (μ j).prod (ν j)),
      (∀ j ∈ P, home (z j).1 = j) ∧ ∀ j ∈ Q, home (z j).2 = j := by
  have hEval (j : J) := measurePreserving_eval (fun j ↦ (μ j).prod (ν j)) j
  refine (ae_all_iff.2 fun j ↦ ?_).and (ae_all_iff.2 fun j ↦ ?_)
  · by_cases hj : j ∈ P
    · have hFst := (measurePreserving_fst (μ := μ j) (ν := ν j)).comp (hEval j)
      exact (hFst.quasiMeasurePreserving.ae (hμ j hj)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hj h).elim
  · by_cases hj : j ∈ Q
    · have hSnd := (measurePreserving_snd (μ := μ j) (ν := ν j)).comp (hEval j)
      exact (hSnd.quasiMeasurePreserving.ae (hν j hj)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hj h).elim

/-- Independent one-site label laws coincide with probability at most the
largest atom of the second law. -/
theorem deletionLabelCoincidence_probability_le (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {q : ℝ} (hq : 0 ≤ q)
    (hAtom : ∀ a, ν.real {a} ≤ q) : (μ.prod ν).real {p | p.1 = p.2} ≤ q := by
  let diagonal : Set (A × A) := {p | p.1 = p.2}
  have hDiag : MeasurableSet diagonal := (Set.to_countable diagonal).measurableSet
  have hSection (a : A) : Prod.mk a ⁻¹' diagonal = {a} := by
    ext b
    simp [diagonal, eq_comm]
  have hCap (a : A) : ν {a} ≤ ENNReal.ofReal q := by
    have h := ENNReal.ofReal_le_ofReal (hAtom a)
    rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν _)] at h
  have hLe : (μ.prod ν) diagonal ≤ ENNReal.ofReal q := by
    rw [Measure.prod_apply hDiag]
    simp_rw [hSection]
    exact (lintegral_mono hCap).trans_eq (by simp)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe).trans_eq (ENNReal.toReal_ofReal hq)

/-- The two draws choose independent pairs of labels at the shared sites. -/
def deletionRouteLabelMatch (j : J) : Set (J → A × A) := {z | (z j).1 = (z j).2}

/-- Every prescribed set of shared-site matches costs one atom bound per site. -/
theorem deletionRouteLabelMatches_joint_le [Fintype J]
    (μ ν : J → Measure A) [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (T : Finset J) {q : ℝ} (hq : 0 ≤ q) (hAtom : ∀ j ∈ T, ∀ a, (ν j).real {a} ≤ q) :
    (Measure.pi fun j ↦ (μ j).prod (ν j)).real (⋂ j ∈ T, deletionRouteLabelMatch (A := A) j) ≤
      q ^ T.card := by
  classical
  let R := fun j : J ↦ if j ∈ T then {p : A × A | p.1 = p.2} else univ
  have hEvent : (⋂ j ∈ T, deletionRouteLabelMatch (A := A) j) = univ.pi R := by
    ext z
    simp only [mem_iInter, mem_univ_pi, deletionRouteLabelMatch, mem_ofPred_eq, R]
    exact ⟨fun h j ↦ by by_cases hj : j ∈ T <;> simp [hj, h],
      fun h j hj ↦ by simpa only [ite_eq_left hj, mem_ofPred_eq] using h j⟩
  rw [hEvent, Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
  calc
    _ ≤ ∏ j : J, if j ∈ T then q else 1 := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg)
      intro j _
      by_cases hj : j ∈ T
      · simpa only [R, ite_eq_left hj, Measure.real_def] using
          deletionLabelCoincidence_probability_le (μ j) (ν j) hq (hAtom j hj)
      · simp [R, hj]
    _ = _ := by rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]

/-- For independent site laws with atom cap `q`, the finite Gibbs overlap
bound averages to the exponential bound in the route encounter count. -/
theorem labelAveragedDeletionOverlap_le_of_independentChoices [Fintype J]
    (μ ν : J → Measure A) [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (S : Finset J) {q G c : ℝ} (hq : 0 ≤ q) (hG : 1 ≤ G) {I : ℕ} (hCard : S.card ≤ I)
    (hAtom : ∀ j ∈ S, ∀ a, (ν j).real {a} ≤ q) {C : (J → A × A) → ℝ} :
    let ρ := Measure.pi fun j ↦ (μ j).prod (ν j)
    (∀ᵐ z ∂ρ, C z ≤ Real.exp (c * I) * G ^ coincidenceCount S deletionRouteLabelMatch z) →
    (∫ z, C z ∂ρ) ≤ Real.exp ((c + q * (G - 1)) * I) := by
  intro ρ hBound
  exact labelAveragedDeletionOverlap_le S deletionRouteLabelMatch
    (fun j ↦ (Set.to_countable (deletionRouteLabelMatch (A := A) j)).measurableSet)
    hq hG hCard (fun T hT ↦ deletionRouteLabelMatches_joint_le μ ν T hq (fun j hj ↦ hAtom j (hT hj)))
    Integrable.of_finite Measurable.of_discrete.aestronglyMeasurable hBound

/-- A pairwise overlap priced by common noninitial labels averages to one
encounter exponent for the two fixed routes. Labels at the initial site
or at sites used by only one route need no atom cap. -/
theorem labelAveragedDeletionOverlap_le_of_routeChoices [DecidableEq A] [Fintype J] [DecidableEq J]
    (μ ν : J → Measure A) [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (P Q : Finset J) (initial : J) (hinitial : initial ∈ P) (home : A → J)
    {q G c : ℝ} (hq : 0 ≤ q) (hG : 1 ≤ G) {I : ℕ} (hCard : ((P ∩ Q).erase initial).card ≤ I)
    (hAtom : ∀ j ∈ (P ∩ Q).erase initial, ∀ a, (ν j).real {a} ≤ q)
    {C : (J → A × A) → ℝ} :
    let ρ := Measure.pi fun j ↦ (μ j).prod (ν j)
    let common (z : J → A × A) := (P.image (fun j ↦ (z j).1) ∩ Q.image (fun j ↦ (z j).2)).erase (z initial).1
    (∀ᵐ z ∂ρ, (∀ j ∈ P, home (z j).1 = j) ∧ (∀ j ∈ Q, home (z j).2 = j)) →
    (∀ᵐ z ∂ρ, C z ≤ Real.exp (c * I) * G ^ (common z).card) →
    (∫ z, C z ∂ρ) ≤ Real.exp ((c + q * (G - 1)) * I) := by
  classical
  intro ρ common hHome hBound
  apply labelAveragedDeletionOverlap_le_of_independentChoices μ ν _ hq hG hCard hAtom
  filter_upwards [hHome, hBound] with z hz hCalc
  have hCount := deletionNoninitialCommonLabels_card_eq_sharedMatches P Q initial
    (fun j ↦ (z j).1) (fun j ↦ (z j).2) home hz.1 hz.2 hinitial
  have hMatch : (common z).card = coincidenceCount ((P ∩ Q).erase initial) deletionRouteLabelMatch z := by
    rw [hCount]
    unfold coincidenceCount
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j _
    rfl
  simpa only [← hMatch] using hCalc

end
end BoseEinstein
