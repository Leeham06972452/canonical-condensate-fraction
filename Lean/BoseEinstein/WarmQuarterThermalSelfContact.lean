import BoseEinstein.WarmQuarterThermalPressure

/-! Localizing the independent self-contact error of a restored thermal cycle. -/

namespace BoseEinstein

open Classical Filter MeasureTheory Set ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.PathCutoff
open scoped ENNReal Topology

noncomputable section

private def warmQuarterThermalSelfContact (b : Box) (v : Interaction) (t : ℝ) (n : ℕ) :
    Set (LoopPathSample (b.withParticles (n + 1))) :=
  (fun γ ↦ ((default : CanonicalLoopSample (b.withParticles 0)), γ)) ⁻¹'
    (separatedBathAndCycle b v t 0 (n + 1))ᶜ

/-- The remaining bath contact loss keeps only proposals with the root in
the probe and with no equal-phase self-contact. -/
def warmQuarterThermalBathContactLoss (b : Box) (v : Interaction) (T : Temperature)
    (A : Set (Torus b.side)) (n : ℕ) :
    Set (CanonicalLoopSample (b.withParticles (b.particles - (n + 1))) ×
      LoopPathSample (b.withParticles (n + 1))) :=
  warmQuarterCycleInsertionLoss b v T A n ∩
    (Prod.snd ⁻¹' warmQuarterThermalSelfContact b v (T.val⁻¹ / 2) n)ᶜ

/-- The self-contact error of a zero-winding cycle is independent of its
uniform root. Localizing the root costs exactly the observation volume. -/
theorem warmQuarter_zeroWindingCycle_localSelfContact_le (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {A : Set (Torus b.side)} (hA : MeasurableSet A) (n : ℕ) :
    let k := n + 1
    (zeroWindingCycleLaw b t (Nat.succ_pos n))
      ((closedCycleRootPosition (b.withParticles k) 0 ⁻¹' A) ∩ warmQuarterThermalSelfContact b v t n) ≤
      (uniformInsertedRoot b.side) A *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
          Bridge.law (pinnedBridgeTorusContact b.side ((2 * k : ℕ) * t) (confinementRange v) i j) := by
  intro k
  let B := b.withParticles k
  let N := (uniformInsertedRoot b.side).prod Bridge.law
  let F := zeroWindingCycleSample b t (Nat.succ_pos n)
  let E := (closedCycleRootPosition B 0 ⁻¹' A) ∩ warmQuarterThermalSelfContact b v t n
  let C (i j : Fin k) := pinnedBridgeTorusContact b.side ((2 * k : ℕ) * t) (confinementRange v) i j
  have hF : Measurable F := measurable_zeroWindingCycleSample b t (Nat.succ_pos n)
  have hE : MeasurableSet E := (measurable_closedCycleRootPosition B 0 hA).inter
    ((measurable_const.prodMk measurable_id)
      (measurableSet_separatedBathAndCycle b v t 0 k).compl)
  change (N.map F) E ≤ _
  rw [Measure.map_apply hF hE]
  have hEnd : ∀ᵐ β : Bridge.Noise ∂Bridge.law, ∀ a : Fin 3, β a 0 = 0 ∧ β a 1 = 0 :=
    ae_all_iff.mpr fun a ↦
      (measurePreserving_eval (fun _ : Fin 3 ↦ bridgeLaw) a).quasiMeasurePreserving.ae bridge_endpoints
  have hCover : N (F ⁻¹' E) ≤ N (A ×ˢ ⋃ i : Fin k, ⋃ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), C i j) := by
    apply measure_mono_ae
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hEnd] with p hp h
    have hRoot : closedCycleRootPosition B 0 (F p) = p.1 := by
      funext a
      change zeroWindingCyclePos b t k p.1 p.2 (meshTime (cycleEvenIdx (0 : Fin k)) 0) a = p.1 a
      have hTime : meshTime (cycleEvenIdx (0 : Fin k)) 0 = 0 := by
        apply Subtype.ext
        simp [meshTime, cycleEvenIdx]
      rw [hTime]
      simp [zeroWindingCyclePos, (hp a).1]
    refine ⟨hRoot ▸ h.1, ?_⟩
    have hSelf := h.2
    change ((default : CanonicalLoopSample (b.withParticles 0)), F p) ∉
      separatedBathAndCycle b v t 0 k at hSelf
    unfold separatedBathAndCycle at hSelf
    change ¬ (_ ∧ _) at hSelf
    simp only [IsEmpty.forall_iff, implies_true, true_and, not_forall, not_lt, not_and_or] at hSelf
    obtain ⟨u, i, j, hlt, hHit⟩ := hSelf
    refine mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩⟩
    apply selfContact_mem_pinnedBridgeTorusContact b t (confinementRange v) p.1 p.2 i j u
    rcases hHit with h₁ | h₂
    · left
      rw [← zeroWindingCycleSample_branch1_path b ht (Nat.succ_pos n) p u i,
        ← zeroWindingCycleSample_branch1_path b ht (Nat.succ_pos n) p u j]
      exact h₁
    · right
      rw [← zeroWindingCycleSample_branch2_path b ht (Nat.succ_pos n) p hp u i,
        ← zeroWindingCycleSample_branch2_path b ht (Nat.succ_pos n) p hp u j]
      exact h₂
  refine hCover.trans ?_
  rw [show N = (uniformInsertedRoot b.side).prod Bridge.law from rfl, Measure.prod_prod]
  apply mul_le_mul' le_rfl
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  exact Finset.sum_le_sum fun i _ ↦ measure_biUnion_finset_le _ _

/-- The physical local thermal insertion loss is bounded by its bath part
plus the independent self-contact probability times the exact root mass. -/
theorem warmQuarterCycleInsertion_loss_le_bath_add_self (b : Box) (v : Interaction)
    (T : Temperature) {A D : Set (Torus b.side)} (hA : MeasurableSet A) (hD : MeasurableSet D)
    (strength : ℝ) (n : ℕ)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T) :
    let k := n + 1
    let t := T.val⁻¹ / 2
    let P := warmQuarterCycleProposalLaw b v T D strength n
    P (warmQuarterCycleInsertionLoss b v T A n) ≤
      P (warmQuarterThermalBathContactLoss b v T A n) + (uniformInsertedRoot b.side) A *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
          Bridge.law (pinnedBridgeTorusContact b.side ((2 * k : ℕ) * t) (confinementRange v) i j) := by
  intro k t P
  let B := b.withParticles (b.particles - k)
  let f : Torus b.side → ℝ := D.indicator 1
  let M := canonicalStaticFieldTiltedLaw B v T f (-strength)
  let ν := zeroWindingCycleLaw b t (Nat.succ_pos n)
  let E := closedCycleRootPosition (b.withParticles k) 0 ⁻¹' A ∩ warmQuarterThermalSelfContact b v t n
  let L := warmQuarterCycleInsertionLoss b v T A n
  let C := warmQuarterThermalBathContactLoss b v T A n
  have hf : Measurable f := measurable_const.indicator hD
  have hF (x : Torus b.side) : |f x| ≤ 1 := by by_cases hx : x ∈ D <;> simp [f, hx]
  let _ := isProbabilityMeasure_canonicalLoopMeasure B v T hBath
  let _ : IsProbabilityMeasure M := isProbabilityMeasure_staticFieldTiltedLaw _
    (measurable_canonicalStaticFieldOccupation B T hf) (abs_canonicalStaticFieldOccupation_le B T hF) _
  have hCover : L ⊆ C ∪ (univ ×ˢ E) := by
    intro p hp
    by_cases h : p.2 ∈ warmQuarterThermalSelfContact b v t n
    · exact Or.inr ⟨mem_univ _, hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have hSelf : P (univ ×ˢ E) = ν E := by
    change M.prod ν (univ ×ˢ E) = _
    rw [Measure.prod_prod, measure_univ, one_mul]
  refine (measure_mono hCover).trans ((measure_union_le _ _).trans ?_)
  rw [hSelf]
  exact add_le_add le_rfl (warmQuarter_zeroWindingCycle_localSelfContact_le b v
    (t := t) (div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num)) hA n)

/-- The localized bound takes separate bath and self-contact budgets.
Both are proportional to the observation volume in the total loss. -/
theorem warmQuarterCycleInsertion_loss_le_of_bath_and_self (b : Box) (v : Interaction)
    (T : Temperature) {A D : Set (Torus b.side)} (hA : MeasurableSet A) (hD : MeasurableSet D)
    (strength : ℝ) (n : ℕ)
    (hBathZ : 0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T)
    {bath self : ℝ} (hBath₀ : 0 ≤ bath) (hSelf₀ : 0 ≤ self)
    (hBath : warmQuarterCycleProposalLaw b v T D strength n (warmQuarterThermalBathContactLoss b v T A n) ≤
      ENNReal.ofReal (((volume : Measure (Torus b.side)).real A / b.volume) * bath))
    (hSelf : ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i < j),
      Bridge.law (pinnedBridgeTorusContact b.side ((2 * (n + 1) : ℕ) * (T.val⁻¹ / 2)) (confinementRange v) i j) ≤
        ENNReal.ofReal self) :
    warmQuarterCycleProposalLaw b v T D strength n (warmQuarterCycleInsertionLoss b v T A n) ≤
      ENNReal.ofReal (((volume : Measure (Torus b.side)).real A / b.volume) * (bath + self)) := by
  let V := (volume : Measure (Torus b.side)).real A / b.volume
  have hV : 0 ≤ V := div_nonneg measureReal_nonneg b.volume_pos.le
  have hRoot : uniformInsertedRoot b.side A = ENNReal.ofReal V := by
    rw [uniformInsertedRoot, Measure.smul_apply, smul_eq_mul, show V = _ from rfl,
      ENNReal.ofReal_div_of_pos b.volume_pos, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      div_eq_mul_inv, mul_comm]
    rfl
  have h := warmQuarterCycleInsertion_loss_le_bath_add_self b v T hA hD strength n hBathZ
  refine h.trans ((add_le_add hBath (mul_le_mul' hRoot.le hSelf)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hV, ← ENNReal.ofReal_add (mul_nonneg hV hBath₀) (mul_nonneg hV hSelf₀), ← mul_add]

/-- For each fixed thermal length the self-contact fraction vanishes in
the physical dilute limit with a positive limiting thermal period. -/
theorem eventually_warmQuarterThermalSelfContact_le
    {ι : Type*} {l : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) {β : ℝ} (hβ : 0 < β)
    (hTemp : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) l (𝓝 β))
    (hRange : Tendsto (fun i ↦ confinementRange (v i) / densityLength (ρ i)) l (𝓝 0))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) l atTop)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∑ j : Fin (n + 1), ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ j < k),
      Bridge.law (pinnedBridgeTorusContact (b i).side ((2 * (n + 1) : ℕ) * ((T i).val⁻¹ / 2))
        (confinementRange (v i)) j k) ≤ ENNReal.ofReal ε := by
  let δ := ε / ((n + 1 : ℕ) : ℝ) ^ 2
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hPair : ∀ᶠ i in l, ∀ j k : Fin (n + 1), j < k →
      Bridge.law (pinnedBridgeTorusContact (b i).side ((2 * (n + 1) : ℕ) * ((T i).val⁻¹ / 2))
        (confinementRange (v i)) j k) ≤ ENNReal.ofReal δ := by
    refine eventually_all.mpr fun j ↦ eventually_all.mpr fun k ↦ ?_
    by_cases h : j < k
    · exact (eventually_cycleInsertionSelfContact_le b v T ρ hρ hβ hTemp hRange hSideHeat
        (n + 1) j k h hδ).mono fun _ hi _ ↦ hi
    · exact Eventually.of_forall fun _ hi ↦ (h hi).elim
  filter_upwards [hPair] with i hi
  calc
    _ ≤ ∑ _j : Fin (n + 1), ∑ _k : Fin (n + 1), ENNReal.ofReal δ := by
      apply Finset.sum_le_sum
      intro j _
      exact (Finset.sum_le_sum fun k hk ↦ hi j k (Finset.mem_filter.mp hk).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le)
    _ = ENNReal.ofReal ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp only [δ]
      field_simp

end
end BoseEinstein
