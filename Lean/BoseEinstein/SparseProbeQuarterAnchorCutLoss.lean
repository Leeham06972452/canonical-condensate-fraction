import BoseEinstein.SparseProbeBoundedQuarterRepeatedSupply
import BoseEinstein.SparseProbeAnchorCongestion
import BoseEinstein.StaticProbeSubperiodAnchorPhase

/-! The anchor filters charge their exact repeated-root losses to the stationary cuts. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal

open private localNumber_relabelConfiguration from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- The measured two-sided congestion and separation gate on a root's frozen record. -/
def quarterSubperiodAnchorPass (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) {J : Type*} [Fintype J] (cell : J → Set (Torus b.side))
    (near : Set (Torus b.side × Torus b.side)) (cap : ℕ) :
    Set (SubperiodFrozenMarkSample b (Frozen root)) :=
  {p | ∀ d, sparseProbeAnchorPass cell near cap (subperiodHalfAt p.1.1.1.1.2 d).1
    ((subperiodCanonicalAssignment τ σ d).symm root)}

theorem measurableSet_quarterSubperiodAnchorPass (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) {J : Type*} [Fintype J] (cell : J → Set (Torus b.side))
    (hCell : ∀ c, MeasurableSet (cell c)) {near : Set (Torus b.side × Torus b.side)}
    (hNear : MeasurableSet near) (cap : ℕ) :
    MeasurableSet (quarterSubperiodAnchorPass b τ σ root cell near cap) := by
  let read (d : Fin 2) (p : SubperiodFrozenMarkSample b (Frozen root)) :=
    (subperiodHalfAt p.1.1.1.1.2 d).1
  have hRead (d : Fin 2) : Measurable (read d) := by
    fin_cases d
    · exact measurable_fst.snd.fst.fst.comp measurable_fst.fst.fst
    · exact measurable_fst.snd.snd.fst.comp measurable_fst.fst.fst
  have hEq : quarterSubperiodAnchorPass b τ σ root cell near cap =
      ⋂ d, read d ⁻¹' {X | sparseProbeAnchorPass cell near cap X ((subperiodCanonicalAssignment τ σ d).symm root)} := by
    ext p
    simp only [quarterSubperiodAnchorPass, mem_ofPred_eq, mem_iInter, mem_preimage, read]
  rw [hEq]
  exact MeasurableSet.iInter fun d ↦ hRead d (measurableSet_sparseProbeAnchorPass cell hCell hNear cap _)

/-- The count charged at one physical cut by the congestion and separation tests. -/
def quarterAnchorCutLoss (b : Box) {J Q : Type*} [Fintype J] [Fintype Q]
    (cell : J → Set (Torus b.side)) (fine : Q → Set (Torus b.side)) (cap : ℕ)
    (X : Configuration b) : ℝ :=
  (∑ c, numberTail cap (localNumber (cell c) X)) + ∑ a, (localMultipleCount (fine a) X : ℝ)

set_option maxHeartbeats 2200000 in
/-- The loss from anchor congestion and close pairs is at most twice the
stationary cut loss per copy of the coarse sources, even after a prior
reach selection. Each old root belongs to at most one coarse source. -/
theorem quarterRetainedRootMean_anchorRejected_le_cutLoss
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (hClock : l + t = T.val⁻¹ / 2)
    {m : ℕ} (S : Finset (Child m)) {I J Q : Type*} [Fintype I] [Fintype J] [Fintype Q]
    (home : Child m → I) (D : I → Set (Torus b.side))
    (hDisj : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (copies : ℕ) (hCopies : ∀ j, (S.filter (fun i ↦ home i = j)).card = copies)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    (old : QuarterRetainedOldTest b (m := m))
    (hOld : ∀ τ σ root i, i ∈ S → Measurable (old τ σ root i))
    (hOldLe : ∀ τ σ root i, i ∈ S → ∀ p,
      old τ σ root i p ≤ staticProbeRootProbeIndicator b root (D (home i)) p)
    (cell : J → Set (Torus b.side)) (fine : Q → Set (Torus b.side))
    (hCell : ∀ c, MeasurableSet (cell c)) (hFine : ∀ a, MeasurableSet (fine a))
    {near : Set (Torus b.side × Torus b.side)} (hNear : MeasurableSet near) (cap : ℕ)
    (hCover : ∀ (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b)
      (d : Fin 2) (root : Fin b.particles),
      (∃ i ∈ S, old τ σ root i (splitTiltedSubperiodArms b (Frozen root) p) ≠ 0) →
      let X := sparseProbeSubperiodAnchorCut b d p
      let a := (subperiodCanonicalAssignment τ σ d).symm root
      ∀ k, k ≠ a → (X a, X k) ∈ near → ∃ j, X a ∈ fine j ∧ X k ∈ fine j) :
    quarterRetainedRootMean b v T l ht S w
      (fun τ σ root i ↦ (quarterSubperiodAnchorPass b τ σ root cell near cap)ᶜ.indicator (old τ σ root i))
      (fun _ _ _ _ _ ↦ 1) ≤
      (copies : ℝ≥0∞) * (2 * ∫⁻ p, ENNReal.ofReal (quarterAnchorCutLoss b cell fine cap p.2.1.1)
        ∂canonicalStaticFieldTiltedLaw b v T w (-1)) := by
  let cut (p : CanonicalSubperiodArmArray b) (d : Fin 2) := sparseProbeSubperiodAnchorCut b d p
  let F (X : Configuration b) := ENNReal.ofReal (quarterAnchorCutLoss b cell fine cap X)
  have hF : Measurable F := by
    unfold F quarterAnchorCutLoss
    exact ((Finset.measurable_fun_sum _ fun c _ ↦ (measurable_numberTail cap).comp
      (measurable_localNumber (hCell c))).add (Finset.measurable_fun_sum _ fun a _ ↦
      (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp (measurable_localMultipleCount (hFine a)))).ennreal_ofReal
  have hF₀ (X : Configuration b) : 0 ≤ quarterAnchorCutLoss b cell fine cap X :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ numberTail_nonneg _ _)
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hSym (π : Equiv.Perm (Fin b.particles)) (X : Configuration b) : F (relabelConfiguration b π X) = F X := by
    have hMultiple (a : Q) : localMultipleCount (fine a) (relabelConfiguration b π X) =
        localMultipleCount (fine a) X := by
      change (if 2 ≤ localNumber (fine a) (relabelConfiguration b π X) then
        localNumber (fine a) (relabelConfiguration b π X) else 0) =
        (if 2 ≤ localNumber (fine a) X then localNumber (fine a) X else 0)
      rw [localNumber_relabelConfiguration]
    simp only [F, quarterAnchorCutLoss, hMultiple, localNumber_relabelConfiguration]
  let reject (τ σ) (root : Fin b.particles) (i : Child m) (p : CanonicalSubperiodArmArray b) :=
    (quarterSubperiodAnchorPass b τ σ root cell near cap)ᶜ.indicator (old τ σ root i)
      (splitTiltedSubperiodArms b (Frozen root) p)
  have hReject (τ σ root i) (hi : i ∈ S) : Measurable (reject τ σ root i) :=
    ((hOld τ σ root i hi).indicator (measurableSet_quarterSubperiodAnchorPass b τ σ root cell hCell hNear cap).compl).comp
      (splitTiltedSubperiodArms b (Frozen root)).measurable
  have hPoint (τ σ) (p : CanonicalSubperiodArmArray b) :
      (∑ root, ∑ i ∈ S, reject τ σ root i p) ≤ (copies : ℝ≥0∞) * (F (cut p 0) + F (cut p 1)) := by
    let label (d : Fin 2) := (subperiodCanonicalAssignment τ σ d).symm
    let pass (root : Fin b.particles) := ∀ d, sparseProbeAnchorPass cell near cap (cut p d) (label d root)
    let eligible (root : Fin b.particles) :=
      ∃ i ∈ S, old τ σ root i (splitTiltedSubperiodArms b (Frozen root) p) ≠ 0
    let roots := Finset.univ.filter eligible
    let bad := roots.filter (fun root ↦ ¬ pass root)
    let good := sparseProbeGoodRoots roots (cut p) label cell near cap
    have hCount := card_sparseProbeGoodRoots_add_loss_ge roots (cut p) label cell fine near cap
      (fun d root hr ↦ hCover τ σ p d root (Finset.mem_filter.mp hr).2)
    have hPart : good.card + bad.card = roots.card := Finset.card_filter_add_card_filter_not pass
    have hPart' : (good.card : ℝ) + (bad.card : ℝ) = roots.card := by exact_mod_cast hPart
    have hBad : (bad.card : ℝ) ≤ quarterAnchorCutLoss b cell fine cap (cut p 0) +
        quarterAnchorCutLoss b cell fine cap (cut p 1) := by
      rw [Fin.sum_univ_two] at hCount
      unfold quarterAnchorCutLoss
      linarith only [hCount, hPart']
    have hPerRoot (root) : (∑ i ∈ S, reject τ σ root i p) ≤
        (copies : ℝ≥0∞) * if root ∈ bad then 1 else 0 := by
      have hGate : splitTiltedSubperiodArms b (Frozen root) p ∈ quarterSubperiodAnchorPass b τ σ root cell near cap ↔
          pass root := Iff.rfl
      by_cases hb : root ∈ bad
      · rw [ite_eq_left hb, mul_one]
        calc
          _ ≤ ∑ i ∈ S, staticProbeRootProbeIndicator b root (D (home i))
              (splitTiltedSubperiodArms b (Frozen root) p) := by
            apply Finset.sum_le_sum
            intro i hi
            exact (indicator_le_self' (fun _ _ ↦ zero_le) _).trans (hOldLe τ σ root i hi _)
          _ ≤ _ := by
            simp only [staticProbeRootProbeIndicator_split]
            exact sum_quarterCoarseSourceIndicator_le_copies S home D hDisj copies hCopies (p.1.1.2 root)
      · rw [ite_eq_right hb, mul_zero]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro i hi
        by_cases hp : pass root
        · exact indicator_of_notMem (show splitTiltedSubperiodArms b (Frozen root) p ∉
            (quarterSubperiodAnchorPass b τ σ root cell near cap)ᶜ from fun h ↦ h (hGate.mpr hp)) _
        · by_contra hn
          have ho : old τ σ root i (splitTiltedSubperiodArms b (Frozen root) p) ≠ 0 := by
            intro h
            apply hn
            by_cases g : splitTiltedSubperiodArms b (Frozen root) p ∈
                  (quarterSubperiodAnchorPass b τ σ root cell near cap)ᶜ
            · exact (indicator_of_mem g _).trans h
            · exact indicator_of_notMem g _
          exact hb (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, ho⟩, hp⟩)
    calc
      _ ≤ ∑ root, (copies : ℝ≥0∞) * if root ∈ bad then 1 else 0 := Finset.sum_le_sum fun root _ ↦ hPerRoot root
      _ = (copies : ℝ≥0∞) * ENNReal.ofReal (bad.card : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.sum_filter, ENNReal.ofReal_natCast]
        simp
      _ ≤ _ := mul_le_mul' le_rfl (by
        unfold F
        rw [← ENNReal.ofReal_add (hF₀ _) (hF₀ _)]
        exact ENNReal.ofReal_le_ofReal hBad)
  let branch (τ σ) := staticProbeSubperiodLiftedBranch b v l ht τ σ w
  have hBranch (τ σ) : (∑ root, ∑ i ∈ S, ∫⁻ p, reject τ σ root i p ∂branch τ σ) ≤
      (copies : ℝ≥0∞) * ((∫⁻ p, F (cut p 0) ∂branch τ σ) + ∫⁻ p, F (cut p 1) ∂branch τ σ) := by
    have hCut (d : Fin 2) : Measurable (fun p ↦ F (cut p d)) := hF.comp (measurable_sparseProbeSubperiodAnchorCut b d)
    have hSum (root : Fin b.particles) : (∑ i ∈ S, ∫⁻ p, reject τ σ root i p ∂branch τ σ) =
        ∫⁻ p, ∑ i ∈ S, reject τ σ root i p ∂branch τ σ := (lintegral_finsetSum S (hReject τ σ root)).symm
    simp_rw [hSum]
    rw [← lintegral_finsetSum _ (fun root _ ↦ Finset.measurable_fun_sum _ (hReject τ σ root)),
      ← lintegral_add_left (hCut 0), ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top copies)]
    exact lintegral_mono (hPoint τ σ)
  have hPhase (d : Fin 2) (p : CanonicalSubperiodArmArray b) :
      cut p d = canonicalSubperiodPhaseConfiguration b (if d = 0 then 0 else 2) p := by
    fin_cases d <;> rfl
  have hNorm (d : Fin 2) :
      ((canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹ * ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) ^ 2) *
        (∑ τ, ∑ σ, ∫⁻ p, F (cut p d) ∂branch τ σ) =
          ∫⁻ p, F p.2.1.1 ∂canonicalStaticFieldTiltedLaw b v T w (-1) := by
    simpa only [← hPhase d] using (lintegral_staticProbeTiltedPhase_eq_liftedBranchSum b v T hZ hl ht
      hClock hw hwC (if d = 0 then 0 else 2) hF hSym).symm
  unfold quarterRetainedRootMean
  simp only [one_mul]
  change _ * (∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, ∫⁻ p, reject τ σ root i p ∂branch τ σ) ≤ _
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦ hBranch τ σ)).trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_left_comm _ (copies : ℝ≥0∞), mul_add]
  rw [hNorm 0, hNorm 1, ← two_mul]
  dsimp only [F]
  ac_rfl

end
end BoseEinstein
