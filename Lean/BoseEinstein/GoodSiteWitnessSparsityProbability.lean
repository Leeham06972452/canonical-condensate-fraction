import BoseEinstein.GoodSiteWitnessSparsityPeriodic
import BoseEinstein.GoodSiteRoutingNeighborhood

/-!
# Joint bad-block probabilities below the coarse scale

The union of the witness leaves in separated coarse cubes is a balanced
sparse list. A joint fine-site estimate on such lists can therefore be
applied to the entire witness forest.
-/

namespace BoseEinstein.GoodSiteWitness

open BadBlock GoodSiteRouting MeasureTheory
open scoped Classical ENNReal

/-- The balanced fine-site lists used in the joint bad-site estimate.
Here `L` is the coarse side and `R` the maximum tested radius, both in
fine-site units. -/
def BalancedPeriodicSites (n L : ℕ) (R ν : ℝ) (S : Finset Position) : Prop :=
  S.Nonempty ∧
  (∀ x ∈ S, ∀ i, x i < n * L) ∧
  OpenArmBalanced S (blockAt L) ∧
  (∃ C : Finset (Child n),
    (∀ c ∈ C, ∀ d ∈ C, c ≠ d → ¬ PeriodicNear 30 c d) ∧
    ∀ x ∈ S, ∃ c ∈ C, blockAt L x = fun i ↦ (c i).val) ∧
  ∀ center r, 1 ≤ r → r ≤ R →
    ((S.filter (PeriodicBox (n * L) center r)).card : ℝ) ≤ 54 * r ^ ν

variable {I : Type*} [Fintype I] [Nonempty I] {b n J j : ℕ}

theorem Placement.sites_balancedPeriodic (P : Placement I b n J j) (hb : 0 < b)
    (hj : j ≤ J) (hSeparated : ∀ a a', a ≠ a' → ¬ PeriodicNear 30 (P.coarse a) (P.coarse a'))
    (w : I → Witness (Child b) j) (hw : ∀ a, (w a).Valid GoodSiteRouting.Separated)
    {R ν : ℝ} (hR : R ≤ (b : ℝ) ^ J) (hν : 0 ≤ ν) (hνb : (b : ℝ) ^ ν = 2) :
    BalancedPeriodicSites n (b ^ J) R ν (P.sites w) := by
  refine ⟨⟨P.leaf w (Classical.arbitrary I, fun _ ↦ false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    ?_, P.sites_balanced hj w hw, ?_, ?_⟩
  · intro x hx i
    obtain ⟨⟨a, p⟩, _, rfl⟩ := Finset.mem_image.mp hx
    exact P.site_lt hb hj a _ i
  · refine ⟨Finset.univ.image P.coarse, ?_, ?_⟩
    · intro c hc d hd hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hd
      exact hSeparated a a' (fun h ↦ hne (congrArg P.coarse h))
    · intro x hx
      obtain ⟨⟨a, p⟩, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨P.coarse a, Finset.mem_image_of_mem _ (Finset.mem_univ _), P.site_coarse hj a _⟩
  · intro center r hr₁ hr
    exact P.card_sites_periodicBox_growth hb hj w hw hν hνb center hr₁ (hr.trans hR)

/-- Simultaneous badness of prescribed level-`j` blocks in separated
coarse cubes. The hypothesis is the joint fine-site bound for a balanced
list. -/
theorem Placement.measure_forall_isBad_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Placement I b n J j) (hb : 0 < b) (hj : j ≤ J)
    (hSeparated : ∀ a a', a ≠ a' → ¬ PeriodicNear 30 (P.coarse a) (P.coarse a'))
    {R ν : ℝ} (hR : R ≤ (b : ℝ) ^ J) (hν : 0 ≤ ν) (hνb : (b : ℝ) ^ ν = 2)
    (μ : Measure Ω) (bad : Ω → Position → Prop) (p : ℝ≥0∞)
    (hBad : ∀ S : Finset Position, BalancedPeriodicSites n (b ^ J) R ν S →
      μ {ω | ∀ x ∈ S, bad ω x} ≤ p ^ S.card) :
    μ {ω | ∀ a, IsBad GoodSiteRouting.Separated j (fun q ↦ bad ω (P.site a q))} ≤
      (((b : ℝ≥0∞) ^ 6) * p) ^ (2 ^ j * Fintype.card I) := by
  have hWitness (w : I → Witness (Child b) j)
      (hw : ∀ a, (w a).Valid GoodSiteRouting.Separated) :
      μ {ω | ∀ a q, bad ω (P.site a ((w a).address q))} ≤
        p ^ (2 ^ j * Fintype.card I) := by
    have hEvent : {ω | ∀ a q, bad ω (P.site a ((w a).address q))} =
        {ω | ∀ x ∈ P.sites w, bad ω x} := by
      ext ω
      constructor
      · intro h x hx
        obtain ⟨⟨a, q⟩, _, rfl⟩ := Finset.mem_image.mp hx
        exact h a q
      · intro h a q
        exact h (P.leaf w (a, q)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [hEvent, mul_comm (2 ^ j)]
    simpa only [P.card_sites hj w hw] using
      hBad (P.sites w) (P.sites_balancedPeriodic hb hj hSeparated w hw hR hν hνb)
  refine (BadBlock.measure_forall_isBad_le μ j GoodSiteRouting.Separated
    (fun ω a q ↦ bad ω (P.site a q)) p hWitness).trans ?_
  have hCard : Fintype.card (Child b) = b ^ 3 := by simp [Fintype.card_pi]
  have hBase : 1 ≤ (b : ℝ≥0∞) ^ 6 := by
    apply one_le_pow₀
    exact_mod_cast hb
  have hFactor : ((Fintype.card (Child b) : ℝ≥0∞) ^ 2) = (b : ℝ≥0∞) ^ 6 := by
    rw [hCard, Nat.cast_pow, ← pow_mul]
  rw [hFactor, pow_mul, mul_pow ((b : ℝ≥0∞) ^ 6) p]
  apply pow_le_pow_left'
  exact mul_le_mul' (pow_le_pow_right' hBase (Nat.sub_le _ _)) le_rfl

end BoseEinstein.GoodSiteWitness
