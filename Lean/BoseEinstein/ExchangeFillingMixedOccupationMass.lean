import BoseEinstein.ExchangeFillingOccupationArmSplit

/-! Number law of the weighted occupation output in one selected arm. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]

/-- A label in the Gibbs mixture, paired with one output occupation branch. -/
abbrev ExchangeMixedOccupationLabel {I : Type*} (N : I → ℕ) :=
  Σ i : I, ExchangeOccupations S (Fintype.card (Fin (N i)))

/-- The output branches whose selected arm has exactly the indicated size. -/
abbrev ExchangeMixedArmFiber {I : Type*} (N : I → ℕ) (s : S) (n : ℕ) :=
  {z : ExchangeMixedOccupationLabel (S := S) N // z.2.val s = n}

private theorem exchangeMixedOccupationLabel_count_le {I : Type*} (N : I → ℕ) (s : S)
    (z : ExchangeMixedOccupationLabel (S := S) N) : z.2.val s ≤ N z.1 := by
  calc
    _ ≤ ∑ s', z.2.val s' := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
    _ = _ := z.2.property.trans (Fintype.card_fin _)

set_option maxHeartbeats 1300000 in
/-- All weighted occupation masses sum to one. The selected arm inherits
every nonnegative monotone number-moment summability assumption of the
total occupation number. -/
theorem exchangeFillingMixedArm_occupationMass {I : Type*}
    (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)] (N : I → ℕ) (s : S)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : HasSum p 1)
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ)
    (hW : ∀ i, ‖W i‖ = 1) :
    let m (n : ℕ) := ∑' z : ExchangeMixedArmFiber N s n, p z.val.1 * ‖W z.val.1 z.val.2‖ ^ 2
    (∀ n, Summable (fun z : ExchangeMixedArmFiber N s n ↦ p z.val.1 * ‖W z.val.1 z.val.2‖ ^ 2)) ∧
      HasSum m 1 ∧ ∀ g : ℕ → ℝ, Monotone g → (∀ n, 0 ≤ g n) →
        Summable (fun i ↦ p i * g (N i)) → Summable (fun n ↦ m n * g n) := by
  intro m
  let E := ExchangeMixedOccupationLabel (S := S) N
  let key (z : E) := z.2.val s
  let q (z : E) := p z.1 * ‖W z.1 z.2‖ ^ 2
  have hOcc (i : I) : HasSum (fun k ↦ ‖W i k‖ ^ 2) 1 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hW i, one_pow] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (W i)
  have hRow (i : I) : HasSum (fun k ↦ q ⟨i, k⟩) (p i) := by
    simpa only [mul_one] using (hOcc i).mul_left (p i)
  have hq₀ (z : E) : 0 ≤ q z := mul_nonneg (hp _) (sq_nonneg _)
  have hq : Summable q := (summable_sigma_of_nonneg hq₀).mpr
    ⟨fun i ↦ (hRow i).summable, hpSum.summable.congr (fun i ↦ (hRow i).tsum_eq.symm)⟩
  have hSum : HasSum q 1 := hpSum.sigma_of_hasSum hRow hq
  have hFiber (n : ℕ) : Summable (fun z : ExchangeMixedArmFiber N s n ↦ q z.val) :=
    hq.comp_injective Subtype.val_injective
  refine ⟨hFiber, hSum.tsum_fiberwise key, ?_⟩
  intro g hg hg₀ hTop
  let r (z : E) := q z * g (N z.1)
  let d (z : E) := q z * g (key z)
  have hRT (i : I) : HasSum (fun k ↦ r ⟨i, k⟩) (p i * g (N i)) := (hRow i).mul_right (g (N i))
  have hR : Summable r := (summable_sigma_of_nonneg (fun z ↦ mul_nonneg (hq₀ z) (hg₀ _))).mpr
    ⟨fun i ↦ (hRT i).summable, hTop.congr fun i ↦ (hRT i).tsum_eq.symm⟩
  have hd : Summable d := hR.of_nonneg_of_le (fun z ↦ mul_nonneg (hq₀ z) (hg₀ _))
    (fun z ↦ mul_le_mul_of_nonneg_left (hg (exchangeMixedOccupationLabel_count_le N s z)) (hq₀ z))
  apply (hd.hasSum.tsum_fiberwise key).summable.congr
  intro n
  calc
    (∑' z : ExchangeMixedArmFiber N s n, d z.val) =
        ∑' z : ExchangeMixedArmFiber N s n, q z.val * g n :=
      tsum_congr (fun z ↦ congrArg (fun k ↦ q z.val * g k) z.property)
    _ = m n * g n := by rw [tsum_mul_right]

end
end BoseEinstein
