import BoseEinstein.ExchangeFillingNativeProductMeasure
import BoseEinstein.ExchangeFillingNativeFockWave

/-! Bosonic normalization of an ordered two-species native product branch. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section

open private waveRelabel waveRelabel_ae measurePreserving_waveRelabel
  from BoseEinstein.ExchangeFillingCoordinateRotationWave

variable (b c : Box)

local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side
local notation "pointVolume" => localExchangeSumVolume b.side c.side
local notation "nativeVolume" => Measure.pi fun _ : Labels ↦ pointVolume
local notation "Wave" => Lp ℂ 2 nativeVolume
local notation "Branch" => exchangeFillingOrderedInputBranch b c

local instance : IsFiniteMeasure pointVolume := by unfold localExchangeSumVolume; infer_instance

/-- The physical and auxiliary positions in the distinguished assignment. -/
def exchangeFillingOrderedInputTag : Labels → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

theorem mem_exchangeFillingOrderedInputBranch_iff (x : Labels → Point) : x ∈ Branch ↔
    exchangeFillingInputPhysicalTag ∘ x = exchangeFillingOrderedInputTag b c := by
  constructor
  · rintro ⟨h₁, h₂⟩
    funext i
    cases i with
    | inl i => exact h₁ i
    | inr j => exact h₂ j
  · intro h
    exact ⟨fun i ↦ congrFun h (.inl i), fun j ↦ congrFun h (.inr j)⟩

private def orderedAssignmentStabilizer : Finset (Equiv.Perm Labels) := by
  classical
  exact Finset.univ.filter fun σ ↦ exchangeFillingOrderedInputTag b c ∘ σ = exchangeFillingOrderedInputTag b c

private theorem orderedAssignmentStabilizer_card_pos : 0 < (orderedAssignmentStabilizer b c).card := by
  apply Finset.card_pos.2
  refine ⟨Equiv.refl Labels, ?_⟩
  simp [orderedAssignmentStabilizer]

private theorem waveRelabel_ordered_comp (p q : Equiv.Perm Labels) (f : Wave) :
    waveRelabel p (waveRelabel q f) = waveRelabel (q.trans p) f := by
  apply Lp.ext
  filter_upwards [waveRelabel_ae p (waveRelabel q f),
    (measurePreserving_waveRelabel (μ := pointVolume) p).quasiMeasurePreserving.ae (waveRelabel_ae q f),
    waveRelabel_ae (q.trans p) f] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

private def orderedSymmetricSum (f : Wave) : Wave := ∑ p : Equiv.Perm Labels, waveRelabel p f

private theorem waveRelabel_orderedSymmetricSum (p : Equiv.Perm Labels) (f : Wave) :
    waveRelabel p (orderedSymmetricSum b c f) = orderedSymmetricSum b c f := by
  let e : Equiv.Perm (Equiv.Perm Labels) :=
    ⟨fun q ↦ q.trans p, fun q ↦ q.trans p.symm, fun q ↦ by ext i; simp, fun q ↦ by ext i; simp⟩
  unfold orderedSymmetricSum
  rw [map_sum]
  simp_rw [waveRelabel_ordered_comp]
  exact Equiv.sum_comp e (fun q ↦ waveRelabel q f)

private theorem inner_orderedInput_waveRelabel_eq_zero (p : Equiv.Perm Labels)
    (hp : exchangeFillingOrderedInputTag b c ∘ p ≠ exchangeFillingOrderedInputTag b c)
    {f g : Wave} (hf : ∀ᵐ x ∂nativeVolume, x ∉ Branch → f x = 0)
    (hg : ∀ᵐ x ∂nativeVolume, x ∉ Branch → g x = 0) :
    ⟪f, waveRelabel p g⟫_ℂ = 0 := by
  rw [L2.inner_def, ← integral_zero (Labels → Point) ℂ]
  apply integral_congr_ae
  filter_upwards [hf, (measurePreserving_waveRelabel (μ := pointVolume) p).quasiMeasurePreserving.ae hg,
    waveRelabel_ae p g] with x hF hG hP
  rw [RCLike.inner_apply, hP]
  by_cases hx : x ∈ Branch
  · have hOff : x ∘ p ∉ Branch := by
      intro hx'
      apply hp
      rw [← (mem_exchangeFillingOrderedInputBranch_iff b c x).1 hx]
      exact ((mem_exchangeFillingOrderedInputBranch_iff b c (x ∘ p)).1 hx').trans
        ((mem_exchangeFillingOrderedInputBranch_iff b c x).1 hx).symm
    rw [hG hOff, zero_mul]
  · rw [hF hx, map_zero, mul_zero]

local notation "Bosonic" => exchangeFillingNativeBosonicInput (ι := Labels) b.side c.side

private def orderedSymmetricNormalization : ℝ :=
  ((Fintype.card (Equiv.Perm Labels) : ℝ) * (orderedAssignmentStabilizer b c).card)

private theorem orderedSymmetricNormalization_pos : 0 < orderedSymmetricNormalization b c := by
  unfold orderedSymmetricNormalization
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (orderedAssignmentStabilizer_card_pos b c))

/-- The native bosonic vector obtained by summing all label permutations
of a fixed ordered input branch and normalizing its orbit. -/
def exchangeFillingNativeNormalizedSymmetrize (f : Wave) : Bosonic := by
  let r : ℂ := (((Real.sqrt (orderedSymmetricNormalization b c))⁻¹ : ℝ) : ℂ)
  refine ⟨r • orderedSymmetricSum b c f, ?_⟩
  change ∀ p : Equiv.Perm Labels, waveRelabel p (r • orderedSymmetricSum b c f) =
    r • orderedSymmetricSum b c f
  intro p
  rw [map_smul, waveRelabel_orderedSymmetricSum]

set_option maxHeartbeats 1400000 in
/-- Normalized symmetrization preserves the inner product of two
ordered input waves when the factors are bosonic within their species.
The hypotheses specify the original ordered branch support and the
stabilizer invariance of the product wave. -/
theorem inner_exchangeFillingNativeNormalizedSymmetrize {f g : Wave}
    (hf : ∀ᵐ x ∂nativeVolume, x ∉ Branch → f x = 0)
    (hg : ∀ᵐ x ∂nativeVolume, x ∉ Branch → g x = 0)
    (hG : ∀ p : Equiv.Perm Labels, exchangeFillingOrderedInputTag b c ∘ p = exchangeFillingOrderedInputTag b c →
      waveRelabel p g = g) :
    ⟪(exchangeFillingNativeNormalizedSymmetrize b c f).val,
      (exchangeFillingNativeNormalizedSymmetrize b c g).val⟫_ℂ = ⟪f, g⟫_ℂ := by
  classical
  let S := orderedSymmetricSum b c
  let N := orderedSymmetricNormalization b c
  have hInner : ⟪S f, S g⟫_ℂ = (N : ℂ) * ⟪f, g⟫_ℂ := by
    have hPoint (p : Equiv.Perm Labels) : ⟪waveRelabel p f, S g⟫_ℂ = ⟪f, S g⟫_ℂ := by
      calc
        _ = ⟪waveRelabel p f, waveRelabel p (S g)⟫_ℂ :=
          congrArg (fun a ↦ ⟪waveRelabel p f, a⟫_ℂ) (waveRelabel_orderedSymmetricSum b c p g).symm
        _ = _ := LinearIsometry.inner_map_map _ _ _
    have hSum : ⟪f, S g⟫_ℂ = ((orderedAssignmentStabilizer b c).card : ℂ) * ⟪f, g⟫_ℂ := by
      have hTerm (p : Equiv.Perm Labels) : ⟪f, waveRelabel p g⟫_ℂ =
          if exchangeFillingOrderedInputTag b c ∘ p = exchangeFillingOrderedInputTag b c then ⟪f, g⟫_ℂ else 0 := by
        split
        · rename_i hp
          rw [hG p hp]
        · rename_i hp
          exact inner_orderedInput_waveRelabel_eq_zero b c p hp hf hg
      unfold S orderedSymmetricSum
      simp_rw [inner_sum, hTerm]
      rw [← Finset.sum_filter]
      simp [orderedAssignmentStabilizer, nsmul_eq_mul]
    change ⟪∑ p : Equiv.Perm Labels, waveRelabel p f, S g⟫_ℂ = _
    simp_rw [sum_inner, hPoint, hSum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    simp only [N, orderedSymmetricNormalization, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hN : 0 < N := orderedSymmetricNormalization_pos b c
  have hR : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  let r : ℝ := (Real.sqrt N)⁻¹
  have hNorm : r * r * N = 1 := by
    calc
      _ = (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * (Real.sqrt N * Real.sqrt N) := by
        rw [Real.mul_self_sqrt hN.le]
      _ = 1 := by field_simp [hR.ne']
  change ⟪(r : ℂ) • S f, (r : ℂ) • S g⟫_ℂ = _
  have hConj : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  rw [inner_smul_left, inner_smul_right, hConj, hInner, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, hNorm, Complex.ofReal_one, one_mul]

end
end BoseEinstein
