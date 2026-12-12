import BoseEinstein.ExchangeFillingNativeSymmetricInputJet

/-! Bosonic orbit normalization preserves the full kinetic mass of an ordered input. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section

open private waveRelabel from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private orderedSymmetricNormalization orderedSymmetricNormalization_pos orderedAssignmentStabilizer
  waveRelabel_ordered_comp inner_orderedInput_waveRelabel_eq_zero
  from BoseEinstein.ExchangeFillingNativeInputNormalization

variable (b c : Box)

local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side
local notation "PointVol" => localExchangeSumVolume b.side c.side
local notation "NativeVol" => Measure.pi fun _ : Labels ↦ PointVol
local notation "Wave" => Lp ℂ 2 NativeVol
local notation "Directions" => Labels × Fin 3
local notation "Partial" => Directions → Wave

local instance : IsFiniteMeasure PointVol := by unfold localExchangeSumVolume; infer_instance

/-- A label permutation acts on the directional index and on the actual
native position wave of the derivative. -/
def exchangeFillingNativeRelabelPartial (p : Equiv.Perm Labels) (d : Partial) (q : Directions) : Wave :=
  waveRelabel p (d (p.symm q.1, q.2))

private theorem exchangeFillingNativeRelabelPartial_comp (p r : Equiv.Perm Labels) (d : Partial)
    (q : Directions) : exchangeFillingNativeRelabelPartial b c p (exchangeFillingNativeRelabelPartial b c r d) q =
      exchangeFillingNativeRelabelPartial b c (r.trans p) d q := by
  unfold exchangeFillingNativeRelabelPartial
  rw [waveRelabel_ordered_comp]
  rfl

private def partialInner (d e : Partial) : ℂ := ∑ q, ⟪d q, e q⟫_ℂ

private theorem partialInner_relabel (p : Equiv.Perm Labels) (d e : Partial) :
    partialInner b c (exchangeFillingNativeRelabelPartial b c p d) (exchangeFillingNativeRelabelPartial b c p e) =
      partialInner b c d e := by
  unfold partialInner exchangeFillingNativeRelabelPartial
  simp_rw [LinearIsometry.inner_map_map]
  exact Equiv.sum_comp (p.symm.prodCongr (Equiv.refl (Fin 3))) (fun q : Directions ↦ ⟪d q, e q⟫_ℂ)

private def symmetricPartials (d : Partial) (q : Directions) : Wave :=
  ∑ p : Equiv.Perm Labels, exchangeFillingNativeRelabelPartial b c p d q

private theorem relabel_symmetricPartials (p : Equiv.Perm Labels) (d : Partial) :
    exchangeFillingNativeRelabelPartial b c p (symmetricPartials b c d) = symmetricPartials b c d := by
  funext q
  let e : Equiv.Perm (Equiv.Perm Labels) :=
    ⟨fun r ↦ r.trans p, fun r ↦ r.trans p.symm, fun r ↦ by ext i; simp, fun r ↦ by ext i; simp⟩
  change waveRelabel p (∑ r : Equiv.Perm Labels, exchangeFillingNativeRelabelPartial b c r d (p.symm q.1, q.2)) = _
  rw [map_sum]
  have hComp (r : Equiv.Perm Labels) :
      waveRelabel p (exchangeFillingNativeRelabelPartial b c r d (p.symm q.1, q.2)) =
        exchangeFillingNativeRelabelPartial b c (r.trans p) d q :=
    exchangeFillingNativeRelabelPartial_comp b c p r d q
  simp_rw [hComp]
  exact Equiv.sum_comp e (fun r ↦ exchangeFillingNativeRelabelPartial b c r d q)

set_option maxHeartbeats 1900000 in
/-- Normalizing and symmetrizing a supported ordered derivative graph
preserves its total kinetic mass when it transforms covariantly under
the permutations that preserve the species assignment. -/
theorem sum_norm_sq_exchangeFillingOrderedSymmetricJet_snd (u : Wave × Partial)
    (hSupp : ∀ q, ∀ᵐ x ∂NativeVol, x ∉ exchangeFillingOrderedInputBranch b c → u.2 q x = 0)
    (hStab : ∀ p : Equiv.Perm Labels, exchangeFillingOrderedInputTag b c ∘ p = exchangeFillingOrderedInputTag b c →
      exchangeFillingNativeRelabelPartial b c p u.2 = u.2) :
    (∑ q, ‖(exchangeFillingOrderedSymmetricJet b c u).2 q‖ ^ 2) = ∑ q, ‖u.2 q‖ ^ 2 := by
  classical
  let d := u.2
  let S := symmetricPartials b c d
  let N := orderedSymmetricNormalization b c
  have hI (p : Equiv.Perm Labels) :
      partialInner b c (exchangeFillingNativeRelabelPartial b c p d) S = partialInner b c d S := by
    calc
      _ = partialInner b c (exchangeFillingNativeRelabelPartial b c p d)
          (exchangeFillingNativeRelabelPartial b c p S) := by
        rw [show exchangeFillingNativeRelabelPartial b c p S = S from relabel_symmetricPartials b c p d]
      _ = _ := partialInner_relabel b c p d S
  have hT (p : Equiv.Perm Labels) : partialInner b c d (exchangeFillingNativeRelabelPartial b c p d) =
      if exchangeFillingOrderedInputTag b c ∘ p = exchangeFillingOrderedInputTag b c then
        partialInner b c d d else 0 := by
    split
    · rename_i hp
      rw [show exchangeFillingNativeRelabelPartial b c p d = d from hStab p hp]
    · rename_i hp
      apply Finset.sum_eq_zero
      intro q _
      exact inner_orderedInput_waveRelabel_eq_zero b c p hp (hSupp q) (hSupp (p.symm q.1, q.2))
  have hRow : partialInner b c d S = ((orderedAssignmentStabilizer b c).card : ℂ) * partialInner b c d d := by
    calc
      _ = ∑ p : Equiv.Perm Labels, partialInner b c d (exchangeFillingNativeRelabelPartial b c p d) := by
        unfold partialInner S symmetricPartials
        simp_rw [inner_sum]
        rw [Finset.sum_comm]
      _ = _ := by
        simp_rw [hT]
        rw [← Finset.sum_filter]
        simp [orderedAssignmentStabilizer, nsmul_eq_mul]
  have hFull : partialInner b c S S = (N : ℂ) * partialInner b c d d := by
    calc
      _ = ∑ p : Equiv.Perm Labels, partialInner b c (exchangeFillingNativeRelabelPartial b c p d) S := by
        unfold partialInner S symmetricPartials
        simp_rw [sum_inner]
        rw [Finset.sum_comm]
      _ = _ := by
        simp_rw [hI, hRow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        simp only [N, orderedSymmetricNormalization, Complex.ofReal_mul, Complex.ofReal_natCast]
        ring
  have hNormRe (D : Partial) : (partialInner b c D D).re = ∑ q, ‖D q‖ ^ 2 := by
    unfold partialInner
    change Complex.reCLM (∑ q, ⟪D q, D q⟫_ℂ) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (D q)
  have hMass : (∑ q, ‖S q‖ ^ 2) = N * ∑ q, ‖d q‖ ^ 2 := by
    rw [← hNormRe, ← hNormRe, hFull, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hN : 0 < N := orderedSymmetricNormalization_pos b c
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  change (∑ q, ‖((((Real.sqrt N)⁻¹ : ℝ) : ℂ)) • S q‖ ^ 2) = ∑ q, ‖d q‖ ^ 2
  simp_rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  rw [hMass, ← mul_assoc, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne', one_mul]

end
end BoseEinstein
