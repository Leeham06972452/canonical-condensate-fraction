import BoseEinstein.CycleInsertionContact
import BoseEinstein.Rescaling

/-!
# Uniform bath-contact and singleton acceptance estimates

In the density units, the interaction range tends to zero. The
normal-phase entropy bound and the density bound give a uniform
small bath-contact probability for finitely many inserted lengths.
-/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory Set
open OAI.HardSphere
open scoped ENNReal Topology

noncomputable section

/-- The probability of the separation event used in the insertion lower
bound, under the canonical bath and an independent zero-winding cycle. -/
def cycleInsertionAcceptance (b : Box) (v : Interaction) (T : Temperature) (m : ℕ)
    {k : ℕ} (hk : 0 < k) : ℝ≥0∞ :=
  ((canonicalLoopMeasure (b.withParticles m) v T).prod (zeroWindingCycleLaw b (T.val⁻¹ / 2) hk))
    (separatedBathAndCycle b v (T.val⁻¹ / 2) m k)

theorem cycleInsertionAcceptance_ge_of_compl_le (b : Box) (v : Interaction) (T : Temperature)
    {m k : ℕ} (hk : 0 < k) (hZ : 0 < interactionPartitionFunction (b.withParticles m) v T)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hBad : ((canonicalLoopMeasure (b.withParticles m) v T).prod
      (zeroWindingCycleLaw b (T.val⁻¹ / 2) hk))
        (separatedBathAndCycle b v (T.val⁻¹ / 2) m k)ᶜ ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (1-ε) ≤ cycleInsertionAcceptance b v T m hk := by
  let t := T.val⁻¹ / 2
  let P := (canonicalLoopMeasure (b.withParticles m) v T).prod (zeroWindingCycleLaw b t hk)
  let _ := isProbabilityMeasure_canonicalLoopMeasure (b.withParticles m) v T hZ
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  let E := separatedBathAndCycle b v t m k
  have hE : MeasurableSet E := measurableSet_separatedBathAndCycle b v t m k
  have hc := prob_compl_eq_one_sub (μ := P) hE.compl
  rw [compl_compl] at hc
  change ENNReal.ofReal (1-ε) ≤ P E
  rw [hc, ENNReal.ofReal_sub _ hε, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hBad 1

theorem scaledInverseTemperature_le_three_of_normal {ρ : ℝ} (hρ : 0 < ρ)
    (T : Temperature) (hT : idealTemperature ρ ≤ T.val) :
    scaledInverseTemperature ρ T ≤ 3 := by
  let β := scaledInverseTemperature ρ T
  have hβ := scaledInverseTemperature_pos hρ T
  have hRatio : 1 ≤ T.val / idealTemperature ρ := (one_le_div (idealTemperature_pos hρ)).mpr hT
  have hz := Real.one_le_rpow hRatio (by norm_num : (0 : ℝ) ≤ 3/2)
  rw [← scaledIdealDensity_eq hρ T, Real.rpow_neg hβ.le, ← div_eq_mul_inv] at hz
  have hβZ : β ^ (3/2:ℝ) ≤ zetaThreeHalves := (one_le_div (Real.rpow_pos_of_pos hβ _)).mp hz
  exact (Real.rpow_le_rpow_iff hβ.le (by norm_num) (by norm_num : (0:ℝ) < 3/2)).mp
    (hβZ.trans (zetaThreeHalves_le_three.trans
      (Real.self_le_rpow_of_one_le (by norm_num) (by norm_num))))

theorem scaledHalfTime_eq (ρ : ℝ) (T : Temperature) :
    2 * (T.val⁻¹ / 2) / densityLength ρ ^ 2 =
      scaledInverseTemperature ρ T / (4 * Real.pi) := by
  have hp : 4 * Real.pi ≠ 0 := by positivity
  calc
    _ = 1 / (densityLength ρ ^ 2 * T.val) := by simp only [div_eq_mul_inv, mul_inv]; ring
    _ = ((4*Real.pi)/(4*Real.pi)) / (densityLength ρ ^ 2 * T.val) := by rw [div_self hp]
    _ = _ := by unfold scaledInverseTemperature; simp only [div_eq_mul_inv]; ring

theorem eventually_densityScaledRange_le (v : Interaction) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), confinementRange v / densityLength ρ ≤ δ := by
  let R := confinementRange v
  have hR : 0 < R := confinementRange_pos v
  have hδR : 0 < δ^3 / R^3 := div_pos (pow_pos hδ _) (pow_pos hR _)
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hδR).filter_mono nhdsWithin_le_nhds] with ρ hρ hb
  have hρ₀ : 0 < ρ := hρ
  have hℓ := densityLength_pos hρ₀
  apply (pow_le_pow_iff_left₀ (div_nonneg hR.le hℓ.le) hδ.le (by norm_num : (3:ℕ) ≠ 0)).mp
  change (R / densityLength ρ)^3 ≤ δ^3
  rw [div_pow, densityLength_cube hρ₀, div_inv_eq_mul, mul_comm]
  exact (lt_div_iff₀ (pow_pos hR _)).mp hb |>.le

set_option maxHeartbeats 550000 in
private theorem scaled_bathContact_bound (b : Box) {ρ R C Q ε : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hC : 0 < C) (hQ : 0 ≤ Q) (T : Temperature)
    (hT : idealTemperature ρ ≤ T.val) {m k M : ℕ} (hm : m ≤ b.particles) (hk : k ≤ M)
    (hd : b.density ≤ 2*ρ)
    (hs : R / densityLength ρ ≤ min 1 (ε / (4*C*((M:ℝ)+1)*(Q+1)))) :
    2 * (m : ℝ) * (k : ℝ) * (C * (R^3*Q + 2*(T.val⁻¹ / 2)*R) / b.volume) ≤ ε := by
  let ℓ := densityLength ρ
  let s := R / ℓ
  let t := T.val⁻¹ / 2
  have hℓ := densityLength_pos hρ
  have hs₀ : 0 ≤ s := div_nonneg hR.le hℓ.le
  have hs₁ : s ≤ 1 := hs.trans (min_le_left _ _)
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hTime : 2*t/ℓ^2 ≤ 1 := by
    change 2 * (T.val⁻¹ / 2) / densityLength ρ ^ 2 ≤ 1
    rw [scaledHalfTime_eq]
    exact (div_le_one (by positivity)).mpr
      ((scaledInverseTemperature_le_three_of_normal hρ T hT).trans (by linarith [Real.pi_gt_three]))
  have hD : (m:ℝ)/b.volume ≤ 2*ρ :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) b.volume_pos.le).trans hd
  have hScale₁ : ρ*R^3 = s^3 := by
    change ρ*R^3 = (R/densityLength ρ)^3
    rw [div_pow, densityLength_cube hρ, div_inv_eq_mul, mul_comm]
  have hScale₂ : ρ*(2*t)*R = (2*t/ℓ^2)*s := by
    change ρ*(2*t)*R = (2*t/densityLength ρ^2)*(R/densityLength ρ)
    rw [div_mul_div_comm, ← pow_succ, densityLength_cube hρ, div_inv_eq_mul]
    ring
  have hScaled : ρ*(R^3*Q+2*t*R) ≤ s^3*Q+s := by
    rw [mul_add, ← mul_assoc ρ, hScale₁, ← mul_assoc ρ, hScale₂]
    exact add_le_add le_rfl (mul_le_of_le_one_left hs₀ hTime)
  have hs3 : s^3 ≤ s := by
    have hsq : s^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hs₀ hs₁ 2
    rw [pow_succ]
    exact mul_le_of_le_one_left hs₀ hsq
  have hDen : 0 < 4*C*((M:ℝ)+1)*(Q+1) := by positivity
  have hK : (k : ℝ) ≤ (M:ℝ)+1 :=
    (Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one)
  calc
    _ = 2*(k:ℝ)*C*(((m:ℝ)/b.volume)*(R^3*Q+2*t*R)) := by dsimp only [t]; ring
    _ ≤ 2*(k:ℝ)*C*((2*ρ)*(R^3*Q+2*t*R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (by positivity)) (by positivity)
    _ = 4*(k:ℝ)*C*(ρ*(R^3*Q+2*t*R)) := by ring
    _ ≤ 4*(k:ℝ)*C*(s^3*Q+s) := mul_le_mul_of_nonneg_left hScaled (by positivity)
    _ ≤ 4*((M:ℝ)+1)*C*(s^3*Q+s) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hC.le
      exact mul_le_mul_of_nonneg_left hK (by norm_num)
    _ ≤ 4*((M:ℝ)+1)*C*(s*Q+s) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right hs3 hQ) s) (by positivity)
    _ = s*(4*C*((M:ℝ)+1)*(Q+1)) := by ring
    _ ≤ ε := (le_div_iff₀ hDen).mp (hs.trans (min_le_right _ _))

set_option maxHeartbeats 550000 in
/-- For any fixed maximal cycle length, the bath-contact contribution
can be made uniformly small in all normal-temperature sectors. -/
theorem eventually_normalPhase_cycleInsertion_contact_le_plus_self
    (v : Interaction) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, idealTemperature ρ ≤ T.val →
      ∀ᶠ b in thermodynamic ρ, ∀ m ≤ b.particles, ∀ k ≤ M, ∀ hk : 0 < k,
        0 < interactionPartitionFunction (b.withParticles m) v T ∧
          ((canonicalLoopMeasure (b.withParticles m) v T).prod
            (zeroWindingCycleLaw b (T.val⁻¹ / 2) hk))
              (separatedBathAndCycle b v (T.val⁻¹ / 2) m k)ᶜ ≤
            ENNReal.ofReal ε +
              ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
                OAI.HardSphere.Bridge.law
                  (pinnedBridgeTorusContact b.side ((2*k:ℕ) * (T.val⁻¹/2)) (confinementRange v) i j) := by
  obtain ⟨C, hC, hContact⟩ := exists_cycleInsertion_contact_constant
  let R := confinementRange v
  have hR : 0 < R := confinementRange_pos v
  let K := max 0 (Real.log (192 * Real.exp 1 / confinementLowerConstant))
  have hK : 0 ≤ K := le_max_left _ _
  have hLog : 0 ≤ 3 * Real.log (Real.sqrt 2) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by
      rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num))
  let Q := 1 + K + 3 * Real.log (Real.sqrt 2)
  have hQ : 0 ≤ Q := by dsimp only [Q]; linarith
  let δ := min 1 (ε / (4*C*((M:ℝ)+1)*(Q+1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [self_mem_nhdsWithin, eventually_densityScaledRange_le v hδ,
    eventually_normalPhase_partitionFunction_ge_thermalVolume v,
    eventually_normalPhase_klDiv_canonicalHalfIncrementLaw_le v] with ρ hρ hs hLow hEntropy
  have hρ₀ : 0 < ρ := hρ
  intro T hT
  have hd : ∀ᶠ b in thermodynamic ρ, b.density ≤ 2*ρ :=
    ((tendsto_order.mp (tendsto_density_thermodynamic ρ)).2 (2*ρ) (by linarith)).mono (fun _ h ↦ h.le)
  filter_upwards [hLow T hT, hEntropy T hT, hd] with b hb hE hD
  intro m hm k hMk hk
  let A := b.withParticles m
  have hZ : 0 < interactionPartitionFunction A v T :=
    (div_pos (pow_pos (mul_pos confinementLowerConstant_pos (pow_pos (thermalSide_pos A T) _)) _)
      (Nat.cast_pos.mpr (Nat.factorial_pos m))).trans_le (hb m hm)
  have hEnt (i : Fin m) :
      klDiv (canonicalHalfIncrementLaw A v T i) (freeHalfIncrementLaw (T.val⁻¹/2)) ≤ ENNReal.ofReal K :=
    (hE m hm i).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hBound := hContact b v T hk hZ hK hEnt
  have hBath := scaled_bathContact_bound b hρ₀ hR hC hQ T hT hm hMk hD hs
  refine ⟨hZ, hBound.trans ?_⟩
  exact add_le_add_left (ENNReal.ofReal_le_ofReal hBath) _

/-- Singleton insertion is uniformly accepted in the dilute normal phase.
This includes the high-temperature regime, since there is no self-contact
between distinct legs of a singleton. -/
theorem eventually_normalPhase_singleton_cycleInsertion_acceptance (v : Interaction)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, idealTemperature ρ ≤ T.val →
      ∀ᶠ b in thermodynamic ρ, ∀ m ≤ b.particles,
        0 < interactionPartitionFunction (b.withParticles m) v T ∧
          ENNReal.ofReal (1-ε) ≤ cycleInsertionAcceptance b v T m (k := 1) Nat.one_pos := by
  filter_upwards [eventually_normalPhase_cycleInsertion_contact_le_plus_self v 1 hε] with ρ hρ
  intro T hT
  filter_upwards [hρ T hT] with b hb
  intro m hm
  obtain ⟨hZ, hBad⟩ := hb m hm 1 le_rfl Nat.one_pos
  have hEmpty (i : Fin 1) : (Finset.univ.filter (fun j : Fin 1 ↦ i < j)) = ∅ := by
    ext j
    simp [Subsingleton.elim j i]
  simp only [hEmpty, Finset.sum_empty, Finset.sum_const_zero, add_zero] at hBad
  exact ⟨hZ, cycleInsertionAcceptance_ge_of_compl_le b v T Nat.one_pos hZ hε.le hBad⟩

end
end BoseEinstein
