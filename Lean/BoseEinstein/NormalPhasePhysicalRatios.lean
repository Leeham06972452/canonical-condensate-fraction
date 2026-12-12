import BoseEinstein.PhysicalCycleInsertion
import BoseEinstein.CycleInsertionSmallRange
import BoseEinstein.NormalCycleRatios

/-!
# Normal-phase partition ratios

The singleton and finite-length acceptance bounds give geometric deletion
ratios throughout the normal phase. The renewal prefactor can be chosen
independently of temperature and density for a fixed temperature margin.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

private def tiltedIdealSum (M : ℕ) (z : ℝ) : ℝ :=
  ∑ n ∈ Finset.range M, z ^ (n + 1) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))

private theorem tiltedIdealSum_pos {M : ℕ} (hM : 0 < M) {z : ℝ} (hz : 0 < z) :
    0 < tiltedIdealSum M z := by
  unfold tiltedIdealSum
  have h : 0 < z ^ (0 + 1) * (((0 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
    mul_pos (pow_pos hz _) (Real.rpow_pos_of_pos (by positivity) _)
  exact h.trans_le (Finset.single_le_sum
    (f := fun n : ℕ ↦ z ^ (n + 1) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
    (fun n _ ↦ mul_nonneg (pow_nonneg hz.le _) (Real.rpow_nonneg (by positivity) _))
    (Finset.mem_range.mpr hM))

private def cycleRenewalConstant (M : ℕ) (z : ℝ) : ℝ := ((z / tiltedIdealSum M z) ^ M)⁻¹

private theorem cycleRenewalConstant_one {z : ℝ} (hz : 0 < z) :
    cycleRenewalConstant 1 z = 1 := by
  simp [cycleRenewalConstant, tiltedIdealSum, hz.ne']

set_option maxHeartbeats 600000 in
private theorem partitionRatios_of_cycleInsertionAcceptance {ρ : ℝ} (hρ : 0 < ρ)
    (b : Box) (v : Interaction) (T : Temperature)
    {M : ℕ} (hM : 0 < M) {q z : ℝ} (hq : 0 < q) (hz : 0 < z)
    (hZ : ∀ m ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles m) v T)
    (hacc : ∀ m ≤ b.particles, ∀ n < M,
      ENNReal.ofReal q ≤ cycleInsertionAcceptance b v T m (Nat.succ_pos n))
    (hdom : (scaledBox hρ b).density ≤
      ∑ n ∈ Finset.range M, z ^ (n + 1) * (q * idealCycleCoefficient (scaledInverseTemperature ρ T) n))
    {k : ℕ} (hk : k ≤ b.particles) :
    interactionPartitionFunction (b.withParticles (b.particles - k)) v T /
      interactionPartitionFunction b v T ≤ cycleRenewalConstant M z * z ^ k := by
  let N := b.particles
  let Z (j : ℕ) := interactionPartitionFunction (b.withParticles j) v T
  let V := (scaledBox hρ b).volume
  let β := scaledInverseTemperature ρ T
  let a (n : ℕ) := q * idealCycleCoefficient β n
  have hβ : 0 < β := scaledInverseTemperature_pos hρ T
  have ha (n : ℕ) : 0 < a n := mul_pos hq (idealCycleCoefficient_pos hβ n)
  have hInsert (j : ℕ) (hj : j ≤ N) :
      (∑ n ∈ Finset.range (min j M), a n * Z (j - (n + 1))) ≤ (j : ℝ) / V * Z j := by
    by_cases hj₀ : j = 0
    · simp [hj₀]
    · exact partition_cycle_insertion_le hρ (b.withParticles j) v T (Nat.pos_of_ne_zero hj₀)
        (fun m hm ↦ hZ m (hm.trans hj)) M hq.le
        (fun n hn ↦ hacc _ ((Nat.sub_le _ _).trans hj) n ((lt_min_iff.mp hn).2))
  have hRatio := partition_ratio_le_of_cycle_insertion (N := N) hM (scaledBox hρ b).volume_pos hz
    (fun n _ ↦ (ha n).le) (ha 0) hZ hInsert hdom hk
  let A := q * β ^ (-(3 / 2 : ℝ))
  have hA : 0 < A := mul_pos hq (Real.rpow_pos_of_pos hβ _)
  have haFactor (n : ℕ) : a n = A * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [a, idealCycleCoefficient, A]
    rw [Real.mul_rpow (by positivity) hβ.le]
    ring
  have haZero : a 0 = A := by simp [haFactor]
  have hsum : (∑ n ∈ Finset.range M, z ^ (n + 1) * a n) = A * tiltedIdealSum M z := by
    rw [tiltedIdealSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [haFactor]
    ring
  have hnorm : z * a 0 / (∑ n ∈ Finset.range M, z ^ (n + 1) * a n) = z / tiltedIdealSum M z := by
    rw [haZero, hsum]
    field_simp [hA.ne', (tiltedIdealSum_pos hM hz).ne']
  rw [hnorm] at hRatio
  have hb : b.withParticles N = b := by cases b; rfl
  simpa only [Z, hb, cycleRenewalConstant] using hRatio

private theorem eventually_scaledDensity_lt {ρ d : ℝ} (hρ : 0 < ρ) (hd : 1 < d) :
    ∀ᶠ b in thermodynamic ρ, (scaledBox hρ b).density < d :=
  (tendsto_order.1 ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox hρ))).2 d hd

set_option maxHeartbeats 650000 in
/-- Uniform geometric decay of the physical deletion ratios above the ideal
temperature by a fixed relative margin. -/
theorem exists_normalPhase_partitionRatios (v : Interaction) {ε : ℝ} (hε : 0 < ε) :
    ∃ C z : ℝ, 0 ≤ C ∧ 0 < z ∧ z < 1 ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature,
        (1 + ε) * idealTemperature ρ ≤ T.val →
          ∀ᶠ b in thermodynamic ρ, 0 < interactionPartitionFunction b v T ∧
            ∀ k ≤ b.particles,
              interactionPartitionFunction (b.withParticles (b.particles - k)) v T /
                interactionPartitionFunction b v T ≤ C * z ^ k := by
  obtain ⟨M, hM, z₀, hz₀, hz₁, hmargin⟩ := exists_uniform_normal_cycle_margin hε
  let q := (1 + ε / 4) / (1 + ε / 2)
  have hq₀ : 0 < q := div_pos (by positivity) (by positivity)
  have hq₁ : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hqEq : q * (1 + ε / 2) = 1 + ε / 4 := div_mul_cancel₀ _ (by positivity)
  let C := max (cycleRenewalConstant M z₀) 1
  let z := max z₀ (3 / 4)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  have hz : 0 < z := hz₀.trans_le (le_max_left _ _)
  have hz' : z < 1 := max_lt hz₁ (by norm_num)
  refine ⟨C, z, hC, hz, hz', ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    eventually_normalPhase_singleton_cycleInsertion_acceptance v (ε := 1/4) (by norm_num),
    eventually_normalPhase_cycleInsertion_acceptance_of_scaledInverseTemperature_power_ge_half v M
      (sub_pos.mpr hq₁)] with ρ hρ hSingle hMany
  have hρ₀ : 0 < ρ := hρ
  intro T hT
  have hTemp : idealTemperature ρ ≤ T.val := by
    have hI := idealTemperature_pos hρ₀
    nlinarith
  let β := scaledInverseTemperature ρ T
  have hβ : 0 < β := scaledInverseTemperature_pos hρ₀ T
  by_cases hβ₁ : (1 / 2 : ℝ) ≤ β ^ (3 / 2 : ℝ)
  · have hIdeal : 1 + ε ≤ zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
      rw [scaledIdealDensity_eq hρ₀]
      have hR : 1 + ε ≤ T.val / idealTemperature ρ := (le_div_iff₀ (idealTemperature_pos hρ₀)).2 hT
      exact (Real.self_le_rpow_of_one_le (by linarith : 1 ≤ 1 + ε) (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans
        (Real.rpow_le_rpow (by positivity) hR (by norm_num))
    have hTilt : 1 + ε / 4 <
        ∑ n ∈ Finset.range M, z₀ ^ (n + 1) * (q * idealCycleCoefficient β n) := by
      calc
        _ = q * (1 + ε / 2) := hqEq.symm
        _ < q * ∑ n ∈ Finset.range M, z₀ ^ (n + 1) * idealCycleCoefficient β n :=
          mul_lt_mul_of_pos_left (hmargin β hβ hIdeal) hq₀
        _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
    filter_upwards [hMany T hTemp hβ₁, eventually_scaledDensity_lt hρ₀ (show 1 < 1 + ε/4 by linarith)] with b hb hd
    have hZ (m : ℕ) (hm : m ≤ b.particles) : 0 < interactionPartitionFunction (b.withParticles m) v T :=
      (hb m hm 1 hM Nat.one_pos).1
    have hAcc (m : ℕ) (hm : m ≤ b.particles) (n : ℕ) (hn : n < M) :
        ENNReal.ofReal q ≤ cycleInsertionAcceptance b v T m (Nat.succ_pos n) := by
      simpa only [sub_sub_cancel] using (hb m hm (n + 1) (Nat.succ_le_of_lt hn) (Nat.succ_pos n)).2
    have hb₀ : b.withParticles b.particles = b := by cases b; rfl
    refine ⟨hb₀ ▸ hZ _ le_rfl, fun k hk ↦ ?_⟩
    refine (partitionRatios_of_cycleInsertionAcceptance hρ₀ b v T hM hq₀ hz₀ hZ hAcc
      (hd.trans hTilt).le hk).trans ?_
    exact mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ hz₀.le (le_max_left _ _) k) (pow_nonneg hz₀.le _) hC
  · have hR : 2 < idealCycleCoefficient β 0 := by
      rw [idealCycleCoefficient, Nat.cast_zero, zero_add, one_mul, Real.rpow_neg hβ.le]
      rw [← one_div]
      exact (lt_div_iff₀ (Real.rpow_pos_of_pos hβ _)).2 (by linarith [lt_of_not_ge hβ₁])
    have hTilt : (9 / 8 : ℝ) <
        ∑ n ∈ Finset.range 1, (3 / 4 : ℝ) ^ (n + 1) * ((3 / 4 : ℝ) * idealCycleCoefficient β n) := by
      simp only [Finset.sum_range_one, zero_add, pow_one]
      linarith
    filter_upwards [hSingle T hTemp, eventually_scaledDensity_lt hρ₀ (show 1 < (9 / 8 : ℝ) by norm_num)] with b hb hd
    have hZ (m : ℕ) (hm : m ≤ b.particles) : 0 < interactionPartitionFunction (b.withParticles m) v T :=
      (hb m hm).1
    have hAcc (m : ℕ) (hm : m ≤ b.particles) (n : ℕ) (hn : n < 1) :
        ENNReal.ofReal (3 / 4) ≤ cycleInsertionAcceptance b v T m (Nat.succ_pos n) := by
      have hn₀ : n = 0 := by omega
      subst n
      simpa only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using (hb m hm).2
    have hb₀ : b.withParticles b.particles = b := by cases b; rfl
    refine ⟨hb₀ ▸ hZ _ le_rfl, fun k hk ↦ ?_⟩
    refine (partitionRatios_of_cycleInsertionAcceptance hρ₀ b v T Nat.one_pos
      (show 0 < (3 / 4 : ℝ) by norm_num) (show 0 < (3 / 4 : ℝ) by norm_num) hZ hAcc
      (hd.trans hTilt).le hk).trans ?_
    rw [cycleRenewalConstant_one (by norm_num : (0 : ℝ) < 3 / 4)]
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) k)
      (by positivity) hC

/-- The physical canonical occupation law satisfies the volume-independent
expected zero-mode count bound of the normal phase. -/
theorem canonical_normalPhaseCountEstimate (v : Interaction) :
    NormalPhaseCountEstimate (canonicalOccupationLaw v) := by
  apply normalPhaseCountEstimate_of_partitionRatios
  intro ε hε
  obtain ⟨C, z, hC, hz, hz₁, h⟩ := exists_normalPhase_partitionRatios v hε
  filter_upwards [h] with ρ hρ
  intro T hT
  exact ⟨C, z, hC, hz.le, hz₁, hρ T hT⟩

/-- The upper thermodynamic condensate density vanishes in the normal phase. -/
theorem canonical_upperCondensateDensity_eq_zero_above_ideal (v : Interaction)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature,
      (1 + ε) * idealTemperature ρ ≤ T.val →
        upperCondensateDensity (canonicalOccupationLaw v) ρ T = 0 :=
  upperCondensateDensity_eq_zero_above_ideal _ (canonical_normalPhaseCountEstimate v) hε

/-- In the normal phase the iterated low-momentum occupation error vanishes. -/
theorem canonical_cutoffLimitError_eq_zero_above_ideal (v : Interaction)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature,
      (1 + ε) * idealTemperature ρ ≤ T.val →
        cutoffLimitError (canonicalOccupationLaw v) ρ T = 0 := by
  obtain ⟨C, z, hC, hz, hz₁, h⟩ := exists_normalPhase_partitionRatios v hε
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), h] with ρ hρ hR
  have hρ₀ : 0 < ρ := hρ
  intro T hT
  have hIdeal : idealFraction ρ T = 0 := by
    unfold idealFraction
    refine max_eq_right (sub_nonpos.mpr ?_)
    apply Real.one_le_rpow _ (by norm_num)
    refine (le_div_iff₀ (idealTemperature_pos hρ₀)).2 ?_
    rw [one_mul]
    exact (le_mul_of_one_le_left (idealTemperature_pos hρ₀).le (by linarith : 1 ≤ 1 + ε)).trans hT
  refine cutoffLimitError_eq_zero_of_modeCount_bound _ hρ₀ T hIdeal
    (C := C * z / (1 - z)) (by positivity) ?_
  filter_upwards [eventually_particles_pos hρ₀, hR T hT] with b hN hb
  exact modeMeanCount_le_geometric_of_partitionRatios b v T hN hb.1 hC hz.le hz₁ hb.2

end
end BoseEinstein
