import BoseEinstein.CycleInsertionAcceptance

/-!
# Uniform finite-length acceptance with a lower bound on scaled time

For any bounded family of inserted lengths, the Euclidean self-contact
probabilities tend uniformly to zero as the range shrinks in the density
units. The torus correction vanishes in the thermodynamic limit.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

private theorem eventually_scaledBinContact_le (v : Interaction) (M : ℕ)
    {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k ≤ M, ∀ i j : Fin k, i < j → ∀ d ∈ Icc a b,
      OAI.HardSphere.Bridge.law (pinnedBridgeBinContact d (confinementRange v / densityLength ρ) i j) ≤
        ENNReal.ofReal ε := by
  have hEach (k : Fin (M+1)) (i j : Fin k.val) :
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), i < j → ∀ d ∈ Icc a b,
        OAI.HardSphere.Bridge.law (pinnedBridgeBinContact d (confinementRange v / densityLength ρ) i j) ≤
          ENNReal.ofReal ε := by
    by_cases hij : i < j
    · obtain ⟨r, hr, hBound⟩ := smallRange_pinnedBridgeLegContact ha hab i j hij hε
      filter_upwards [self_mem_nhdsWithin, eventually_densityScaledRange_le v hr] with ρ hρ hR
      have hρ₀ : 0 < ρ := hρ
      intro _ d hd
      exact hBound _ ⟨div_nonneg (confinementRange_pos v).le (densityLength_pos hρ₀).le, hR⟩ d hd
    · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  have hAll := Filter.eventually_all.2 (fun k : Fin (M+1) ↦
    Filter.eventually_all.2 (fun i : Fin k.val ↦ Filter.eventually_all.2 (fun j : Fin k.val ↦ hEach k i j)))
  filter_upwards [hAll] with ρ hρ
  intro k hk i j hij d hd
  exact hρ ⟨k, Nat.lt_succ_of_le hk⟩ i j hij d hd

private theorem eventually_pinnedBridgeWrapTerm_le (ρ A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in thermodynamic ρ, A / (b.side.val/4)^8 ≤ ε := by
  have hL := (tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ) < 4)).2 (tendsto_side_thermodynamic ρ)
  have hPow := (tendsto_pow_atTop (by norm_num : (8:ℕ) ≠ 0)).comp hL
  have hlim : Tendsto (fun b : Box ↦ A / (b.side.val/4)^8) (thermodynamic ρ) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hPow).const_mul A
  exact ((tendsto_order.mp hlim).2 ε hε).mono (fun _ h ↦ h.le)

set_option maxHeartbeats 550000 in
/-- Each pair of distinct inserted legs has a uniformly small contact
probability for finitely many lengths and scaled inverse temperatures
bounded away from zero. -/
theorem eventually_normalPhase_pinnedBridgeTorusContact_le (v : Interaction) (M : ℕ)
    {β₀ ε : ℝ} (hβ₀ : 0 < β₀) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, idealTemperature ρ ≤ T.val →
      β₀ ≤ scaledInverseTemperature ρ T →
      ∀ᶠ b in thermodynamic ρ, ∀ k ≤ M, ∀ i j : Fin k, i < j →
        OAI.HardSphere.Bridge.law
          (pinnedBridgeTorusContact b.side ((2*k:ℕ) * (T.val⁻¹/2)) (confinementRange v) i j)
            ≤ ENNReal.ofReal ε := by
  let a := β₀/(4*Real.pi)
  let dMax := (M:ℝ) + a
  have hπ : 0 < 4*Real.pi := by positivity
  have ha : 0 < a := div_pos hβ₀ hπ
  have hMax : a ≤ dMax := le_add_of_nonneg_left (Nat.cast_nonneg _)
  filter_upwards [self_mem_nhdsWithin,
    eventually_scaledBinContact_le v M ha hMax (half_pos hε)] with ρ hρ hBin
  have hρ₀ : 0 < ρ := hρ
  let ℓ := densityLength ρ
  have hℓ : 0 < ℓ := densityLength_pos hρ₀
  intro T hT hLower
  let β := scaledInverseTemperature ρ T
  let t := T.val⁻¹/2
  have hβ := scaledInverseTemperature_pos hρ₀ T
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hβ₁ : β/(4*Real.pi) ≤ 1 :=
    (div_le_one hπ).mpr
      ((scaledInverseTemperature_le_three_of_normal hρ₀ T hT).trans (by linarith [Real.pi_gt_three]))
  let A := pinnedBridgeBinMomentConstant * (4*(M:ℝ)*t)^4
  filter_upwards [eventually_pinnedBridgeWrapTerm_le ρ A (half_pos hε)] with b hWrap
  intro k hk i j hij
  let d := ((2*k:ℕ):ℝ)*t
  have hD : 0 ≤ d := by dsimp only [d]; positivity
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast i.pos
  have hkM : (k:ℝ) ≤ M := Nat.cast_le.mpr hk
  have hTime : d/ℓ^2 = (k:ℝ)*(β/(4*Real.pi)) := by
    change ((2*k:ℕ):ℝ)*t/ℓ^2 = _
    have hd : ((2*k:ℕ):ℝ)*t/ℓ^2 = (k:ℝ)*(2*t/ℓ^2) := by push_cast; ring
    rw [hd]
    exact congrArg ((k:ℝ) * ·) (scaledHalfTime_eq ρ T)
  have hLo : a ≤ d/ℓ^2 := by
    rw [hTime]
    calc
      _ ≤ β/(4*Real.pi) := div_le_div_of_nonneg_right hLower hπ.le
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁ (div_nonneg hβ.le hπ.le)
  have hHi : d/ℓ^2 ≤ dMax := by
    rw [hTime]
    apply (mul_le_of_le_one_right (Nat.cast_nonneg k) hβ₁).trans
    exact hkM.trans (le_add_of_nonneg_right ha.le)
  have hB := hBin k hk i j hij (d/ℓ^2) ⟨hLo, hHi⟩
  have hTorus := measure_pinnedBridgeTorusContact_le b.side (r := confinementRange v) hD i j
  rw [pinnedBridgeBinContact_scale hD hℓ i j] at hTorus
  have hWrap' : pinnedBridgeBinMomentConstant * (2*d)^4 / (b.side.val/4)^8 ≤ ε/2 := by
    refine le_trans ?_ hWrap
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ pinnedBridgeBinMomentConstant_nonneg
    have hh : 2*d ≤ 4*(M:ℝ)*t := by
      have he : 2*d = 4*(k:ℝ)*t := by dsimp only [d]; push_cast; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkM (by norm_num)) ht.le
    exact pow_le_pow_left₀ (mul_nonneg zero_le_two hD) hh 4
  calc
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) :=
      hTorus.trans (add_le_add hB (ENNReal.ofReal_le_ofReal hWrap'))
    _ = _ := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; congr 1; ring

set_option maxHeartbeats 550000 in
/-- Uniform acceptance for all bath sectors and all positive cycle lengths
up to a fixed cutoff, in the dilute normal phase with a positive lower
bound on the scaled inverse temperature. -/
theorem eventually_normalPhase_cycleInsertion_acceptance_of_scaledInverseTemperature_ge
    (v : Interaction) (M : ℕ) {β₀ ε : ℝ} (hβ₀ : 0 < β₀) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, idealTemperature ρ ≤ T.val →
      β₀ ≤ scaledInverseTemperature ρ T →
      ∀ᶠ b in thermodynamic ρ, ∀ m ≤ b.particles, ∀ k ≤ M, ∀ hk : 0 < k,
        0 < interactionPartitionFunction (b.withParticles m) v T ∧
          ENNReal.ofReal (1-ε) ≤ cycleInsertionAcceptance b v T m hk := by
  let η := ε/(2*((M:ℝ)+1)^2)
  have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [eventually_normalPhase_cycleInsertion_contact_le_plus_self v M (half_pos hε),
    eventually_normalPhase_pinnedBridgeTorusContact_le v M hβ₀ hη] with ρ hBath hSelf
  intro T hT hLower
  filter_upwards [hBath T hT, hSelf T hT hLower] with b hBathB hSelfB
  intro m hm k hk hk₀
  obtain ⟨hZ, hBad⟩ := hBathB m hm k hk hk₀
  let U (i j : Fin k) := OAI.HardSphere.Bridge.law (pinnedBridgeTorusContact b.side
    ((2*k:ℕ)*(T.val⁻¹/2)) (confinementRange v) i j)
  have hSum : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), U i j) ≤
      ENNReal.ofReal (ε/2) := by
    calc
      _ ≤ ∑ i : Fin k, ∑ _j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), ENNReal.ofReal η :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hSelfB k hk i j (Finset.mem_filter.mp hj).2
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ENNReal.ofReal η := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ zero_le)
      _ = ENNReal.ofReal ((k:ℝ)^2 * η) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [pow_two, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg k)),
          ENNReal.ofReal_mul (Nat.cast_nonneg k),
          ENNReal.ofReal_natCast, mul_assoc]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hK : (k:ℝ)^2 ≤ ((M:ℝ)+1)^2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k)
            ((Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one)) 2
        refine (mul_le_mul_of_nonneg_right hK hη.le).trans_eq ?_
        dsimp only [η]
        have hM' : ((M:ℝ)+1) ≠ 0 := by positivity
        field_simp [hM']
  refine ⟨hZ, cycleInsertionAcceptance_ge_of_compl_le b v T hk₀ hZ hε.le (hBad.trans ?_)⟩
  calc
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add le_rfl hSum
    _ = _ := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; congr 1; ring
/-- The finite-length acceptance bound in the temperature regime used
for the multi-step renewal argument. -/
theorem eventually_normalPhase_cycleInsertion_acceptance_of_scaledInverseTemperature_power_ge_half
    (v : Interaction) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, idealTemperature ρ ≤ T.val →
      (1/2 : ℝ) ≤ scaledInverseTemperature ρ T ^ (3/2 : ℝ) →
      ∀ᶠ b in thermodynamic ρ, ∀ m ≤ b.particles, ∀ k ≤ M, ∀ hk : 0 < k,
        0 < interactionPartitionFunction (b.withParticles m) v T ∧
          ENNReal.ofReal (1-ε) ≤ cycleInsertionAcceptance b v T m hk := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_normalPhase_cycleInsertion_acceptance_of_scaledInverseTemperature_ge v M
      (β₀ := 1/2) (by norm_num) hε] with ρ hρ hA
  have hρ₀ : 0 < ρ := hρ
  intro T hT hβ
  apply hA T hT
  have hp := scaledInverseTemperature_pos hρ₀ T
  rcases le_total (scaledInverseTemperature ρ T) 1 with h | h
  · exact hβ.trans (Real.rpow_le_self_of_le_one hp.le h (by norm_num))
  · exact (show (1/2 : ℝ) ≤ 1 by norm_num).trans h

end
end BoseEinstein
