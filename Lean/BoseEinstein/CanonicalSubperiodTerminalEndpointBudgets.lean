import BoseEinstein.CanonicalSubperiodTerminalObservedProfiles
import BoseEinstein.DeletionTransportSubperiodRouteBathScales

/-! # Uniform numerical budgets for the tagged terminal endpoints -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment.WholePeriodBath
open scoped Topology ENNReal

noncomputable section

private theorem tendsto_terminalPositiveRpow {p : ℝ} (hp : 0 < p) :
    Tendsto (fun u : ℝ ↦ u ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  rw [ContinuousAt, Real.zero_rpow hp.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

set_option maxHeartbeats 1100000 in
/-- At fixed terminal scale and bounded caps, the actual tagged replacement
cost tends to zero uniformly in the box and radius. The marking probability
may decay like the inverse square of the mesh width. -/
theorem eventually_canonicalSubperiodTerminalEndpointExclusionBudgets
    (cap : ℕ) {G t₀ αmin densityCap ε δmax : ℝ}
    (hG : 0 ≤ G) (ht₀ : 0 < t₀) (hα : 0 < αmin) (hDensity : 0 ≤ densityCap)
    (hε : 0 < ε) (hδ : 0 < δmax) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ R ≥ (1 : ℝ), ∀ anchorCap visitorCap : ℕ,
      anchorCap ≤ cap → visitorCap ≤ cap → ∀ (α V : ℝ), αmin ≤ α * R ^ 2 → (t₀ ^ 2 * R / 4) ^ 3 ≤ V →
      let clearance := u ^ (1 / 16 : ℝ)
      let excluded := ((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)
      let loss := (G / R ^ 3) * ((anchorCap : ℝ) * (4 * Real.pi * clearance ^ 3))
      0 ≤ clearance ∧ clearance ≤ R ∧ excluded ≤ R ^ 3 / 2 ∧ excluded / V < min 1 δmax ∧
        0 ≤ loss ∧ loss < 1 ∧ loss / (α * V) * (densityCap * (4 * Real.pi * (7 * R) ^ 3)) ≤ ε := by
  let γ := (t₀ ^ 2 / 4) ^ 3
  let capVolume := (2 * (cap : ℝ)) * (4 * Real.pi)
  let C := densityCap * (4 * Real.pi * (7 : ℝ) ^ 3) / (αmin * γ)
  let s (u : ℝ) := u ^ (1 / 16 : ℝ)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hs := tendsto_terminalPositiveRpow (show 0 < (1 / 16 : ℝ) by norm_num)
  have hB := (hs.pow 3).const_mul capVolume
  have hG' := hB.const_mul G
  have hCost := hG'.mul_const C
  simp only [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_mul] at hB hG' hCost
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hs).2 1 zero_lt_one,
    (tendsto_order.1 hB).2 (min (1 / 2 : ℝ) (γ * min 1 δmax)) (lt_min (by norm_num) (mul_pos hγ (lt_min zero_lt_one hδ))),
    (tendsto_order.1 hG').2 1 zero_lt_one, (tendsto_order.1 hCost).2 ε hε] with u hu hu₁ hVol hLoss hCostU
  intro R hR anchorCap visitorCap hAnchor hVisitor α V hMark hFloor clearance excluded loss
  have hu₀ : 0 < u := hu
  have hs₀ : 0 ≤ clearance := by dsimp only [clearance]; positivity
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hR₂ : 0 < R ^ 2 := pow_pos hR₀ 2
  have hR₃ : 0 < R ^ 3 := pow_pos hR₀ 3
  have hα₀ : 0 < α := pos_of_mul_pos_left (hα.trans_le hMark) hR₂.le
  have hV : γ * R ^ 3 ≤ V := by
    convert hFloor using 1
    dsimp only [γ]
    ring
  have hV₀ : 0 < V := (mul_pos hγ hR₃).trans_le hV
  have hVolCap : excluded ≤ capVolume * clearance ^ 3 := by
    have hCast : ((visitorCap + anchorCap : ℕ) : ℝ) ≤ 2 * (cap : ℝ) := by exact_mod_cast (show visitorCap + anchorCap ≤ 2 * cap by omega)
    dsimp only [excluded, capVolume]
    exact (mul_le_mul_of_nonneg_right hCast (show 0 ≤ 4 * Real.pi * clearance ^ 3 by positivity)).trans_eq (by ring)
  have hInner : (anchorCap : ℝ) * (4 * Real.pi * clearance ^ 3) ≤ capVolume * clearance ^ 3 := by
    have hCast : (anchorCap : ℝ) ≤ 2 * (cap : ℝ) := by exact_mod_cast (show anchorCap ≤ 2 * cap by omega)
    unfold capVolume
    exact (mul_le_mul_of_nonneg_right hCast (show 0 ≤ 4 * Real.pi * clearance ^ 3 by positivity)).trans_eq (by ring)
  have hLossCap : loss ≤ G * (capVolume * clearance ^ 3) := by
    exact mul_le_mul (div_le_self hG (one_le_pow₀ hR)) hInner (by positivity) hG
  have hRatio : excluded / V < min 1 δmax := by
    apply (div_lt_iff₀ hV₀).mpr
    refine (hVolCap.trans_lt (hVol.trans_le (min_le_right _ _))).trans_le ?_
    rw [mul_comm γ]
    exact mul_le_mul_of_nonneg_left (le_trans (le_mul_of_one_le_right hγ.le (one_le_pow₀ hR)) hV)
      (le_min zero_le_one hδ.le)
  have hClear : clearance ≤ R := hu₁.le.trans hR
  have hHome : excluded ≤ R ^ 3 / 2 := by
    have hHalf := hVolCap.trans (hVol.le.trans (min_le_left _ _))
    exact hHalf.trans (div_le_div_of_nonneg_right (one_le_pow₀ hR) (by norm_num))
  have hK : 0 ≤ loss := by dsimp only [loss]; positivity
  have hMarkV : αmin * γ * R ≤ α * V := by
    calc
      _ ≤ (α * R ^ 2) * γ * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMark hγ.le) hR₀.le
      _ = α * (γ * R ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hV hα₀.le
  have hLossScaled : loss * R ^ 2 ≤ G * (capVolume * clearance ^ 3) := by
    change (G / R ^ 3) * ((anchorCap : ℝ) * (4 * Real.pi * clearance ^ 3)) * R ^ 2 ≤ _
    have hScale : G / R ^ 3 * R ^ 2 = G / R := by field_simp
    rw [mul_right_comm, hScale]
    exact mul_le_mul (div_le_self hG hR) hInner (by positivity) hG
  have hReplace : loss / (α * V) * (densityCap * (4 * Real.pi * (7 * R) ^ 3)) ≤ ε := by
    have hMarkV₀ : 0 < αmin * γ * R := by positivity
    calc
      _ ≤ loss / (αmin * γ * R) * (densityCap * (4 * Real.pi * (7 * R) ^ 3)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK hMarkV₀ hMarkV) (by positivity)
      _ = (loss * R ^ 2) * C := by dsimp only [C]; field_simp
      _ ≤ G * (capVolume * clearance ^ 3) * C := mul_le_mul_of_nonneg_right hLossScaled hC
      _ ≤ ε := hCostU.le
  exact ⟨hs₀, hClear, hHome, hRatio, hK, hLossCap.trans_lt hLoss, hReplace⟩

/-- One tolerance controls all four factors in the profile bound. It can
be fixed before choosing the positive terminal time scale. -/
theorem exists_terminalEndpointProfileTolerance {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < 1 / 2 ∧
      ∀ (t₀ winding fraction excluded : ℝ), 0 ≤ t₀ → t₀ ≤ s → 0 ≤ winding → winding ≤ s →
        1 - s ≤ fraction → excluded ≤ s →
        0 < deletionTerminalPairFactor t₀ (fun _ ↦ winding) (fun _ ↦ fraction) excluded ∧
        deletionTerminalPairFactor t₀ (fun _ ↦ winding) (fun _ ↦ fraction) excluded ≤ 1 + ε := by
  have h : Tendsto (fun s : ℝ ↦ deletionTerminalPairFactor s (fun _ ↦ s) (fun _ ↦ 1 - s) s) (𝓝[>] 0) (𝓝 1) := by
    have hId : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hFraction : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[>] 0) (𝓝 1) := by
      have hOne : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
      simpa only [sub_zero] using hOne.sub hId
    exact tendsto_deletionTerminalPairFactor _ _ _ _ hId (fun _ ↦ hId) (fun _ ↦ hFraction) hId
  have hEvent : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < 1 / 2 ∧
      deletionTerminalPairFactor s (fun _ ↦ s) (fun _ ↦ 1 - s) s < 1 + ε := by
    have hId : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hSmall := (tendsto_order.1 hId).2 (1 / 2) (by norm_num)
    filter_upwards [self_mem_nhdsWithin, hSmall, (tendsto_order.1 h).2 (1 + ε) (by linarith)] with s hs hs' hcost
    exact ⟨hs, hs', hcost⟩
  obtain ⟨s, hs, hs', hcost⟩ := hEvent.exists
  refine ⟨s, hs, hs', ?_⟩
  intro t₀ winding fraction excluded _ hTime hW₀ hW hFraction hExcluded
  have hsf : 0 < 1 - s := by linarith
  have hf : 0 < fraction := hsf.trans_le hFraction
  have he : 0 < 1 - excluded := by linarith
  unfold deletionTerminalPairFactor at hcost ⊢
  simp only [Fin.prod_univ_two] at hcost ⊢
  refine ⟨by positivity, LE.le.trans ?_ hcost.le⟩
  gcongr

private theorem endpointFraction_of_smallConfinement {c s timeScale : ℝ} {M : ℝ≥0∞}
    (hM : M < ∞) (hs : 0 < s) (hTime : 0 < timeScale)
    (hCap : timeScale ≤ c / ((2 / s) * (M.toReal + 1))) :
    M * ENNReal.ofReal (Real.exp (-c / timeScale)) ≤ ENNReal.ofReal (s / 2) := by
  let d := (2 / s) * (M.toReal + 1)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hRatio : d ≤ c / timeScale := by
    apply (le_div_iff₀ hTime).mpr
    simpa only [mul_comm d] using (le_div_iff₀ hd).mp hCap
  have hx : d ≤ Real.exp (c / timeScale) := by
    have he := Real.add_one_le_exp (c / timeScale)
    linarith only [hRatio, he]
  have hExp : Real.exp (-c / timeScale) ≤ d⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ hd hx
  have hLower : M.toReal * d⁻¹ ≤ s / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hd]
    have hCancel : (s / 2) * d = M.toReal + 1 := by dsimp only [d]; field_simp
    rw [hCancel]
    linarith
  have hReal := (mul_le_mul_of_nonneg_left hExp ENNReal.toReal_nonneg).trans hLower
  rw [← ENNReal.ofReal_toReal hM.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hReal

open OAI.HardSphere.Wiener (normPowerMean_nonneg)
open private armMeshLoss_le_of_time_le terminalWindingRemainder_le_of_time_le
  from BoseEinstein.DeletionTransportSubperiodRouteBathScales

/-- After the time-ratio choice, the mesh and local bath losses can be
absorbed into the same small tolerance at all bounded arm durations. -/
theorem eventually_subperiodTerminalFraction_budget {c s timeScale rMax : ℝ} {M : ℝ≥0∞}
    (visitorCap : ℕ) (hM : M < ∞) (hs : 0 < s) (hTime : 0 < timeScale)
    (hCap : timeScale ≤ c / ((2 / s) * (M.toReal + 1))) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ r : ℝ, 0 < r → r ≤ rMax →
      ENNReal.ofReal (1 - s) ≤ 1 - (M * ENNReal.ofReal (Real.exp (-c / timeScale)) +
        deletionArmMeshLoss r u + DeletionArmBathGeometry.bathLoss r visitorCap u) := by
  let a := (rMax + 1) * deletionArmBinMomentConstant 8 * (Real.sqrt 2 / (1 / 160)) ^ 8
  let b := (rMax + 1) * deletionArmBinMomentConstant 32 * (Real.sqrt 2 / (1 / 16)) ^ 32
  let k := (visitorCap : ℝ) * (rMax + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3
  let C (u : ℝ) := a * u ^ (1 / 4 : ℝ) + b * u ^ (13 / 20 : ℝ) + k * u ^ (11 / 40 : ℝ)
  have hC : Tendsto C (𝓝[>] 0) (𝓝 0) := by
    simpa only [C, mul_zero, add_zero] using
      (((tendsto_terminalPositiveRpow (show 0 < (1 / 4 : ℝ) by norm_num)).const_mul a).add
        ((tendsto_terminalPositiveRpow (show 0 < (13 / 20 : ℝ) by norm_num)).const_mul b)).add
          ((tendsto_terminalPositiveRpow (show 0 < (11 / 40 : ℝ) by norm_num)).const_mul k)
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hC).2 (s / 2) (by positivity)] with u hu hCsmall
  intro r hr hrMax
  have hu₀ : 0 < u := hu
  have hMesh := armMeshLoss_le_of_time_le hrMax hu₀.le
  have hBath : DeletionArmBathGeometry.bathLoss r visitorCap u ≤
      DeletionArmBathGeometry.bathLoss rMax visitorCap u := by
    unfold DeletionArmBathGeometry.bathLoss
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hConf := endpointFraction_of_smallConfinement (M := M) hM hs hTime hCap
  have hBudget : deletionArmMeshLoss rMax u + DeletionArmBathGeometry.bathLoss rMax visitorCap u ≤
      ENNReal.ofReal (s / 2) := by
    have hrMax₀ : 0 ≤ rMax := hr.le.trans hrMax
    have hMoment (n : ℕ) : 0 ≤ deletionArmBinMomentConstant n := by
      unfold deletionArmBinMomentConstant
      exact mul_nonneg (by positivity) (normPowerMean_nonneg n)
    have ha : 0 ≤ a := by dsimp only [a]; exact mul_nonneg (mul_nonneg (by positivity) (hMoment 8)) (by positivity)
    have hb : 0 ≤ b := by dsimp only [b]; exact mul_nonneg (mul_nonneg (by positivity) (hMoment 32)) (by positivity)
    have hEq : deletionArmMeshLoss rMax u + DeletionArmBathGeometry.bathLoss rMax visitorCap u = ENNReal.ofReal (C u) := by
      change ENNReal.ofReal (a * u ^ (1 / 4 : ℝ)) + ENNReal.ofReal (b * u ^ (13 / 20 : ℝ)) +
        ENNReal.ofReal (k * u ^ (11 / 40 : ℝ)) = _
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [← ENNReal.ofReal_add (by positivity) (by dsimp only [k]; positivity)]
    exact hEq.trans_le (ENNReal.ofReal_le_ofReal hCsmall.le)
  calc
    _ = 1 - ENNReal.ofReal s := by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hs.le]
    _ ≤ _ := by
      apply tsub_le_tsub_left _ _
      calc
        _ = M * ENNReal.ofReal (Real.exp (-c / timeScale)) +
            (deletionArmMeshLoss r u + DeletionArmBathGeometry.bathLoss r visitorCap u) := add_assoc _ _ _
        _ ≤ ENNReal.ofReal (s / 2) + ENNReal.ofReal (s / 2) := add_le_add hConf ((add_le_add hMesh hBath).trans hBudget)
        _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

set_option maxHeartbeats 2500000 in
/-- The tagged endpoint bounds along the physical scale order. First
choose the dimensionless terminal time, then bound the physical mesh
scale, take small positive regularity, and take large boxes. The same
subdivision works in every home site of a given box. The dimensionless
time threshold is fixed before either cap. -/
theorem exists_eventually_canonicalSubperiodTerminalEndpointBounds_uniformCaps
    {ι : Type*} {f : Filter ι} (box : ι → Box) (hL : Tendsto (fun i ↦ (box i).side.val) f atTop)
    {B αmin densityCap profileError replacementError : ℝ}
    (hB : 1 ≤ B) (hαmin : 0 < αmin) (hDensity₀ : 0 ≤ densityCap)
    (hProfileError : 0 < profileError) (hReplacementError : 0 < replacementError) :
    ∃ threshold > (0 : ℝ), ∀ t₀ : ℝ, 0 < t₀ → t₀ < threshold →
      ∃ G > (0 : ℝ), ∀ (anchorCap visitorCap : ℕ) (Rmax : ℝ), 1 ≤ Rmax →
        ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ i in f,
        ∀ (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r),
          0 < l → l + r = T.val⁻¹ / 2 → 0 < interactionPartitionFunction (box i) v T →
          confinementRange v ≤ u ^ (4 / 5 : ℝ) → ((box i).particles : ℝ) / (box i).side.val ^ 3 ≤ densityCap →
          ∀ (baseline : OpenArmPhysicalFreezeRecord (Fin (box i).particles) (Fin (box i).particles × Fin 2) (box i).side)
          (fill : SubperiodSplitArm (box i)) {ε q : ℝ}, 0 < ε → 0 < q → q ≤ 1 / 2 →
          ε ≤ q ^ (4 * (anchorCap + 1)) → 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3 →
          ∀ {m : ℕ}, 0 < m → ∀ α : ℝ,
          let b := box i
          let R := torusMeshWidth b.side m
          let clearance := u ^ (1 / 16 : ℝ)
          let w := t₀ ^ (1 / 4 : ℝ)
          let cellError := (G / R ^ 3) * ((anchorCap : ℝ) * (4 * Real.pi * clearance ^ 3))
          1 ≤ R → R ≤ Rmax → αmin ≤ α * R ^ 2 → t₀ * R ^ 2 ≤ r → r ≤ B * t₀ * R ^ 2 →
          (∀ (left right : Equiv.Perm (Fin b.particles)) (frozen : Finset (Fin b.particles)) (k : Fin b.particles)
            (hF : k ∉ frozen) (x : Torus b.side), SubperiodSplitDeficitBoundAE b k v l hr left right frozen hF R u
              clearance anchorCap visitorCap baseline fill ε x x) →
          ∃ n : ℕ, 0 < n ∧ 2 * torusTerminalCubeWidth b.side m n w ≤ t₀ ^ 2 * R ∧ 0 ≤ cellError ∧ cellError < 1 ∧
            ∀ (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n),
              let Q := torusTerminalCube b.side site w sub
              (t₀ ^ 2 * R / 4) ^ 3 ≤ (volume : Measure (Torus b.side)).real Q ∧
              CanonicalSubperiodTerminalEndpointBounds b v T l hr R u clearance anchorCap visitorCap
                baseline fill site Q q α (1 + profileError) cellError replacementError := by
  obtain ⟨c₀, M₀, hc₀, hM₀, hEndpoint⟩ := exists_uniform_canonicalSubperiodTerminalEndpointBounds_of_observedBath
  obtain ⟨s, hs, hs', hProfile⟩ := exists_terminalEndpointProfileTolerance hProfileError
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let conf := c₀ / ((2 / s) * (M₀.toReal + 1))
  let threshold := min s (min ((1 / 8 : ℝ) ^ 4) (min (confinementTimeCap c₀ M₀ / B) (conf / B)))
  have hThreshold : 0 < threshold := by
    dsimp only [threshold, conf]
    exact lt_min hs (lt_min (by positivity) (lt_min (div_pos (confinementTimeCap_pos hc₀ M₀) hB₀) (by positivity)))
  refine ⟨threshold, hThreshold, ?_⟩
  intro t₀ ht₀ htSmall
  have htSmall' := lt_min_iff.mp (lt_min_iff.mp htSmall).2
  let timeScale := B * t₀
  have hTimeScale : 0 < timeScale := mul_pos hB₀ ht₀
  have hTimeGE : t₀ ≤ timeScale := le_mul_of_one_le_left ht₀.le hB
  have hCap : timeScale ≤ confinementTimeCap c₀ M₀ := by
    dsimp only [timeScale]
    rw [mul_comm B t₀]
    exact (le_div_iff₀ hB₀).mp ((lt_min_iff.mp htSmall'.2).1.le)
  have hConf : timeScale ≤ conf := by
    dsimp only [timeScale]
    rw [mul_comm B t₀]
    exact (le_div_iff₀ hB₀).mp ((lt_min_iff.mp htSmall'.2).2.le)
  have ht₁ : t₀ ≤ 1 := by linarith only [lt_min_iff.mp htSmall |>.1, hs']
  have hw : t₀ ^ (1 / 4 : ℝ) ≤ 1 / 8 := by
    have h := Real.rpow_le_rpow ht₀.le htSmall'.1.le (by norm_num : 0 ≤ (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h ⊢
    exact h
  obtain ⟨G, hG, hEndpoint⟩ := hEndpoint ht₀ hTimeScale
  refine ⟨G, hG, ?_⟩
  intro anchorCap visitorCap Rmax hRmax
  let rMax := timeScale * Rmax ^ 2
  have hMax : t₀ ≤ rMax := hTimeGE.trans (le_mul_of_one_le_right hTimeScale.le (one_le_pow₀ hRmax))
  have hrMax : 0 < rMax := ht₀.trans_le hMax
  obtain ⟨u₀, hu₀, hBath⟩ := eventually_subperiodRouteBathBounds_of_intervals box hL ht₀ hMax
    (show 0 < (1 : ℝ) by norm_num) hRmax visitorCap hM₀ hTimeScale hCap
  have hSmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < u₀ :=
    (tendsto_order.1 (show Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).2 u₀ hu₀
  let cap := max anchorCap visitorCap
  have hExclusions := eventually_canonicalSubperiodTerminalEndpointExclusionBudgets cap hG.le ht₀ hαmin hDensity₀
    hReplacementError hs
  have hFraction := eventually_subperiodTerminalFraction_budget visitorCap hM₀ hs hTimeScale hConf (rMax := rMax)
  have hWinding := (tendsto_order.1 (tendsto_deletionTerminalWindingRemainder (fun i ↦ (box i).side) hL hrMax)).2 s hs
  have hSide := hL.eventually_ge_atTop (Real.sqrt rMax)
  filter_upwards [self_mem_nhdsWithin, hSmall, hExclusions, hFraction] with u hu hU hEx hF
  filter_upwards [hBath u hu hU, hWinding, hSide] with i hBathI hWindingI hSideI
  intro v T l r hr hl ht hZ hRange hDensity baseline fill ε q hε hq hq₁ hCutoff hqSmall m hm α b R clearance w
    cellError hR hRmax' hMark hTimeLo hTimeHi hMean
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hDurationLo : t₀ ≤ r := (le_mul_of_one_le_right ht₀.le (one_le_pow₀ hR)).trans hTimeLo
  have hDurationHi : r ≤ rMax := hTimeHi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀.le hRmax' 2) hTimeScale.le)
  have hBathR := hBathI v (t := r) (radius := R) (period := T.val⁻¹)
    ⟨hDurationLo, hDurationHi⟩ ⟨hR, hRmax'⟩ hTimeHi (by linarith) hRange
  have hSideR : r ≤ b.side.val ^ 2 := hDurationHi.trans (by
    rw [← Real.sq_sqrt hrMax.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hSideI 2)
  have hw₀ : 0 ≤ w := by dsimp only [w]; positivity
  have hw' : w < 1 / 2 := hw.trans_lt (by norm_num)
  have hα : 0 < α := pos_of_mul_pos_left (hαmin.trans_le hMark) (pow_nonneg hR₀.le 2)
  have hFractionPos : (1 / 2 : ℝ) ≤ 1 - s := by linarith
  have hWindingR := (terminalWindingRemainder_le_of_time_le b.side hr hDurationHi).trans hWindingI.le
  obtain ⟨n, hn, hWidth, hVolume⟩ := exists_torusTerminalCube_endpointScale b.side hm hw₀ hw ht₀ ht₁
  have hSmallLoss := hEx R hR anchorCap visitorCap (le_max_left _ _) (le_max_right _ _) α
    ((t₀ ^ 2 * R / 4) ^ 3) hMark le_rfl
  refine ⟨n, hn, hWidth, hSmallLoss.2.2.2.2.1, hSmallLoss.2.2.2.2.2.1, ?_⟩
  intro site sub Q
  have hVol := hVolume site sub
  obtain ⟨hClear₀, hClear, hHome, hδ, _, hCell, hReplace⟩ := hEx R hR anchorCap visitorCap
    (le_max_left _ _) (le_max_right _ _) α ((volume : Measure (Torus b.side)).real Q) hMark hVol
  have hProfileR := hProfile t₀ (deletionTerminalWindingRemainder b.side r) (1 - s)
    ((((visitorCap + anchorCap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3)) / (volume : Measure (Torus b.side)).real Q)
    ht₀.le (lt_min_iff.mp htSmall).1.le (deletionTerminalWindingRemainder_nonneg b.side hr)
    hWindingR le_rfl (hδ.le.trans (min_le_right _ _))
  have hEndpointR := hEndpoint b v T l hr R u clearance anchorCap visitorCap baseline fill hBathR hl ht hZ hε hq hq₁
    hCutoff hqSmall hMean hm hn site sub hw₀ hw' ht₀ hα hFractionPos (hF r hr hDurationHi) hClear₀ hClear le_rfl
    hTimeLo hTimeLo hTimeHi hSideR hWidth (hδ.trans_le (min_le_left _ _)) hHome hCell hDensity
    (show 6 * R + R ≤ 7 * R by linarith)
  refine ⟨hVol, ⟨?_, hEndpointR.replacement, hReplacementError.le, hEndpointR.cost.trans hReplace⟩⟩
  filter_upwards [hEndpointR.profile] with z hz
  intro x hx
  exact (hz x hx).trans (mul_le_mul_of_nonneg_right hProfileR.2 (integral_nonneg fun y ↦
    canonicalSubperiodTerminalRetainedDensity_nonneg v l hr R u clearance anchorCap visitorCap baseline fill
      (subperiodTerminalSiteRetention site) q z y))

/-- The tagged endpoint bounds along the physical scale order. First
choose the dimensionless terminal time, then bound the physical mesh
scale, take small positive regularity, and take large boxes. The same
subdivision works in every home site of a given box. -/
theorem exists_eventually_canonicalSubperiodTerminalEndpointBounds
    {ι : Type*} {f : Filter ι} (box : ι → Box) (hL : Tendsto (fun i ↦ (box i).side.val) f atTop)
    (anchorCap visitorCap : ℕ) {B αmin densityCap profileError replacementError : ℝ}
    (hB : 1 ≤ B) (hαmin : 0 < αmin) (hDensity₀ : 0 ≤ densityCap)
    (hProfileError : 0 < profileError) (hReplacementError : 0 < replacementError) :
    ∃ threshold > (0 : ℝ), ∀ t₀ : ℝ, 0 < t₀ → t₀ < threshold →
      ∃ G > (0 : ℝ), ∀ Rmax ≥ (1 : ℝ), ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ i in f,
        ∀ (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r),
          0 < l → l + r = T.val⁻¹ / 2 → 0 < interactionPartitionFunction (box i) v T →
          confinementRange v ≤ u ^ (4 / 5 : ℝ) → ((box i).particles : ℝ) / (box i).side.val ^ 3 ≤ densityCap →
          ∀ (baseline : OpenArmPhysicalFreezeRecord (Fin (box i).particles) (Fin (box i).particles × Fin 2) (box i).side)
          (fill : SubperiodSplitArm (box i)) {ε q : ℝ}, 0 < ε → 0 < q → q ≤ 1 / 2 →
          ε ≤ q ^ (4 * (anchorCap + 1)) → 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3 →
          ∀ {m : ℕ}, 0 < m → ∀ α : ℝ,
          let b := box i
          let R := torusMeshWidth b.side m
          let clearance := u ^ (1 / 16 : ℝ)
          let w := t₀ ^ (1 / 4 : ℝ)
          let cellError := (G / R ^ 3) * ((anchorCap : ℝ) * (4 * Real.pi * clearance ^ 3))
          1 ≤ R → R ≤ Rmax → αmin ≤ α * R ^ 2 → t₀ * R ^ 2 ≤ r → r ≤ B * t₀ * R ^ 2 →
          (∀ (left right : Equiv.Perm (Fin b.particles)) (frozen : Finset (Fin b.particles)) (k : Fin b.particles)
            (hF : k ∉ frozen) (x : Torus b.side), SubperiodSplitDeficitBoundAE b k v l hr left right frozen hF R u
              clearance anchorCap visitorCap baseline fill ε x x) →
          ∃ n : ℕ, 0 < n ∧ 2 * torusTerminalCubeWidth b.side m n w ≤ t₀ ^ 2 * R ∧ 0 ≤ cellError ∧ cellError < 1 ∧
            ∀ (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n),
              let Q := torusTerminalCube b.side site w sub
              (t₀ ^ 2 * R / 4) ^ 3 ≤ (volume : Measure (Torus b.side)).real Q ∧
              CanonicalSubperiodTerminalEndpointBounds b v T l hr R u clearance anchorCap visitorCap
                baseline fill site Q q α (1 + profileError) cellError replacementError := by
  obtain ⟨threshold, hThreshold, h⟩ := exists_eventually_canonicalSubperiodTerminalEndpointBounds_uniformCaps
    box hL hB hαmin hDensity₀ hProfileError hReplacementError
  refine ⟨threshold, hThreshold, fun t₀ ht₀ htSmall ↦ ?_⟩
  obtain ⟨G, hG, hBounds⟩ := h t₀ ht₀ htSmall
  exact ⟨G, hG, hBounds anchorCap visitorCap⟩

end
end BoseEinstein
