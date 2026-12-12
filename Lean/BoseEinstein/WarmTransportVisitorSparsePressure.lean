import BoseEinstein.WarmTransportVisitorPrefixMoment
import BoseEinstein.WarmTransportVisitorSparseCut
import BoseEinstein.ColdNativeOrderedPressureFromCoarse

/-! A sparse attractive-pressure bound supplies the physical warm visitor tail. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical Topology

open private coldNativeUpperDegreeCharge from BoseEinstein.ColdNativeUpperSitePressure
open private two_mul_siteExp_le_of_le_log from BoseEinstein.ColdNativeScoreCaps

noncomputable section

local notation "D" => (Nat.cast ((2 * coldNativeSiteOverlap + 1) ^ 3 : ℕ) : ℝ)

/-- A single finite cap suffices throughout the warm duration band on all
mesh lists of the chosen width range. The pressure enters through the
native, partition-weighted cut occupation moment. -/
theorem exists_warmTransportJointVisitorCap_of_shiftedCut
    {t cut massDensity : ℝ} (ht : 0 < t)
    (hCut : 0 < cut) (hMass : 0 ≤ massDensity)
    {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∃ Ccap > (0 : ℝ), ∀ {Rmax : ℝ}, 1 ≤ Rmax →
      ∀ (b : Box) (v : Interaction) (T : Temperature) (α : Icc (0 : ℝ) 1),
      let s := t + t
      s < T.val⁻¹ / 2 → T.val⁻¹ / 2 ≤ 2 * s → 8 * s ≤ b.side.val ^ 2 →
      0 < interactionPartitionFunction b v T →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T) →
      ∀ {m : ℕ}, 0 < m → let R := torusMeshWidth b.side m
      1 ≤ R → R ≤ Rmax → ∀ (S : Finset (Child m)) [Nonempty S] {μ : ℝ}, μ ≤ 1 →
      (∀ k ≤ b.particles, ∀ a ∈ Icc (0 : ℝ) (cut * min 1 (T.val⁻¹ / R ^ 2)),
        let B := b.withParticles (b.particles - k)
        ENNReal.ofReal (canonicalShiftedRemovalActivity b v T μ k) *
          (∫⁻ X, ENNReal.ofReal (Real.exp (a * cutFieldSum B (sparseTorusEnvelopeReal b.side R
            (fun i : S ↦ torusMeshCenter b.side i.val)) X)) ∂canonicalCutLaw B v T) ≤
              ENNReal.ofReal (Real.exp (2 * Real.exp 1 * a * (massDensity * ((S.card : ℝ) * R ^ 3))))) →
      ∀ (k : ℕ), Ccap * Rmax ^ 3 ≤ (k : ℝ) → canonicalMarkedLoopMeasure b v T α
        {ω | ∀ i ∈ S, WarmTransportHalfVisitorFail b T R k (torusMeshCenter b.side i) ω.1} ≤ p ^ S.card := by
  obtain ⟨c, C, hc, hC, hBridge⟩ := exists_bridgeEndpointKernel_coldNativeVisitorScore_le_coverHeat ht
  obtain ⟨H, hH, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let s := t + t
  have hs : 0 < s := add_pos ht ht
  let K := Real.exp (201 + 1 / (4 * ((c / 2) / s)))
  let M := H / (Real.sqrt (4 * s + 4 * s)) ^ 3
  let a₀ := min 1 (2 * s)
  let J₀ := 2 * M * K * 6 ^ 3 + 4 * Real.exp 1 * K * massDensity
  have hK : 0 < K := Real.exp_pos _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have ha₀ : 0 < a₀ := lt_min zero_lt_one (by positivity)
  have hJ₀ : 0 ≤ J₀ := by dsimp only [J₀]; positivity
  let θ₀ := min (1 / 2 : ℝ) (min (cut * a₀ / (2 * K)) (1 / (J₀ + 1)))
  have hθ₀ : 0 < θ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let L := 2 * (1 + Real.exp s * C.toReal)
  have hL : 0 < L := by dsimp only [L]; positivity
  let η₀ := min 1 (θ₀ / L)
  have hη₀ : 0 < η₀ := lt_min zero_lt_one (div_pos hθ₀ hL)
  let Y := 1 + Real.log 2
  let X := 1 + max 0 (Y - Real.log (p.toReal / 2))
  have hX : 0 < X := add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)
  let Ccap := 4 * D * X / η₀
  have hCcap : 0 < Ccap := by dsimp only [Ccap]; positivity
  refine ⟨Ccap, hCcap, ?_⟩
  intro Rmax hRmax b v T α s' hShort hCover hSide hZ hBath m hm R hR hUpper S hS μ hμ hShift k hk
  have hRmax₀ : 0 < Rmax := zero_lt_one.trans_le hRmax
  have hRmax₃ : 1 ≤ Rmax ^ 3 := one_le_pow₀ hRmax
  let a := min 1 ((2 * s) / Rmax ^ 2)
  let J := J₀ * Rmax ^ 3
  let θ := θ₀ / Rmax ^ 3
  let η := η₀ / Rmax ^ 3
  have hθ : 0 < θ := div_pos hθ₀ (by positivity)
  have hθHalf : θ ≤ 1 / 2 :=
    (div_le_self hθ₀.le hRmax₃).trans (min_le_left _ _)
  have hθCut : 2 * θ * K ≤ cut * a := by
    have hLow : a₀ / Rmax ^ 3 ≤ a := by
      refine le_min ((div_le_self ha₀.le hRmax₃).trans (min_le_left _ _)) ?_
      exact (div_le_div_of_nonneg_right (min_le_right (1 : ℝ) (2 * s)) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
          rw [pow_succ]
          exact le_mul_of_one_le_right (by positivity) hRmax))
    have h := (min_le_right (1 / 2 : ℝ) _).trans (min_le_left (cut * a₀ / (2 * K)) (1 / (J₀ + 1)))
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp h
    calc
      _ = (θ₀ * (2 * K)) / Rmax ^ 3 := by dsimp only [θ]; ring
      _ ≤ (cut * a₀) / Rmax ^ 3 := div_le_div_of_nonneg_right h' (by positivity)
      _ = cut * (a₀ / Rmax ^ 3) := by rw [mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLow hCut.le
  have hθJ : θ * J ≤ 1 := by
    have h := (min_le_right (1 / 2 : ℝ) _).trans (min_le_right (cut * a₀ / (2 * K)) (1 / (J₀ + 1)))
    have h' := (le_div_iff₀ (by positivity : 0 < J₀ + 1)).mp h
    have hEq : θ * J = θ₀ * J₀ := by
      dsimp only [θ, J]
      field_simp
    rw [hEq]
    nlinarith only [h', hθ₀]
  have hη : 0 < η := div_pos hη₀ (by positivity)
  have hη₁ : η ≤ 1 := (div_le_self hη₀.le hRmax₃).trans (min_le_left _ _)
  have hηSmall : Real.exp s * (ENNReal.ofReal η * C).toReal ≤ θ / 2 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le]
    have hηL : η * L ≤ θ := by
      have h := (le_div_iff₀ hL).mp (min_le_right (1 : ℝ) (θ₀ / L))
      calc
        _ = (η₀ * L) / Rmax ^ 3 := by dsimp only [η]; ring
        _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)
    dsimp only [L] at hηL
    nlinarith only [hηL, hη]
  have hCap : 2 * ENNReal.ofReal (Real.exp (Y - (η / 2) * (k + 1 : ℕ) / (2 * D))) ≤ p := by
    have hD : 0 < D := by positivity
    have h := mul_le_mul_of_nonneg_right hk (show 0 ≤ η by positivity)
    have hEq : Ccap * Rmax ^ 3 * η = 4 * D * X := by
      dsimp only [Ccap, η]
      field_simp
    rw [hEq] at h
    have hX' : Y - Real.log (p.toReal / 2) ≤ X := by dsimp only [X]; linarith [le_max_right 0 (Y - Real.log (p.toReal / 2))]
    have hK' : (k : ℝ) * η ≤ ((k + 1 : ℕ) : ℝ) * η :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hη.le
    have hSmall : X ≤ (η / 2) * (k + 1 : ℕ) / (2 * D) := by
      apply (le_div_iff₀ (show 0 < 2 * D by positivity)).mpr
      nlinarith only [h.trans hK']
    exact two_mul_siteExp_le_of_le_log hp hp₁ (by linarith only [hSmall, hX'])
  have hS' : S.Nonempty := ⟨(Classical.choice hS).val, (Classical.choice hS).property⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hβ : 2 * s ≤ T.val⁻¹ := by
    have h : s < T.val⁻¹ / 2 := hShort
    linarith only [h]
  have hMin : a ≤ min 1 (T.val⁻¹ / R ^ 2) := by
    apply min_le_min le_rfl
    calc
      2 * s / Rmax ^ 2 ≤ 2 * s / R ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hR₀.le hUpper 2)
      _ ≤ _ := div_le_div_of_nonneg_right hβ (by positivity)
  have hLocal (j : ℕ) (hj : j ≤ b.particles) :=
    hShift j hj (2 * θ * K) ⟨by positivity, hθCut.trans (mul_le_mul_of_nonneg_left hMin hCut.le)⟩
  have hHBound (x y : Torus b.side) : freeTorusHeatKernel b.side (4 * s + 4 * s) x y ≤ ENNReal.ofReal M := by
    have hSide' : 4 * s + 4 * s ≤ b.side.val ^ 2 := by
      have h := hSide
      change 8 * s ≤ b.side.val ^ 2 at h
      linarith only [h]
    refine (hHeat b.side (by positivity) hSide' x y).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right hM
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hBudget :
      let A := K * ((S.card : ℝ) * (6 * R) ^ 3)
      θ * M * A + 2 * (θ * M) * (θ * A) +
        2 * Real.exp 1 * (2 * θ * K) * (massDensity * ((S.card : ℝ) * R ^ 3)) ≤ (S.card : ℝ) * 1 := by
    intro A
    have hPow : R ^ 3 ≤ Rmax ^ 3 := pow_le_pow_left₀ hR₀.le hUpper _
    have hPow' : (6 * R) ^ 3 ≤ (6 * Rmax) ^ 3 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hUpper (by norm_num)) _
    have hA : A ≤ K * ((S.card : ℝ) * (6 * Rmax) ^ 3) := by
      dsimp only [A]
      gcongr
    have hRing : θ * M * A + 2 * (θ * M) * (θ * A) ≤ 2 * (θ * M * A) := by
      nlinarith only [mul_le_mul_of_nonneg_right hθHalf (show 0 ≤ 2 * (θ * M * A) by dsimp only [A]; positivity)]
    have hPress :
        2 * Real.exp 1 * (2 * θ * K) * (massDensity * ((S.card : ℝ) * R ^ 3)) ≤
          2 * Real.exp 1 * (2 * θ * K) * (massDensity * ((S.card : ℝ) * Rmax ^ 3)) := by
      gcongr
    calc
      _ ≤ 2 * (θ * M * (K * ((S.card : ℝ) * (6 * Rmax) ^ 3))) +
          2 * Real.exp 1 * (2 * θ * K) * (massDensity * ((S.card : ℝ) * Rmax ^ 3)) :=
        add_le_add (hRing.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (by positivity)) (by norm_num))) hPress
      _ = (S.card : ℝ) * (θ * J) := by dsimp only [J, J₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hθJ (by positivity)
  have hScale : s ≤ s * R ^ 2 := le_mul_of_one_le_right hs.le (one_le_pow₀ hR)
  let ψ := fun x ↦ Real.exp (-c * coldCoverDistance b.side (201 * R)
    (fun i : S ↦ torusMeshCenter b.side i.val) x ^ 2 / s)
  have hψ : Measurable ψ :=
    (((continuous_coldCoverDistance b.side _ _).measurable.pow_const 2).const_mul _ |>.div_const _).exp
  let q := ENNReal.ofReal η * C
  have hCharge := coldNativeUpperDegreeCharge hs.le hμ le_rfl
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) hηSmall
  have hDegree := coldNativeUpperSiteDegreeBounds_of_shiftedCut b v T S hs
    (hShort.trans (half_lt_self (inv_pos.mpr T.property))) (by positivity : 0 < 4 * s)
    hc hs hs hR₀ hScale 201 μ q hθ.le hθHalf hM hCharge hHBound hZ hBath hLocal hBudget
  have hSide' : 2 * (t + t) ≤ b.side.val ^ 2 := by
    have h : 8 * s ≤ b.side.val ^ 2 := hSide
    change 2 * s ≤ b.side.val ^ 2
    linarith only [hs, h]
  have hMoment := coldNativeUpperSiteScoreMoment_le_of_kernel b v T s R hs hShort S hS' hη.le
    MeasurableSet.univ (4 * s) hψ q 1 (hBridge b hSide' hm hR S hη.le hη₁) hDegree
  have hCoverMoment := warmTransportHalfVisitorMoment_le_of_twoPrefixes b v T α hs hShort hCover S R
    (show 0 ≤ η / 2 by positivity)
  rw [show 2 * (η / 2) = η by ring] at hCoverMoment
  exact measure_joint_warmTransportHalfVisitorFail_le b v T α S hS' R k
    (show 0 ≤ η / 2 by positivity) hCap (hCoverMoment.trans hMoment)

set_option maxHeartbeats 2500000 in
/-- In the physical warm ordering, pressure on the enlarged balanced
witness envelope gives the joint visitor cap with any prescribed base. -/
theorem eventually_roundedWarmJointVisitorCap_of_sparsePressure
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain massDensity : ℝ}
    (hGain : 0 < gain) (hMass : 0 ≤ massDensity) {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1)
    {coarseMultiplier : ℝ}
    (hPressure : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b w τ S gain μ massDensity) coarseMultiplier) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      ∀ mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val,
        let m := mesh.siteCount
        let R := torusMeshWidth b.side m
        let n := base ^ mesh.coarseLevel
        let L := base ^ mesh.fineLevel
        ∀ (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n L (4 * K / R) ζ V →
        ∀ (hValid : ∀ a ∈ V, ∀ j, a j < m) (α : Icc (0 : ℝ) 1),
          canonicalMarkedLoopMeasure b w τ α
            {ω | ∀ j ∈ subperiodWitnessSites V hValid,
              WarmTransportHalfVisitorFail b τ R ⌊R ^ 10⌋₊ (torusMeshCenter b.side j) ω.1} ≤ p ^ V.card := by
  obtain ⟨cut, hCut, hCutLaw⟩ := exists_eventually_canonicalWarmSparseCut_of_pressure v ρ T hρ hρ₀ hθ hθ₁ hWarm
    (A := 54) (by norm_num) ζ hGain
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let w (i : ℕ) := v.densityDilation (hρ i)
  let K (i : ℕ) := densityDilationHealingLength v (hρ i)
  let μ (i : ℕ) := 108 / rescaledKineticCoefficient * (w i).scatteringLength
  let t₀ := (idealTemperature 1 * θ)⁻¹ / 2
  let t := 3 * t₀ / 8
  let s := t + t
  have h₀ : 0 < t₀ := by dsimp only [t₀]; positivity [idealTemperature_pos (by norm_num : 0 < (1 : ℝ))]
  have ht : 0 < t := by dsimp only [t]; positivity
  have hs : 0 < s := add_pos ht ht
  have hs₁ : s < t₀ := by dsimp only [s, t]; linarith only [h₀]
  have hs₂ : t₀ < 2 * s := by dsimp only [s, t]; linarith only [h₀]
  let Rmax (nominal : ℝ) := (base : ℝ) * nominal
  have hWidth (nominal : ℝ) (h : 1 ≤ nominal) : 1 ≤ Rmax nominal :=
    h.trans (le_mul_of_one_le_left (by linarith only [h]) (by exact_mod_cast hBase))
  obtain ⟨Ccap, hCcap, hCap⟩ := exists_warmTransportJointVisitorCap_of_shiftedCut ht hCut hMass hp hp₁
  have hτ := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1.div_const 2
  have hμ : Tendsto μ atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [μ, w, Interaction.scatteringLength_densityDilation, Function.comp_def, zero_mul, mul_zero] using
      (h.mul_const v.scatteringLength).const_mul (108 / rescaledKineticCoefficient)
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  unfold EventuallyColdRoundedWitnesses at hPressure
  filter_upwards [hPressure, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (Ccap * (base : ℝ) ^ 3 + 1)] with nominal hPress hNominal hCapNominal
  filter_upwards [hPress, hCutLaw, hPart, hμ.eventually_lt_const zero_lt_one,
      hτ.eventually_const_lt hs₁, hτ.eventually_lt_const hs₂,
      hK.eventually_ge_atTop ((Real.pi / 2) * Rmax nominal)] with
      i hiPress hiCut hiPart hiμ hiLower hiUpper hiScale
  have hSides := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiPress, hiCut, hiPart,
    hSides.eventually_gt_atTop (max (4 * K i) (Real.sqrt (8 * s)))] with
      box hbPress hbCut hbPart hbSide
  intro b W temp K' mesh m R n L V hV hValid α
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hMesh : m = n * L := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hRound : R ∈ Ico nominal (Rmax nominal) := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal (Rmax nominal)
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hR : 1 ≤ R := hNominal.trans hRound.1
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hNominal₀ : 0 ≤ nominal := zero_le_one.trans hNominal
  have hCapBound : Ccap * Rmax nominal ^ 3 + 1 ≤ R ^ 10 := by
    calc
      _ = Ccap * (base : ℝ) ^ 3 * nominal ^ 3 + 1 := by dsimp only [Rmax]; ring
      _ ≤ (Ccap * (base : ℝ) ^ 3 + 1) * nominal ^ 3 := by
        linarith only [one_le_pow₀ (n := 3) hNominal]
      _ ≤ nominal ^ 4 := by
        rw [show nominal ^ 4 = nominal * nominal ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right hCapNominal (by positivity)
      _ ≤ R ^ 4 := pow_le_pow_left₀ hNominal₀ hRound.1 4
      _ ≤ R ^ 10 := pow_le_pow_right₀ hR (by norm_num)
  have hk : Ccap * Rmax nominal ^ 3 ≤ (⌊R ^ 10⌋₊ : ℝ) := by
    linarith only [hCapBound, Nat.lt_floor_add_one (R ^ 10)]
  have hSide : 8 * s ≤ b.side.val ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 8 * s)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hbSide.le) 2
  have hZ : 0 < interactionPartitionFunction b W temp := (hbPart 0 (Nat.zero_le _)).2.1
  have hBath (j : ℕ) (hj : j ≤ b.particles) : 0 < interactionPartitionFunction (b.withParticles j) W temp := by
    have h := (hbPart (b.particles - j) (Nat.sub_le _ _)).1
    rwa [Nat.sub_sub_self hj] at h
  let S := subperiodWitnessSites V hValid
  have hCard : S.card = V.card := card_subperiodWitnessSites V hValid
  have hS : S.Nonempty := Finset.card_pos.mp (hCard ▸ Finset.card_pos.mpr hV.1)
  let : Nonempty S := hS.coe_sort
  rw [← hCard]
  refine hCap (hWidth nominal hNominal) b W temp α hiLower hiUpper.le hSide hZ hBath hm hR hRound.2.le S hiμ.le ?_ ⌊R ^ 10⌋₊ hk
  intro j hj charge hCharge
  let z (a : S) := torusMeshCenter b.side a.val
  let e := (Fintype.equivFin S).symm
  have hn : 0 < Fintype.card S := by rw [Fintype.card_coe, hCard]; exact Finset.card_pos.mpr hV.1
  have hGrowth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
  have hGrowthFin := (sparseTorusGrowth_reindex b.side z e R K' 54 ζ).2 hGrowth
  have hWide : (Real.pi / 2) * R ≤ K' :=
    (mul_le_mul_of_nonneg_left hRound.2.le (by positivity : 0 ≤ Real.pi / 2)).trans hiScale
  have hSideK : 4 * K' < b.side.val := (le_max_left _ _).trans_lt hbSide
  have hP := hbPress mesh V hV hValid
  have hPFin : temp.val * Real.log (staticFieldMaxSectorRatio b W temp
      (fun x ↦ (gain / ((Real.pi / 2) * R) ^ 2) * sparseTorusEnvelopeReal b.side ((Real.pi / 2) * R) (z ∘ e) x)
      1 (μ i)) ≤ gain / ((Real.pi / 2) * R) ^ 2 * (massDensity * ((S.card : ℝ) * R ^ 3)) := by
    rw [sparseTorusEnvelopeReal_reindex b.side _ z e]
    exact hP
  have hB := hbCut hn (z ∘ e) hR₀ hWide hSideK hGrowthFin hCharge.1 hCharge.2 hPFin j hj
  rw [sparseTorusEnvelopeReal_reindex b.side R z e] at hB
  exact hB

end
end BoseEinstein
