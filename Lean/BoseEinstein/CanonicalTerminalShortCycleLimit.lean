import BoseEinstein.CanonicalTerminalScaledShortCycleBound
import BoseEinstein.CanonicalTerminalTotalCountLimit

/-! # Successive convergence of the physical terminal short-cycle intensity -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} {f : Filter ι}
  (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature) (ρ : ι → ℝ)
  (q : ι → ℕ → ℝ) (rate : ι → ℝ)

local notation "X[" i "]" => Torus (Box.side (b i))
local notation "Z[" i "]" => interactionPartitionFunction (b i) (v i) (T i)
local notation "bath[" i "," k "]" => interactionPartitionFunction
  (Box.withParticles (b i) (Box.particles (b i) - k)) (v i) (T i)
local notation "βOf[" i "]" => scaledInverseTemperature (ρ i) (T i)
local notation "heatReturn[" i "," n "]" => ENNReal.toReal
  (freeTorusHeatKernel (Box.side (b i)) ((n + 1 : ℕ) * (Subtype.val (T i))⁻¹) 0 0) / ρ i

set_option maxHeartbeats 1200000 in
/-- At a fixed short-cycle cutoff and positive cube volume, the
limsup of the (L¹) error is bounded by the residual thermal tail and the
same-cycle contribution. The first two physical limits may be combined
in the filter `f` by binding the dilute and thermodynamic filters. -/
theorem eventually_canonicalTerminalShortDensityError_le_fixed_of_ratio
    (hρ : ∀ i, 0 < ρ i) (hZ : ∀ᶠ i in f, 0 < Z[i])
    (A : (i : ι) → Set (X[i])) (hA : ∀ i, MeasurableSet (A i)) (P : ℕ)
    {C β thermal : ℝ} (hβ : 0 < β) (hThermal : 0 ≤ thermal)
    (hVolume : ∀ᶠ i in f, 0 < ρ i * (volume : Measure (X[i])).real (A i))
    (sameCycle : ι → ℝ) (hRatio : Tendsto sameCycle f (𝓝 C))
    (hRatioBound : ∀ᶠ i in f, (P : ℝ) / (ρ i * (volume : Measure (X[i])).real (A i)) ≤ sameCycle i)
    (hTemp : Tendsto (fun i ↦ βOf[i]) f (𝓝 β))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) f atTop)
    (hFit : ∀ᶠ i in f, P ≤ (b i).particles)
    (hQ : ∀ n < P, Tendsto (fun i ↦ q i n) f (𝓝 1))
    (hAccept : ∀ n < P, ∀ᶠ i in f, 0 ≤ q i n ∧ 0 < bath[i, n + 1] ∧
      ENNReal.ofReal (q i n) ≤ cycleInsertionAcceptance (b i) (v i) (T i)
        ((b i).particles - (n + 1)) (Nat.succ_pos n))
    (hFixed : ∀ n < P, Tendsto (fun i ↦ bath[i, n + 1] / Z[i]) f (𝓝 1))
    (hRate : Tendsto rate f (𝓝 0))
    (hRemove : ∀ᶠ i in f, ∀ k ≤ min (b i).particles (2 * P), bath[i, k] / Z[i] ≤ Real.exp (rate i * k)) :
    let B := ∑ n ∈ Finset.range P, idealCycleCoefficient β n
    ∀ ε > (0 : ℝ), ∀ᶠ i in f,
      canonicalTerminalShortDensityError (b i) (v i) (T i) (A i) P (ρ i) thermal <
        Real.sqrt ((B - thermal) ^ 2 + C * B) + ε := by
  intro B ε hε
  let U (i : ι) := scaledTerminalShortRemovalActivity (b i) (T i) P (ρ i) (rate i)
  let L (i : ι) := scaledTerminalShortAcceptedActivity (b i) (v i) (T i) P (ρ i) (q i)
  have hU : Tendsto U f (𝓝 B) := by
    have hTerm (n : ℕ) : Tendsto (fun i ↦ Real.exp (rate i * (n + 1 : ℕ)) * heatReturn[i, n])
        f (𝓝 (idealCycleCoefficient β n)) := by
      have hExp := Real.continuous_exp.continuousAt.tendsto.comp (hRate.mul_const ((n + 1 : ℕ) : ℝ))
      simpa only [Function.comp_apply, zero_mul, Real.exp_zero, one_mul] using
        hExp.mul (tendsto_scaledCycleReturn b T ρ hρ hβ hTemp hSideHeat n)
    refine (tendsto_finsetSum (Finset.range P) (fun n _ ↦ hTerm n)).congr' ?_
    filter_upwards [hFit] with i hi
    simp only [U, scaledTerminalShortRemovalActivity, min_eq_right hi]
  have hL : Tendsto L f (𝓝 B) := by
    have hTerm (n : ℕ) (hn : n ∈ Finset.range P) :
        Tendsto (fun i ↦ idealCycleCoefficient (βOf[i]) n * (bath[i, n + 1] / Z[i]) * q i n)
          f (𝓝 (idealCycleCoefficient β n)) := by
      have hIdeal : Tendsto (fun i ↦ idealCycleCoefficient (βOf[i]) n) f (𝓝 (idealCycleCoefficient β n)) := by
        unfold idealCycleCoefficient
        exact (hTemp.const_mul ((n : ℝ) + 1)).rpow_const (Or.inl (by positivity))
      simpa only [mul_one] using ((hIdeal.mul (hFixed n (Finset.mem_range.mp hn))).mul (hQ n (Finset.mem_range.mp hn)))
    refine (tendsto_finsetSum (Finset.range P) hTerm).congr' ?_
    filter_upwards [hFit] with i hi
    simp only [L, scaledTerminalShortAcceptedActivity, min_eq_right hi]
  have hSq : Tendsto (fun i ↦ U i ^ 2 + sameCycle i * U i - 2 * thermal * L i + thermal ^ 2) f
      (𝓝 ((B - thermal) ^ 2 + C * B)) := by
    have h := (((hU.pow 2).add (hRatio.mul hU)).sub (hL.const_mul (2 * thermal))).add
      (tendsto_const_nhds (x := thermal ^ 2))
    rwa [show B ^ 2 + C * B - 2 * thermal * B + thermal ^ 2 = (B - thermal) ^ 2 + C * B by ring] at h
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  have hAll : ∀ᶠ i in f, ∀ n ∈ Finset.range P, 0 ≤ q i n ∧ 0 < bath[i, n + 1] ∧
      ENNReal.ofReal (q i n) ≤ cycleInsertionAcceptance (b i) (v i) (T i)
        ((b i).particles - (n + 1)) (Nat.succ_pos n) :=
    (eventually_all_finset (Finset.range P)).mpr fun n hn ↦ hAccept n (Finset.mem_range.mp hn)
  filter_upwards [hZ, hAll, hRemove, hVolume, hRatioBound,
    hSqrt.eventually_lt_const (lt_add_of_pos_right _ hε)] with i hi hA' hR hVol hRatio_i hNear
  have hV : 0 < (volume : Measure (X[i])).real (A i) := pos_of_mul_pos_right hVol (hρ i).le
  have hBound := canonicalTerminalShortDensityError_le_removal (b i) (v i) (T i) hi (hA i) hV P
    (hρ i) (q i) (rate i) thermal hThermal
    (fun n hn ↦ (hA' n (Finset.mem_range.mpr (hn.trans_le (min_le_right _ _)))).1)
    (fun n hn ↦ (hA' n (Finset.mem_range.mpr (hn.trans_le (min_le_right _ _)))).2.1)
    (fun n hn ↦ (hA' n (Finset.mem_range.mpr (hn.trans_le (min_le_right _ _)))).2.2) hR
  have hU_i : 0 ≤ U i := Finset.sum_nonneg fun n _ ↦
    mul_nonneg (Real.exp_nonneg _) (div_nonneg ENNReal.toReal_nonneg (hρ i).le)
  have hCompare : U i ^ 2 + (P : ℝ) / (ρ i * (volume : Measure (X[i])).real (A i)) * U i -
      2 * thermal * L i + thermal ^ 2 ≤ U i ^ 2 + sameCycle i * U i -
        2 * thermal * L i + thermal ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right hRatio_i hU_i]
  exact (hBound.trans (Real.sqrt_le_sqrt hCompare)).trans_lt hNear

/-- Fixed-width specialization of the comparison with the exact limiting
same-cycle coefficient. -/
theorem eventually_canonicalTerminalShortDensityError_le_fixed
    (hρ : ∀ i, 0 < ρ i) (hZ : ∀ᶠ i in f, 0 < Z[i])
    (A : (i : ι) → Set (X[i])) (hA : ∀ i, MeasurableSet (A i)) (P : ℕ)
    {W β thermal : ℝ} (hW : 0 < W) (hβ : 0 < β) (hThermal : 0 ≤ thermal)
    (hVolume : Tendsto (fun i ↦ ρ i * (volume : Measure (X[i])).real (A i)) f (𝓝 W))
    (hTemp : Tendsto (fun i ↦ βOf[i]) f (𝓝 β))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) f atTop)
    (hFit : ∀ᶠ i in f, P ≤ (b i).particles)
    (hQ : ∀ n < P, Tendsto (fun i ↦ q i n) f (𝓝 1))
    (hAccept : ∀ n < P, ∀ᶠ i in f, 0 ≤ q i n ∧ 0 < bath[i, n + 1] ∧
      ENNReal.ofReal (q i n) ≤ cycleInsertionAcceptance (b i) (v i) (T i)
        ((b i).particles - (n + 1)) (Nat.succ_pos n))
    (hFixed : ∀ n < P, Tendsto (fun i ↦ bath[i, n + 1] / Z[i]) f (𝓝 1))
    (hRate : Tendsto rate f (𝓝 0))
    (hRemove : ∀ᶠ i in f, ∀ k ≤ min (b i).particles (2 * P), bath[i, k] / Z[i] ≤ Real.exp (rate i * k)) :
    let B := ∑ n ∈ Finset.range P, idealCycleCoefficient β n
    ∀ ε > (0 : ℝ), ∀ᶠ i in f,
      canonicalTerminalShortDensityError (b i) (v i) (T i) (A i) P (ρ i) thermal <
        Real.sqrt ((B - thermal) ^ 2 + ((P : ℝ) / W) * B) + ε :=
  eventually_canonicalTerminalShortDensityError_le_fixed_of_ratio b v T ρ q rate hρ hZ A hA P hβ hThermal
    ((tendsto_order.1 hVolume).1 0 hW) (fun i ↦ (P : ℝ) / (ρ i * (volume : Measure (X[i])).real (A i)))
    (tendsto_const_nhds.div hVolume hW.ne') (Eventually.of_forall fun _ ↦ le_rfl)
    hTemp hSideHeat hFit hQ hAccept hFixed hRate hRemove

set_option maxHeartbeats 1400000 in
/-- The actual normalized short-cycle count tends to the continuum
thermal density in the successive box/dilute and large-cube limits. -/
theorem eventually_canonicalTerminalShortDensityError_successive_of_ratio
    {σ : Type*} {large : Filter σ}
    (hρ : ∀ i, 0 < ρ i) (hZ : ∀ᶠ i in f, 0 < Z[i])
    (A : (s : σ) → (i : ι) → Set (X[i])) (hA : ∀ s i, MeasurableSet (A s i))
    (P : σ → ℕ) {β : ℝ} (hβ : 0 < β)
    (hVolume : ∀ s, ∀ᶠ i in f, 0 < ρ i * (volume : Measure (X[i])).real (A s i))
    (sameCycle : σ → ι → ℝ) (C : σ → ℝ) (hRatio : ∀ s, Tendsto (sameCycle s) f (𝓝 (C s)))
    (hRatioBound : ∀ s, ∀ᶠ i in f, (P s : ℝ) / (ρ i * (volume : Measure (X[i])).real (A s i)) ≤ sameCycle s i)
    (hCutoff : Tendsto P large atTop) (hSame : Tendsto C large (𝓝 0))
    (hTemp : Tendsto (fun i ↦ βOf[i]) f (𝓝 β))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) f atTop)
    (hFit : ∀ s, ∀ᶠ i in f, P s ≤ (b i).particles)
    (hQ : ∀ n, Tendsto (fun i ↦ q i n) f (𝓝 1))
    (hAccept : ∀ n, ∀ᶠ i in f, 0 ≤ q i n ∧ 0 < bath[i, n + 1] ∧
      ENNReal.ofReal (q i n) ≤ cycleInsertionAcceptance (b i) (v i) (T i)
        ((b i).particles - (n + 1)) (Nat.succ_pos n))
    (hFixed : ∀ n, Tendsto (fun i ↦ bath[i, n + 1] / Z[i]) f (𝓝 1))
    (hRate : Tendsto rate f (𝓝 0))
    (hRemove : ∀ s, ∀ᶠ i in f, ∀ k ≤ min (b i).particles (2 * P s), bath[i, k] / Z[i] ≤ Real.exp (rate i * k)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ i in f,
      canonicalTerminalShortDensityError (b i) (v i) (T i) (A s i) (P s) (ρ i) thermal < ε := by
  intro thermal ε hε
  let B (s : σ) := ∑ n ∈ Finset.range (P s), idealCycleCoefficient β n
  have hThermal : 0 ≤ thermal := mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ.le _)
  have hB : Tendsto B large (𝓝 thermal) := (tendsto_sum_idealCycleCoefficient hβ).comp hCutoff
  have hSq : Tendsto (fun s ↦ (B s - thermal) ^ 2 + C s * B s) large (𝓝 0) := by
    simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, add_zero] using
      (((hB.sub (tendsto_const_nhds (x := thermal))).pow 2).add (hSame.mul hB))
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  have hSmall : ∀ᶠ s in large, Real.sqrt ((B s - thermal) ^ 2 + C s * B s) < ε / 2 := by
    rw [Real.sqrt_zero] at hSqrt
    exact hSqrt.eventually_lt_const (half_pos hε)
  filter_upwards [hSmall] with s hs
  have hFixedScale := eventually_canonicalTerminalShortDensityError_le_fixed_of_ratio b v T ρ q rate hρ hZ
    (A s) (hA s) (P s) hβ hThermal (hVolume s) (sameCycle s) (hRatio s) (hRatioBound s)
    hTemp hSideHeat (hFit s)
    (fun n _ ↦ hQ n) (fun n _ ↦ hAccept n) (fun n _ ↦ hFixed n) hRate (hRemove s)
    (ε / 2) (half_pos hε)
  exact hFixedScale.mono fun i hi ↦ hi.trans (by linarith only [hs])

theorem eventually_canonicalTerminalShortDensityError_successive
    {σ : Type*} {large : Filter σ}
    (hρ : ∀ i, 0 < ρ i) (hZ : ∀ᶠ i in f, 0 < Z[i])
    (A : (s : σ) → (i : ι) → Set (X[i])) (hA : ∀ s i, MeasurableSet (A s i))
    (P : σ → ℕ) (W : σ → ℝ) (hW : ∀ s, 0 < W s) {β : ℝ} (hβ : 0 < β)
    (hVolume : ∀ s, Tendsto (fun i ↦ ρ i * (volume : Measure (X[i])).real (A s i)) f (𝓝 (W s)))
    (hCutoff : Tendsto P large atTop) (hSame : Tendsto (fun s ↦ ((P s : ℕ) : ℝ) / W s) large (𝓝 0))
    (hTemp : Tendsto (fun i ↦ βOf[i]) f (𝓝 β))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) f atTop)
    (hFit : ∀ s, ∀ᶠ i in f, P s ≤ (b i).particles)
    (hQ : ∀ n, Tendsto (fun i ↦ q i n) f (𝓝 1))
    (hAccept : ∀ n, ∀ᶠ i in f, 0 ≤ q i n ∧ 0 < bath[i, n + 1] ∧
      ENNReal.ofReal (q i n) ≤ cycleInsertionAcceptance (b i) (v i) (T i)
        ((b i).particles - (n + 1)) (Nat.succ_pos n))
    (hFixed : ∀ n, Tendsto (fun i ↦ bath[i, n + 1] / Z[i]) f (𝓝 1))
    (hRate : Tendsto rate f (𝓝 0))
    (hRemove : ∀ s, ∀ᶠ i in f, ∀ k ≤ min (b i).particles (2 * P s), bath[i, k] / Z[i] ≤ Real.exp (rate i * k)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ i in f,
      canonicalTerminalShortDensityError (b i) (v i) (T i) (A s i) (P s) (ρ i) thermal < ε :=
  eventually_canonicalTerminalShortDensityError_successive_of_ratio b v T ρ q rate hρ hZ A hA P hβ
    (fun s ↦ (tendsto_order.1 (hVolume s)).1 0 (hW s))
    (fun s i ↦ (P s : ℝ) / (ρ i * (volume : Measure (X[i])).real (A s i)))
    (fun s ↦ (P s : ℝ) / W s)
    (fun s ↦ tendsto_const_nhds.div (hVolume s) (hW s).ne')
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    hCutoff hSame hTemp hSideHeat hFit hQ hAccept hFixed hRate hRemove

omit f b v T ρ q rate in
/-- A cutoff of order the square of the nominal width gives a vanishing
same-cycle correction for cubes of comparable widths. -/
theorem tendsto_terminalShortCutoff_div_cubeVolume
    {σ : Type*} {large : Filter σ} (P : σ → ℕ) (R width : σ → ℝ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hR : Tendsto R large atTop)
    (hCut : ∀ᶠ s in large, (P s : ℝ) ≤ C * (R s) ^ 2)
    (hWidth : ∀ᶠ s in large, c * R s ≤ width s) :
    Tendsto (fun s ↦ (P s : ℝ) / (width s) ^ 3) large (𝓝 0) := by
  have hUpper : Tendsto (fun s ↦ (C / c ^ 3) * (R s)⁻¹) large (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp hR).const_mul (C / c ^ 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [hR.eventually (eventually_gt_atTop (0 : ℝ)), hWidth] with s hs hw
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg ((mul_pos hc hs).le.trans hw) _)
  · filter_upwards [hR.eventually (eventually_gt_atTop (0 : ℝ)), hWidth, hCut] with s hs hw hk
    have hPos : 0 < c * R s := mul_pos hc hs
    calc
      _ ≤ (C * (R s) ^ 2) / ((c * R s) ^ 3) :=
        div_le_div₀ (by positivity) hk (pow_pos hPos 3) (pow_le_pow_left₀ hPos.le hw 3)
      _ = _ := by field_simp [hc.ne', hs.ne']

omit f q rate v T in
/-- The density-scaled cube volume is the cube of its density-scaled width. -/
theorem terminalScaledCubeWidth_cube (hρ : ∀ i, 0 < ρ i) (i : ι)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n)
    (w : ℝ) (hw : 0 ≤ w) (hw₁ : w < 1 / 2) :
    (torusTerminalCubeWidth (b i).side m n w / densityLength (ρ i)) ^ 3 =
      ρ i * (volume : Measure (X[i])).real (torusTerminalCube (b i).side site w cell) := by
  let a := torusTerminalCubeWidth (b i).side m n w
  have ha : 0 < a := torusTerminalCubeWidth_pos (b i).side hm hn hw₁
  change (a / densityLength (ρ i)) ^ 3 = ρ i * (volume : Measure (X[i])).real _
  rw [measureReal_def, volume_torusTerminalCube (b i).side hm hn site cell hw hw₁.le, ENNReal.toReal_ofReal (pow_nonneg ha.le _), div_pow, densityLength_cube (hρ i),
    div_inv_eq_mul, mul_comm]

set_option maxHeartbeats 1200000 in
/-- The successive limit holds for the actual rounded terminal cubes
uniformly in their mesh indices and offsets. -/
theorem eventually_canonicalTerminalShortDensityError_cube_successive
    {σ : Type*} {large : Filter σ}
    (hρ : ∀ i, 0 < ρ i) (hZ : ∀ᶠ i in f, 0 < Z[i])
    (m n : σ → ι → ℕ) (hm : ∀ s i, 0 < m s i) (hn : ∀ s i, 0 < n s i)
    (site : ∀ s i, Fin 3 → Fin (m s i)) (cell : ∀ s i, Fin 3 → Fin (n s i))
    (w : σ → ι → ℝ) (hw : ∀ s i, 0 ≤ w s i) (hw₁ : ∀ s i, w s i < 1 / 2)
    (P : σ → ℕ) (width : σ → ℝ) (hWidth : ∀ s, 0 < width s) {β : ℝ} (hβ : 0 < β)
    (hCube : ∀ s, Tendsto (fun i ↦ torusTerminalCubeWidth (b i).side (m s i) (n s i) (w s i) /
      densityLength (ρ i)) f (𝓝 (width s)))
    (hCutoff : Tendsto P large atTop)
    (hSame : Tendsto (fun s ↦ (P s : ℝ) / (width s) ^ 3) large (𝓝 0))
    (hTemp : Tendsto (fun i ↦ βOf[i]) f (𝓝 β))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) f atTop)
    (hFit : ∀ s, ∀ᶠ i in f, P s ≤ (b i).particles)
    (hQ : ∀ n, Tendsto (fun i ↦ q i n) f (𝓝 1))
    (hAccept : ∀ n, ∀ᶠ i in f, 0 ≤ q i n ∧ 0 < bath[i, n + 1] ∧
      ENNReal.ofReal (q i n) ≤ cycleInsertionAcceptance (b i) (v i) (T i)
        ((b i).particles - (n + 1)) (Nat.succ_pos n))
    (hFixed : ∀ n, Tendsto (fun i ↦ bath[i, n + 1] / Z[i]) f (𝓝 1))
    (hRate : Tendsto rate f (𝓝 0))
    (hRemove : ∀ s, ∀ᶠ i in f, ∀ k ≤ min (b i).particles (2 * P s), bath[i, k] / Z[i] ≤ Real.exp (rate i * k)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ i in f,
      canonicalTerminalShortDensityError (b i) (v i) (T i)
        (torusTerminalCube (b i).side (site s i) (w s i) (cell s i)) (P s) (ρ i) thermal < ε := by
  let A (s : σ) (i : ι) := torusTerminalCube (b i).side (site s i) (w s i) (cell s i)
  refine eventually_canonicalTerminalShortDensityError_successive b v T ρ q rate hρ hZ A
    (fun s i ↦ measurableSet_torusTerminalCube _ _ _ _) P (fun s ↦ (width s) ^ 3)
    (fun s ↦ pow_pos (hWidth s) _) hβ ?_ hCutoff hSame hTemp hSideHeat hFit hQ hAccept hFixed hRate hRemove
  intro s
  refine ((hCube s).pow 3).congr ?_
  exact fun i ↦ terminalScaledCubeWidth_cube b ρ hρ i (hm s i) (hn s i) (site s i) (cell s i)
    (w s i) (hw s i) (hw₁ s i)

set_option maxHeartbeats 1200000 in
/-- The successive limit needs only a lower bound on the actual rounded
width, even if the scaled width varies in the dilute limit. -/
theorem eventually_canonicalTerminalShortDensityError_cube_successive_of_width_lower
    {σ : Type*} {large : Filter σ}
    (hρ : ∀ i, 0 < ρ i) (hZ : ∀ᶠ i in f, 0 < Z[i])
    (m n : σ → ι → ℕ) (hm : ∀ s i, 0 < m s i) (hn : ∀ s i, 0 < n s i)
    (site : ∀ s i, Fin 3 → Fin (m s i)) (cell : ∀ s i, Fin 3 → Fin (n s i))
    (w : σ → ι → ℝ) (hw : ∀ s i, 0 ≤ w s i) (hw₁ : ∀ s i, w s i < 1 / 2)
    (P : σ → ℕ) (width : σ → ℝ) (hWidth : ∀ s, 0 < width s) {β : ℝ} (hβ : 0 < β)
    (hCube : ∀ s, ∀ᶠ i in f, width s ≤ torusTerminalCubeWidth (b i).side (m s i) (n s i) (w s i) /
      densityLength (ρ i))
    (hCutoff : Tendsto P large atTop)
    (hSame : Tendsto (fun s ↦ (P s : ℝ) / (width s) ^ 3) large (𝓝 0))
    (hTemp : Tendsto (fun i ↦ βOf[i]) f (𝓝 β))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) f atTop)
    (hFit : ∀ s, ∀ᶠ i in f, P s ≤ (b i).particles)
    (hQ : ∀ n, Tendsto (fun i ↦ q i n) f (𝓝 1))
    (hAccept : ∀ n, ∀ᶠ i in f, 0 ≤ q i n ∧ 0 < bath[i, n + 1] ∧
      ENNReal.ofReal (q i n) ≤ cycleInsertionAcceptance (b i) (v i) (T i)
        ((b i).particles - (n + 1)) (Nat.succ_pos n))
    (hFixed : ∀ n, Tendsto (fun i ↦ bath[i, n + 1] / Z[i]) f (𝓝 1))
    (hRate : Tendsto rate f (𝓝 0))
    (hRemove : ∀ s, ∀ᶠ i in f, ∀ k ≤ min (b i).particles (2 * P s), bath[i, k] / Z[i] ≤ Real.exp (rate i * k)) :
    let thermal := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    ∀ ε > (0 : ℝ), ∀ᶠ s in large, ∀ᶠ i in f,
      canonicalTerminalShortDensityError (b i) (v i) (T i)
        (torusTerminalCube (b i).side (site s i) (w s i) (cell s i)) (P s) (ρ i) thermal < ε := by
  let A (s : σ) (i : ι) := torusTerminalCube (b i).side (site s i) (w s i) (cell s i)
  have hVolumeBound (s : σ) : ∀ᶠ i in f, (width s) ^ 3 ≤ ρ i * (volume : Measure (X[i])).real (A s i) := by
    filter_upwards [hCube s] with i hi
    rw [← terminalScaledCubeWidth_cube b ρ hρ i (hm s i) (hn s i) (site s i) (cell s i)
      (w s i) (hw s i) (hw₁ s i)]
    exact pow_le_pow_left₀ (hWidth s).le hi 3
  have hVolume (s : σ) : ∀ᶠ i in f, 0 < ρ i * (volume : Measure (X[i])).real (A s i) :=
    (hVolumeBound s).mono fun _ hi ↦ (pow_pos (hWidth s) 3).trans_le hi
  refine eventually_canonicalTerminalShortDensityError_successive_of_ratio b v T ρ q rate hρ hZ A
    (fun s i ↦ measurableSet_torusTerminalCube _ _ _ _) P hβ hVolume
    (fun s _ ↦ (P s : ℝ) / (width s) ^ 3) (fun s ↦ (P s : ℝ) / (width s) ^ 3)
    (fun _ ↦ tendsto_const_nhds) ?_ hCutoff hSame hTemp hSideHeat hFit hQ hAccept hFixed hRate hRemove
  intro s
  exact (hVolumeBound s).mono fun _ hi ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (hWidth s) 3) hi

omit f b v T ρ q rate in
/-- With no excluded short cycles, the normalized error equals the
absolute thermal density. In the cold regime that density vanishes. -/
theorem canonicalTerminalShortDensityError_zero_cutoff (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (A : Set (Torus b.side)) (ρ thermal : ℝ) :
    canonicalTerminalShortDensityError b v T A 0 ρ thermal = |thermal| := by
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hC (p : CanonicalLoopSample b) :
      canonicalTerminalCount b A (fun j ↦ {σ | (Finset.univ.filter (σ.SameCycle j)).card ≤ 0}) p = 0 := by
    unfold canonicalTerminalCount
    apply Finset.sum_eq_zero
    intro j _
    apply indicator_of_notMem
    intro h
    have hj : (Finset.univ.filter (p.1.SameCycle j)).card ≤ 0 := h.2
    rw [← rootedCycleLength_eq_card_sameCycle] at hj
    exact (rootedCycleLength_pos p.1 j).not_ge hj
  simp only [canonicalTerminalShortDensityError, hC, zero_div, zero_sub, abs_neg, integral_const,
    probReal_univ, one_smul]

end
end BoseEinstein
