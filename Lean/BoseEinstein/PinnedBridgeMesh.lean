import BoseEinstein.PinnedBridgeIncrement
import OAI.Analysis.HardSphere.Bridges.BridgeHighMoment

/-!
# Short-bin fluctuations of a pinned bridge

The eighth moment controls the chance of a large fluctuation in one
bin. At separated bin starts the three-coordinate density controls
the probability of a small difference.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.PathCutoff OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The bound on the physical increments anywhere in one time bin. -/
def pinnedBridgeBinFluctuation {n : ℕ} (t : ℝ) (i : Fin n) (β : OAI.HardSphere.Bridge.Noise) : ℝ :=
  Real.sqrt (2 * t) * incrementSize (meshTime i 0) (meshRemainder i) β

theorem pinnedBridgeBinFluctuation_nonneg {n : ℕ} (t : ℝ) (i : Fin n)
    (β : OAI.HardSphere.Bridge.Noise) : 0 ≤ pinnedBridgeBinFluctuation t i β :=
  mul_nonneg (Real.sqrt_nonneg _) (incrementSize_nonneg _ _ _)

theorem pinnedBridgeBin_eval {n : ℕ} (t : ℝ) (i : Fin n)
    (β : OAI.HardSphere.Bridge.Noise) (q : Time) (j : Fin 3) :
    |Real.sqrt (2 * t) * (β j (meshTime i q) - β j (meshTime i 0))| ≤
      pinnedBridgeBinFluctuation t i β := by
  have hq : (prefixTime (meshRemainder i) q : ℝ) ≤ (meshRemainder i : ℝ) := by
    change (meshRemainder i : ℝ) * (q : ℝ) ≤ (meshRemainder i : ℝ)
    exact mul_le_of_le_one_right (meshRemainder i).property.1 q.property.2
  have h := incrementFluctuation_eval (t := t) (r := 1) (by norm_num) (meshTime i 0)
    (meshRemainder i) (prefixTime (meshRemainder i) q) hq β j
  simpa only [mesh_suffix_time, one_mul, incrementFluctuation, div_one, pinnedBridgeBinFluctuation] using h

/-- The universal eighth-moment factor in the single-bin bound. -/
def pinnedBridgeBinMomentConstant : ℝ := (3 ^ (8 : ℕ) * 3 * 2 ^ (9 : ℕ)) * normPowerMean 8

theorem pinnedBridgeBinMomentConstant_nonneg : 0 ≤ pinnedBridgeBinMomentConstant :=
  mul_nonneg (by norm_num) (normPowerMean_nonneg 8)

private theorem pinnedBridgeBin_power_integrable {n : ℕ} (t : ℝ) (i : Fin n) :
    Integrable (fun β ↦ (pinnedBridgeBinFluctuation t i β) ^ 8) OAI.HardSphere.Bridge.law := by
  have h := (incrementSize_memLp_power (meshTime i 0) (meshRemainder i) 8).integrable_norm_pow
    (by norm_num : (8 : ℕ) ≠ 0)
  have h' : Integrable (fun β : OAI.HardSphere.Bridge.Noise ↦
      (incrementSize (meshTime i 0) (meshRemainder i) β) ^ 8) OAI.HardSphere.Bridge.law := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (incrementSize_nonneg _ _ _)] using h
  simpa only [pinnedBridgeBinFluctuation, mul_pow] using h'.const_mul (Real.sqrt (2 * t) ^ 8)

theorem integral_pinnedBridgeBin_power_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    (∫ β, pinnedBridgeBinFluctuation t i β ^ 8 ∂OAI.HardSphere.Bridge.law) ≤
      pinnedBridgeBinMomentConstant * (2 * t / n) ^ 4 := by
  have h := incrementSize_power_mean (meshTime i 0) (meshRemainder i) 8 (by norm_num)
  rw [mesh_remaining] at h
  have he₁ : Real.sqrt (2 * t) ^ 8 = (2 * t) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  have he₂ : Real.sqrt (1 / (n : ℝ)) ^ 8 = (1 / (n : ℝ)) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  rw [show (fun β ↦ pinnedBridgeBinFluctuation t i β ^ 8) =
      (fun β ↦ (Real.sqrt (2 * t)) ^ 8 * incrementSize (meshTime i 0) (meshRemainder i) β ^ 8) from
      funext (fun _ ↦ mul_pow ..), integral_const_mul, he₁]
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg (by positivity) _)).trans_eq
  rw [he₂]
  unfold pinnedBridgeBinMomentConstant
  ring

/-- A bin contributes a bad modulus event with probability bounded by its eighth moment. -/
theorem measure_pinnedBridgeBinFluctuation_ge {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : Fin n)
    {s : ℝ} (hs : 0 < s) :
    OAI.HardSphere.Bridge.law {β | s ≤ pinnedBridgeBinFluctuation t i β} ≤
      ENNReal.ofReal (pinnedBridgeBinMomentConstant * (2 * t / n) ^ 4 / s ^ 8) := by
  let f (β : OAI.HardSphere.Bridge.Noise) := ENNReal.ofReal (pinnedBridgeBinFluctuation t i β ^ 8)
  have hF : Measurable f := (((incrementSize_continuous (meshTime i 0) (meshRemainder i)).const_mul
    (Real.sqrt (2 * t))).pow 8).measurable.ennreal_ofReal
  have hν : ENNReal.ofReal (s ^ 8) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hs _)).ne'
  have hLower : {β | s ≤ pinnedBridgeBinFluctuation t i β} ⊆ {β | ENNReal.ofReal (s ^ 8) ≤ f β} :=
    fun β hβ ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs.le hβ _)
  have hInt : (∫⁻ β, f β ∂OAI.HardSphere.Bridge.law) ≤
      ENNReal.ofReal (pinnedBridgeBinMomentConstant * (2 * t / n) ^ 4) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (pinnedBridgeBin_power_integrable t i)
      (Filter.Eventually.of_forall (fun β ↦ pow_nonneg (pinnedBridgeBinFluctuation_nonneg t i β) _))]
    exact ENNReal.ofReal_le_ofReal (integral_pinnedBridgeBin_power_le ht i)
  calc
    _ ≤ OAI.HardSphere.Bridge.law {β | ENNReal.ofReal (s ^ 8) ≤ f β} := measure_mono hLower
    _ ≤ (∫⁻ β, f β ∂OAI.HardSphere.Bridge.law) / ENNReal.ofReal (s ^ 8) :=
      meas_ge_le_lintegral_div hF.aemeasurable hν ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (pinnedBridgeBinMomentConstant * (2 * t / n) ^ 4) / ENNReal.ofReal (s ^ 8) :=
      by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hInt (show 0 ≤ (ENNReal.ofReal (s ^ 8))⁻¹ from zero_le)
    _ = _ := (ENNReal.ofReal_div_of_pos (pow_pos hs _)).symm

/-- The two points are on different time bins of the same bridge, compared at equal phase. -/
def pinnedBridgeBinContact {n : ℕ} (t r : ℝ) (i j : Fin n) : Set OAI.HardSphere.Bridge.Noise :=
  {β | ∃ q : Time, ∀ a : Fin 3,
    |Real.sqrt (2 * t) * (β a (meshTime j q) - β a (meshTime i q))| ≤ r}

private theorem meshStart_difference {n : ℕ} (i j : Fin n) :
    (meshTime j 0 : ℝ) - (meshTime i 0 : ℝ) = ((j : ℝ) - (i : ℝ)) / n := by
  change (((j : ℝ) + 0) / n - ((i : ℝ) + 0) / n) = _
  rw [add_zero, add_zero, div_sub_div_same]

/-- Contact in one pair of bins is bounded by the small difference at the starts
and the two large-fluctuation events. -/
theorem measure_pinnedBridgeBinContact_le {n : ℕ} {t r s : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hs : 0 < s)
    (i j : Fin n) (hij : i < j) :
    OAI.HardSphere.Bridge.law (pinnedBridgeBinContact t r i j) ≤
      ENNReal.ofReal ((2 * (r + 2 * s) *
        (Real.sqrt (2 * Real.pi *
          (scaledBridgeDifferenceVariance t (((j : ℝ) - (i : ℝ)) / n) : ℝ)))⁻¹) ^ 3) +
      2 * ENNReal.ofReal (pinnedBridgeBinMomentConstant * (2 * t / n) ^ 4 / s ^ 8) := by
  let a := meshTime i 0
  let b := meshTime j 0
  let H := {β : OAI.HardSphere.Bridge.Noise | ∀ k : Fin 3, |Real.sqrt (2 * t) * (β k b - β k a)| ≤ r + 2 * s}
  let I := {β : OAI.HardSphere.Bridge.Noise | s ≤ pinnedBridgeBinFluctuation t i β}
  let J := {β : OAI.HardSphere.Bridge.Noise | s ≤ pinnedBridgeBinFluctuation t j β}
  have hSub : pinnedBridgeBinContact t r i j ⊆ H ∪ (I ∪ J) := by
    rintro β ⟨q, hq⟩
    by_cases hi : β ∈ I
    · exact Or.inr (Or.inl hi)
    by_cases hj : β ∈ J
    · exact Or.inr (Or.inr hj)
    apply Or.inl
    intro k
    have hi' := (pinnedBridgeBin_eval t i β q k).trans (le_of_lt (lt_of_not_ge hi))
    have hj' := (pinnedBridgeBin_eval t j β q k).trans (le_of_lt (lt_of_not_ge hj))
    let R := Real.sqrt (2 * t)
    let u := β k (meshTime j q)
    let v := β k (meshTime i q)
    let x := β k a
    let y := β k b
    change |R * (y - x)| ≤ r + 2 * s
    rw [show R * (y - x) = R * (u - v) - R * (u - y) + R * (v - x) by ring]
    have hi'' : |R * (v - x)| ≤ s := hi'
    have hj'' : |R * (u - y)| ≤ s := hj'
    have hq' : |R * (u - v)| ≤ r := hq k
    calc
      _ ≤ |R * (u - v) - R * (u - y)| + |R * (v - x)| := abs_add_le _ _
      _ ≤ (|R * (u - v)| + |R * (u - y)|) + |R * (v - x)| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := by linarith only [hi'', hj'', hq']
  have hdiff := meshStart_difference i j
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have hd₀ : (a : ℝ) < b := by
    apply sub_pos.mp
    rw [hdiff]
    exact div_pos (sub_pos.mpr (by exact_mod_cast hij)) hn
  have hd₁ : (b : ℝ) - (a : ℝ) < 1 := by
    rw [hdiff]
    apply (div_lt_one hn).mpr
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hj : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.isLt
    linarith only [hi, hj]
  have hH := scaledBridgeDifference_cube_le ht a b hd₀.le hd₀ hd₁ (δ := r + 2 * s) (by linarith)
  rw [hdiff] at hH
  have hI := measure_pinnedBridgeBinFluctuation_ge ht.le i hs
  have hJ := measure_pinnedBridgeBinFluctuation_ge ht.le j hs
  exact (measure_mono hSub).trans ((measure_union_le H _).trans
    ((add_le_add hH (le_trans (measure_union_le I J) (add_le_add hI hJ))).trans_eq (by rw [two_mul (ENNReal.ofReal (pinnedBridgeBinMomentConstant * (2 * t / n) ^ 4 / s ^ 8))])))

end
end BoseEinstein
