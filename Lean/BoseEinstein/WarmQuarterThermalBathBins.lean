import BoseEinstein.WarmQuarterThermalBinContact

/-! The simultaneous physical clock of the insertion and the old bath
covers every equal-phase bath contact. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal

open private canonicalLoopBranch from BoseEinstein.CanonicalVacancyHalves
open private warmQuarterThermalSelfContact from BoseEinstein.WarmQuarterThermalSelfContact

noncomputable section

/-- The chronological mesh index for this half-period leg of the inserted cycle. -/
def warmQuarterThermalLegIndex {k : ℕ} (branch : Bool) (i : Fin k) : Fin (2 * k) :=
  if branch then cycleOddIdx i else cycleEvenIdx i

/-- Branch one is read from its midpoint, against the chronological cycle clock. -/
def warmQuarterThermalLegPhase {m : ℕ} (branch : Bool) (j : Fin m) : Fin m :=
  if branch then j else j.rev

def warmQuarterThermalLegBinStart {k m : ℕ} (branch : Bool) (i : Fin k) (j : Fin m) : Time :=
  meshTime (warmQuarterThermalLegIndex branch i)
    (sparseProbePhaseMeshTime m (warmQuarterThermalLegPhase branch j).castSucc)

def warmQuarterThermalLegBinEnd {k m : ℕ} (branch : Bool) (i : Fin k) (j : Fin m) : Time :=
  meshTime (warmQuarterThermalLegIndex branch i)
    (sparseProbePhaseMeshTime m (warmQuarterThermalLegPhase branch j).succ)

private theorem warmQuarterThermalLegBin_le {k m : ℕ} (branch : Bool) (i : Fin k) (j : Fin m) :
    warmQuarterThermalLegBinStart branch i j ≤ warmQuarterThermalLegBinEnd branch i j := by
  have hPhase := sparseProbePhaseMeshTime_le (warmQuarterThermalLegPhase branch j)
  change (((warmQuarterThermalLegIndex branch i).val : ℝ) +
    (sparseProbePhaseMeshTime m (warmQuarterThermalLegPhase branch j).castSucc : ℝ)) / (2 * k : ℕ) ≤
    (((warmQuarterThermalLegIndex branch i).val : ℝ) +
      (sparseProbePhaseMeshTime m (warmQuarterThermalLegPhase branch j).succ : ℝ)) / (2 * k : ℕ)
  exact div_le_div_of_nonneg_right (add_le_add_right (show (_ : ℝ) ≤ _ from hPhase) _) (Nat.cast_nonneg _)

private theorem warmQuarterThermalLegBin_width {k m : ℕ} (branch : Bool) (i : Fin k) (j : Fin m) :
    (warmQuarterThermalLegBinEnd branch i j : ℝ) - (warmQuarterThermalLegBinStart branch i j : ℝ) =
      1 / ((2 * k : ℕ) * (m : ℝ)) := by
  have hm : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr j.pos).ne'
  have hk : ((2 * k : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos (by decide : 0 < 2) i.pos)).ne'
  let a := warmQuarterThermalLegIndex branch i
  let v := warmQuarterThermalLegPhase branch j
  change ((a.val : ℝ) + ((v.val + 1 : ℕ) : ℝ) / m) / (2 * k : ℕ) -
      ((a.val : ℝ) + (v.val : ℝ) / m) / (2 * k : ℕ) = _
  push_cast at hk ⊢
  field_simp
  ring

private theorem warmQuarterThermalLegBin_start_lt_one {k m : ℕ} (branch : Bool) (i : Fin k) (j : Fin m) :
    (warmQuarterThermalLegBinStart branch i j : ℝ) < 1 := by
  have hw := warmQuarterThermalLegBin_width branch i j
  have hp : 0 < 1 / ((2 * k : ℕ) * (m : ℝ)) :=
    div_pos zero_lt_one (mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (by decide : 0 < 2) i.pos)) (Nat.cast_pos.mpr j.pos))
  linarith only [hw, hp, (warmQuarterThermalLegBinEnd branch i j).property.2]

private theorem warmQuarterThermalLegBin_read {k m : ℕ} (branch : Bool) (i : Fin k) (j : Fin m) (q : Time) :
    sparseProbeBridgeBinTime (warmQuarterThermalLegBinStart branch i j) (warmQuarterThermalLegBinEnd branch i j)
      (warmQuarterThermalLegBin_le branch i j) (if !branch then reverseTime q else q) =
    meshTime (warmQuarterThermalLegIndex branch i)
      (let p := sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.castSucc)
        (sparseProbePhaseMeshTime m j.succ) (sparseProbePhaseMeshTime_le j) q
       if !branch then reverseTime p else p) := by
  cases branch
  · simp only [Bool.not_false, ite_true, warmQuarterThermalLegBinStart, warmQuarterThermalLegBinEnd,
      warmQuarterThermalLegPhase, Bool.false_eq_true, ite_false, sparseProbePhaseMesh_reflect]
    apply Subtype.ext
    simp only [sparseProbeBridgeBinTime, meshTime, ContinuousMap.coe_mk]
    ring
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, warmQuarterThermalLegBinStart,
      warmQuarterThermalLegBinEnd, warmQuarterThermalLegPhase, ite_true]
    apply Subtype.ext
    simp only [sparseProbeBridgeBinTime, meshTime, ContinuousMap.coe_mk]
    ring

/-- The actual inserted leg paired with a physical bath bin. -/
def warmQuarterThermalLegBinPath (b : Box) (T : Temperature) {k m : ℕ} (branch : Bool) (i : Fin k)
    (j : Fin m) (x : Torus b.side) (β : Bridge.Noise) : ConfigurationPath 1 b.side :=
  warmQuarterThermalBinPath b (T.val⁻¹ / 2) k x (warmQuarterThermalLegBinStart branch i j)
    (warmQuarterThermalLegBinEnd branch i j) (warmQuarterThermalLegBin_le branch i j) (!branch) β

theorem measurable_warmQuarterThermalLegBinPath (b : Box) (T : Temperature) {k m : ℕ}
    (branch : Bool) (i : Fin k) (j : Fin m) :
    Measurable (fun p : Torus b.side × Bridge.Noise ↦ warmQuarterThermalLegBinPath b T branch i j p.1 p.2) :=
  measurable_warmQuarterThermalBinPath b _ k _ _ (warmQuarterThermalLegBin_le branch i j) (!branch)

private theorem warmQuarterThermalLegBinPath_branch1 (b : Box) (T : Temperature) {k m : ℕ}
    (hk : 0 < k) (i : Fin k) (j : Fin m) (p : Torus b.side × Bridge.Noise) (q : Time) :
    warmQuarterThermalLegBinPath b T false i j p.1 p.2 q 0 =
      loopBranchPath (b.withParticles k) (T.val⁻¹ / 2)
        (zeroWindingCycleSample b (T.val⁻¹ / 2) hk p).1 (zeroWindingCycleSample b (T.val⁻¹ / 2) hk p).2.1
        (sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
          (sparseProbePhaseMeshTime_le j) q) i := by
  rw [zeroWindingCycleSample_branch1_path b (div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num)) hk]
  unfold warmQuarterThermalLegBinPath
  change zeroWindingCyclePos b _ k p.1 p.2 _ = _
  rw [warmQuarterThermalLegBin_read]
  rfl

private theorem warmQuarterThermalLegBinPath_branch2 (b : Box) (T : Temperature) {k m : ℕ}
    (hk : 0 < k) (i : Fin k) (j : Fin m) (p : Torus b.side × Bridge.Noise)
    (hEnd : ∀ a : Fin 3, p.2 a 0 = 0 ∧ p.2 a 1 = 0) (q : Time) :
    let c := zeroWindingCycleSample b (T.val⁻¹ / 2) hk p
    warmQuarterThermalLegBinPath b T true i j p.1 p.2 q 0 =
      loopBranchPath (b.withParticles k) (T.val⁻¹ / 2)
        (c.1.1, relabelConfiguration (b.withParticles k) (finRotate k) c.1.2) c.2.2
        (sparseProbeBridgeBinTime (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
          (sparseProbePhaseMeshTime_le j) q) i := by
  dsimp only
  rw [zeroWindingCycleSample_branch2_path b (div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num)) hk _ hEnd]
  unfold warmQuarterThermalLegBinPath
  change zeroWindingCyclePos b _ k p.1 p.2 _ = _
  rw [warmQuarterThermalLegBin_read]
  rfl

set_option maxHeartbeats 1100000 in
/-- After holding the physical root fixed, each leg on one microscopic
bin can be summed over any family of common-translate probe offsets. -/
theorem exists_warmQuarterThermalLegBinContact_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {I : Type*} [Fintype I] (b : Box) (T : Temperature)
      {k : ℕ} {u R : ℝ}, 0 < u → 4 * u ^ 2 ≤ T.val⁻¹ / 2 → 0 ≤ R → R ≤ u * R₀ →
      let m := sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)
      ∀ (branch : Bool) (i : Fin k) (j : Fin m) (center : I → Torus b.side)
        (bath : Measure (ConfigurationPath 1 b.side))
        {density : Torus b.side → ℝ≥0∞} (_hDensity : Measurable density)
        [SFinite ((volume : Measure (Torus b.side)).withDensity density)] (A C : ℝ≥0∞),
      (∀ z, ∑ i, density (z + center i) ≤ A) →
      let s := (T.val⁻¹ / 2) / (m : ℝ)
      bath ≤ C • (sparseProbeFreeBathLaw b.side s density false + sparseProbeFreeBathLaw b.side s density true) →
      (∑ c, sparseProbeBinContactExpectation b.side R
        (Bridge.law.map (warmQuarterThermalLegBinPath b T branch i j (center c))) bath) ≤
        ENNReal.ofReal (u ^ 3) * (C * (A * K)) := by
  obtain ⟨K, hK, hContact⟩ := exists_warmQuarterThermalBinContact_le hR₀
  refine ⟨K, hK, ?_⟩
  intro I _ b T k u R hu hSmall hR hRange m branch i j center bath density hDensity _ A C hCap s hBath
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr j.pos
  obtain ⟨_, hmlo, _⟩ := sparseProbeWarmBathEvenMesh_bounds hu hSmall
  have hs : s ≤ u ^ 2 := (div_le_iff₀ hm).mpr (by
    have hh := (div_le_iff₀ (sq_pos_of_pos hu)).mp hmlo
    linarith only [hh])
  have hτ : 0 ≤ 2 * ((2 * k : ℕ) * (T.val⁻¹ / 2)) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num)))
  have hScale : Real.sqrt (2 * ((2 * k : ℕ) * (T.val⁻¹ / 2))) *
      Real.sqrt ((warmQuarterThermalLegBinEnd branch i j : ℝ) - (warmQuarterThermalLegBinStart branch i j : ℝ)) ≤ 2 * u := by
    rw [← Real.sqrt_mul hτ, warmQuarterThermalLegBin_width,
      show 2 * ((2 * k : ℕ) * (T.val⁻¹ / 2)) * (1 / ((2 * k : ℕ) * (m : ℝ))) = 2 * s by
        have hck : ((2 * k : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos (by decide : 0 < 2) i.pos)).ne'
        unfold s
        field_simp [hck, hm.ne'],
      ← Real.sqrt_sq (show 0 ≤ 2 * u by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hs, sq_nonneg u])
  exact hContact b (T.val⁻¹ / 2) k hu hR hRange hs _ _ (warmQuarterThermalLegBin_le branch i j)
    (warmQuarterThermalLegBin_start_lt_one branch i j) hScale (!branch) center bath hDensity A C hCap hBath

end
end BoseEinstein



