import BoseEinstein.WarmTransportHeldMarginOverlapInputs
import BoseEinstein.WarmTransportCommonSecondMomentScales

/-! Common rounded scales for the actual warm held-margin bound. -/

namespace BoseEinstein

open Filter GoodSiteRouting MarkedSegment MeasureTheory Set
open scoped Classical ENNReal Topology

noncomputable section
set_option maxHeartbeats 2200000

/-- The terminal clearance error, including the home cap and physical
marking-volume normalization, tends to zero uniformly over rounding. -/
theorem eventually_roundedWarmHeldClearanceCost
    (v : Interaction) (density : ℕ → ℝ) (hρ : ∀ i, 0 < density i)
    (hρ₀ : Tendsto density atTop (𝓝 0))
    {base : ℕ} (hb : 0 < base) {upper c γ ε : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (density i),
      let b := scaledBox (hρ i) box
      let u := (v.densityDilation (hρ i)).scatteringLength
      ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
        let r := torusMeshWidth b.side mesh.siteCount
        let cap := ⌊r ^ 10⌋₊
        let M := max upper 2 / r ^ 3
        let B := 4 * Real.pi * (u ^ (1 / 16 : ℝ)) ^ 3
        (cap : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * B)) / ((γ * c) * r) ≤ ε := by
  let u (i : ℕ) := (v.densityDilation (hρ i)).scatteringLength
  let B (i : ℕ) := 4 * Real.pi * ((u i) ^ (1 / 16 : ℝ)) ^ 3
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, Interaction.scatteringLength_densityDilation, zero_mul, Function.comp_apply] using
      h.mul_const v.scatteringLength
  have hClr := (Real.continuousAt_rpow_const 0 (1 / 16) (Or.inr (by norm_num))).tendsto.comp hu
  rw [Real.zero_rpow (by norm_num : (1 / 16 : ℝ) ≠ 0)] at hClr
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [B, Function.comp_apply, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] using
      (hClr.pow 3).const_mul (4 * Real.pi)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with nominal hNominal
  have hn : 0 < nominal := one_pos.trans_le hNominal
  let D := ((base : ℝ) * nominal) ^ 10
  let Mmax := max upper 2 / nominal ^ 3
  let C := D * (Mmax * (2 * D)) / ((γ * c) * nominal)
  have hCost : Tendsto (fun i ↦ C * B i) atTop (𝓝 0) := by simpa only [mul_zero] using hB.const_mul C
  filter_upwards [hCost.eventually_le_const hε] with i hi
  refine Eventually.of_forall fun box ↦ ?_
  intro b u' L mesh r cap M B'
  have hr : r ∈ Icc nominal ((base : ℝ) * nominal) := by
    dsimp only [r]
    rw [mesh.torusMeshWidth_siteCount hb]
    exact ⟨mesh.fineSide_mem.1, mesh.fineSide_mem.2.le⟩
  have hr₀ := hn.trans_le hr.1
  have hCap : (cap : ℝ) ≤ D :=
    (Nat.floor_le (pow_nonneg hr₀.le 10)).trans (pow_le_pow_left₀ hr₀.le hr.2 10)
  have hM : M ≤ Mmax := div_le_div_of_nonneg_left (zero_le_two.trans (le_max_right _ _))
    (pow_pos hn 3) (pow_le_pow_left₀ hn.le hr.1 3)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hMM : 0 ≤ Mmax := by dsimp [Mmax]; positivity
  have hu' : 0 ≤ u' := (Interaction.scatteringLength_pos _).le
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have hCount : ((2 * cap : ℕ) : ℝ) ≤ 2 * D := by push_cast; linarith only [hCap]
  have hLoss : (cap : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * B')) ≤ D * (Mmax * ((2 * D) * B')) := by
    exact mul_le_mul hCap (mul_le_mul hM (mul_le_mul_of_nonneg_right hCount hB') (by positivity) hMM)
      (by positivity) hD
  have hDenom : (γ * c) * nominal ≤ (γ * c) * r := mul_le_mul_of_nonneg_left hr.1 (by positivity)
  calc
    _ ≤ D * (Mmax * ((2 * D) * B')) / ((γ * c) * nominal) :=
      div_le_div₀ (by positivity) hLoss (by positivity) hDenom
    _ = C * B i := by change _ = C * B'; dsimp only [C]; ring
    _ ≤ ε := hi

private theorem roundedWarmMarginCubeVolume {L : SideLength} {N n : ℕ} (hm : 0 < N) (hn : 0 < n)
    {t₀ r w : ℝ} (ht : 0 < t₀) (hr : 0 < r) (hw : 0 ≤ w) (hw₁ : w ≤ 1 / 2)
    (hWidth : (t₀ ^ 2 * r / 4) ^ 3 ≤ torusTerminalCubeWidth L N n w ^ 3)
    (site : Child N) (j : Fin 3 → Fin n) :
    (t₀ ^ 2 / 4) ^ 3 * r ^ 3 ≤ (volume : Measure (Torus L)).real (torusTerminalCube L site w j) := by
  rw [Measure.real_def, volume_torusTerminalCube L hm hn site j hw hw₁, ENNReal.toReal_ofReal]
  · convert hWidth using 1
    ring
  · exact (show 0 ≤ (t₀ ^ 2 * r / 4) ^ 3 by positivity).trans hWidth

/-- Divide the held-margin error by the same physical marking volume on
both sides. The clearance term pays the cap and the route term is
multiplied by the normalized unary intensity. -/
theorem warmTransportHeldMargin_normalize_error_le {d loss mass route errClear errRoute : ℝ}
    (hd : 0 < d) (hLoss : 0 ≤ loss) (hMass : 0 ≤ mass) (hRoute : 0 ≤ route)
    {n cap : ℕ} (hn : n ≤ cap) (hClear : (cap : ℝ) * loss / d ≤ errClear) (hOverlap : route ≤ errRoute) :
    (ENNReal.ofReal d)⁻¹ * (ENNReal.ofReal ((n : ℝ) * loss) + ENNReal.ofReal mass * ENNReal.ofReal route) ≤
      ENNReal.ofReal (errClear + errRoute * (mass / d)) := by
  rw [← ENNReal.ofReal_inv_of_pos hd, ← ENNReal.ofReal_mul hMass,
    ← ENNReal.ofReal_add (by positivity : 0 ≤ (n : ℝ) * loss) (mul_nonneg hMass hRoute),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hL : (n : ℝ) * loss / d ≤ errClear := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hLoss) hd.le).trans hClear
  have hR : route * (mass / d) ≤ errRoute * (mass / d) :=
    mul_le_mul_of_nonneg_right hOverlap (div_nonneg hMass hd.le)
  calc
    _ = (n : ℝ) * loss / d + route * (mass / d) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := add_le_add hL hR

/-- One choice of warm parameters supplies the measured held overlap,
the required small exponent, and the normalized clearance error for both
terminal sites of every rounded mesh. The two terminal cubes can be
chosen independently from any subdivision in the physical width band. -/
theorem exists_eventually_roundedWarmHeldMarginInputs
    (v : Interaction) (density : ℕ → ℝ) (temp : ℕ → Temperature) (hρ : ∀ i, 0 < density i)
    (hρ₀ : Tendsto density atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (temp i).val / idealTemperature (density i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1) :
    ∃ tMax > (0 : ℝ), ∀ t₀ ∈ Ioo (0 : ℝ) tMax, ∃ upper > 0, ∃ lower > 0, ∃ βMin > 0,
      ∀ {η quota δ errClear errRoute : ℝ}, 0 < η → 0 < quota → 0 < δ → 0 < errClear → 0 < errRoute →
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (density i),
        let b := scaledBox (hρ i) box
        let T := densityDilationTemperature (hρ i) (temp i)
        let β := scaledInverseTemperature (density i) (temp i)
        let v := v.densityDilation (hρ i)
        let u := v.scatteringLength
        let clearance := u ^ (1 / 16 : ℝ)
        ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
          let N := mesh.siteCount
          let r := torusMeshWidth b.side N
          let k := ⌊t₀ * r ^ 2 / β⌋₊
          let cap := ⌊r ^ 10⌋₊
          let α := η / (halfPieces k : ℝ)
          let c := η * βMin / (3 * t₀)
          let γ := (t₀ ^ 2 / 4) ^ 3
          let M := max upper 2 / r ^ 3
          let B := 4 * Real.pi * clearance ^ 3
          let G := max 1 (2 / lower)
          let q := max (2 / (quota * c)) (2 / (δ * (γ * c))) / nominal
          let κ := 56 * M * B + q * (2 * G - 1)
          let w := t₀ ^ (1 / 4 : ℝ)
          0 < nominal ∧ nominal ≤ r ∧ βMin ≤ β ∧ β ≤ t₀ * r ^ 2 ∧
          0 < γ ∧ 0 ≤ clearance ∧ clearance < r / 4 ∧
          M * (((cap + 1 : ℕ) : ℝ) * B) ≤ 1 / 8 ∧
          ((2 * (4 * cap + cap) : ℕ) : ℝ) * B < (r / 2) ^ 3 ∧
          κ * (379 * (base : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (base : ℝ)))⁻¹ ∧
          Real.sqrt (Real.exp ((54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) *
            (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1) ≤ errRoute ∧
          WarmTransportHeldMarginOverlapAt b T k v r u cap N upper lower ∧
          WarmTransportHeldRouteLowerBound b T k v r u cap cap N lower ∧
          (∃ n > 0, (t₀ ^ 2 * r / 4) ^ 3 ≤ torusTerminalCubeWidth b.side N n w ^ 3 ∧
              2 * torusTerminalCubeWidth b.side N n w ≤ t₀ ^ 2 * r) ∧
          ∀ {n : ℕ}, 0 < n → (t₀ ^ 2 * r / 4) ^ 3 ≤ torusTerminalCubeWidth b.side N n w ^ 3 →
            ∀ (site : Child N) (j : Fin 3 → Fin n),
              let U := torusTerminalCube b.side site w j
              let d := α * (volume : Measure (Torus b.side)).real U
              γ * r ^ 3 ≤ (volume : Measure (Torus b.side)).real U ∧
              0 < d ∧ (cap : ℝ) * (M * (((2 * cap : ℕ) : ℝ) * B)) / d ≤ errClear := by
  have hb₀ : 0 < base := by omega
  have hb₁ : 1 < base := by omega
  obtain ⟨upperTime, hUpTime, hUpper⟩ := exists_eventually_roundedWarmHeldSiteEnvelope v density temp hρ hρ₀
    hθ hWarm hb₁ (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨lowerTime, hLoTime, hLower⟩ := exists_eventually_roundedWarmHeldRouteLower v density temp hρ hρ₀
    hθ hWarm hb₁
  let trim := (1 / 8 : ℝ) ^ 4
  refine ⟨min upperTime (min lowerTime trim), lt_min hUpTime (lt_min hLoTime (by positivity)), ?_⟩
  intro t₀ ht
  obtain ⟨up, lo, hTrim⟩ := by simpa only [lt_min_iff] using ht.2
  obtain ⟨upper, hUpper₀, hUp⟩ := hUpper t₀ ⟨ht.1, up⟩
  obtain ⟨lower, hLower₀, hLo⟩ := hLower t₀ ⟨ht.1, lo⟩
  let β₀ := (4 * Real.pi) / (idealTemperature 1 * θ)
  let βMin := β₀ / 2
  let βMax := 2 * β₀
  have hβ₀ : 0 < β₀ := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβMin : 0 < βMin := half_pos hβ₀
  have hβLo : βMin < β₀ := by dsimp [βMin]; linarith only [hβ₀]
  have hβHi : β₀ < βMax := by dsimp [βMax]; linarith only [hβ₀]
  have hβLim := (tendsto_inverseTemperatures_of_reducedTemperature density temp hρ hθ hWarm).2
  refine ⟨upper, hUpper₀, lower, hLower₀, βMin, hβMin, ?_⟩
  intro η quota δ errClear errRoute hη hQuota hδ hErrClear hErrRoute
  have ht₀ := ht.1
  let c := η * βMin / (3 * t₀)
  let γ := (t₀ ^ 2 / 4) ^ 3
  let atom := max (2 / (quota * c)) (2 / (δ * (γ * c)))
  let w := t₀ ^ (1 / 4 : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hw₀ : 0 ≤ w := Real.rpow_nonneg ht₀.le _
  have hOne : t₀ ≤ 1 := hTrim.le.trans (by norm_num [trim])
  have hwSmall : w < 1 / 8 := by
    have h := Real.rpow_lt_rpow ht₀.le hTrim (by norm_num : 0 < (1 / 4 : ℝ))
    dsimp only [trim] at h
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h
    norm_num at h
    exact h
  have hw : w < 1 / 2 := hwSmall.trans (by norm_num)
  have hCollision := eventually_roundedWarmCommonSecondMomentBudgets v density hρ hρ₀ (by omega : 4 ≤ base)
    hContract (upper := upper) hLower₀ (show 0 ≤ atom by dsimp [atom]; positivity) (pow_pos hErrRoute 2)
  have hClear := eventually_roundedWarmHeldClearanceCost v density hρ hρ₀ hb₀ (upper := upper) hc hγ hErrClear
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (βMax / t₀), hUp, hLo, hCollision, hClear]
    with nominal hNom hNomLarge hUp hLo hCollision hClear
  have hNom₀ : 0 < nominal := one_pos.trans_le hNom
  filter_upwards [hβLim.eventually_const_lt hβLo, hβLim.eventually_lt_const hβHi, hUp, hLo, hCollision, hClear]
    with i hβMinI hβMaxI hUp hLo hCollision hClear
  filter_upwards [hUp, hLo, hCollision, hClear] with box hUp hLo hCollision hClear
  intro b T β v' u clearance L mesh N r k cap α c' γ' M B G q κ w'
  have hN := mesh.siteCount_pos hb₀
  have hr : nominal ≤ r := by
    dsimp only [r, N]
    rw [mesh.torusMeshWidth_siteCount hb₀]
    exact mesh.fineSide_mem.1
  have hr₀ := hNom₀.trans_le hr
  have hTime : β ≤ t₀ * r ^ 2 := by
    have hβN : βMax ≤ t₀ * nominal := by simpa only [mul_comm nominal t₀] using (div_le_iff₀ ht₀).mp hNomLarge
    have hr₂ : nominal ≤ r ^ 2 := hr.trans (by
      nlinarith only [mul_nonneg hr₀.le (sub_nonneg.mpr (hNom.trans hr))])
    exact hβMaxI.le.trans (hβN.trans (mul_le_mul_of_nonneg_left hr₂ ht₀.le))
  have hScale : c * r ≤ α * r ^ 3 := deletionMarkingScale_wholePeriod hη hβMin hβMinI.le ht₀ hr₀ hTime
  have hα₀ : 0 < α := div_pos hη (by unfold halfPieces; positivity)
  obtain ⟨_, _, hs₀, hs, hBudget, hEdge, hSmall, hExp⟩ := hCollision L mesh
  have hsr : clearance ≤ r := hs.le.trans (by linarith only [hr₀])
  have hEdge' : ((2 * (4 * cap + cap) : ℕ) : ℝ) * B ≤ r ^ 3 / 2 := hEdge.le.trans
    (by nlinarith only [pow_nonneg hr₀.le 3])
  have hData := warmTransportHeldMarginOverlapAt_of_envelopes (r := r) (N := N) rfl
    (Interaction.scatteringLength_pos v').le (hUp L mesh) (hLo L mesh) hEdge'
  have hDecay : Real.sqrt (Real.exp ((54 * (10233 * (base : ℝ)) /
      (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) * (κ * (379 * (base : ℝ) * 61 ^ 3))) - 1) ≤ errRoute :=
    (Real.sqrt_le_left hErrRoute.le).mpr hExp
  have hFit : t₀ ^ 2 * r / 2 ≤ r * (1 - 2 * w) := by
    have htSq : t₀ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht₀.le hOne 2
    have h : t₀ ^ 2 / 2 ≤ 1 - 2 * w := by linarith only [htSq, hwSmall]
    calc
      _ = r * (t₀ ^ 2 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hr₀.le
  obtain ⟨n, hn, hnLo, hnHi⟩ := exists_torusTerminalCubeWidth_between b.side N
    (by positivity : 0 < t₀ ^ 2 * r / 2) hFit
  refine ⟨hNom₀, hr, hβMinI.le, hTime, hγ, hs₀, hs, hBudget, hEdge, hSmall, hDecay, hData,
    hLo L mesh, ?_, ?_⟩
  · refine ⟨n, hn, pow_le_pow_left₀ (by positivity) (by linarith only [hnLo]) 3, ?_⟩
    linarith only [hnHi]
  · intro n' hn' hWidth site j U d
    have hVol : γ * r ^ 3 ≤ (volume : Measure (Torus b.side)).real U :=
      roundedWarmMarginCubeVolume hN hn' ht₀ hr₀ hw₀ hw.le hWidth site j
    have hDenom : ((γ * c) * r) ≤ d := by
      calc
        _ = γ * (c * r) := by ring
        _ ≤ γ * (α * r ^ 3) := mul_le_mul_of_nonneg_left hScale hγ.le
        _ = α * (γ * r ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hVol hα₀.le
    have hd : 0 < d := (by positivity : 0 < (γ * c) * r).trans_le hDenom
    refine ⟨hVol, hd, ?_⟩
    exact (div_le_div_of_nonneg_left (by dsimp [M, B]; positivity) (by positivity) hDenom).trans (hClear L mesh)

end
end BoseEinstein
