import BoseEinstein.ColdNativeUpperSiteAssembly
import BoseEinstein.ColdNativeSparseCutOrdered
import BoseEinstein.ColdNativeBoundedShiftedGraph
import BoseEinstein.ColdNativeBalancedGrowth
import BoseEinstein.SparseTorusReindex
import BoseEinstein.BelowCriticalColdSubperiod

/-! # Sparse pressure supplies the localized upper-test degrees -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped Classical ENNReal Topology

open private coldCutSectorFugacityRatio_removed_eq from BoseEinstein.ColdNativePhysicalPositiveCut

noncomputable section

/-- The fine-site envelope uses the converted physical centers of the
balanced witness, with the same cardinality growth bound. -/
theorem sparseTorusGrowth_subperiodWitnessSites (L : SideLength) {m n N : ℕ}
    (hm : 0 < m) (hMesh : m = n * N) {K ζ : ℝ}
    (V : Finset GoodSiteWitness.Position) (hV : BalancedPeriodicSites n N (4 * K / torusMeshWidth L m) ζ V)
    (hValid : ∀ w ∈ V, ∀ j, w j < m) :
    SparseTorusGrowth L (fun i : subperiodWitnessSites V hValid ↦ torusMeshCenter L i.val)
      (torusMeshWidth L m) K 54 ζ := by
  subst m
  let f : V ↪ Child (n * N) := ⟨fun w j ↦ ⟨w.val j, hValid w.val w.property j⟩, by
    intro w z h
    apply Subtype.ext
    funext j
    exact congrArg (fun i : Child (n * N) ↦ (i j).val) h⟩
  let e₀ : V ≃ ↥V.attach := {
    toFun := fun w ↦ ⟨w, Finset.mem_attach V w⟩
    invFun := Subtype.val
    left_inv := fun _ ↦ rfl
    right_inv := fun w ↦ Subtype.eta _ _ }
  let e : V ≃ subperiodWitnessSites V hValid := e₀.trans (Finset.equivMap f V.attach)
  have h := sparseTorusGrowth_of_balancedPeriodicSites L hm V hV
  have h' := (sparseTorusGrowth_reindex L _ e.symm (torusMeshWidth L (n * N)) K 54 ζ).2 h
  refine (show (fun i : subperiodWitnessSites V hValid ↦ torusMeshCenter L i.val) =
    (fun i : subperiodWitnessSites V hValid ↦ torusMeshCenter L (fun j ↦
      ⟨(e.symm i).val j, hV.2.1 (e.symm i).val (e.symm i).property j⟩)) by
    funext i
    have hEq := congrArg Subtype.val (e.apply_symm_apply i)
    exact congrArg (torusMeshCenter L) hEq.symm) ▸ h'

/-- A uniform per-site budget for either physical interaction follows from
the weighted sparse-cut bound and the localized normal and anti-normal graphs. -/
theorem coldNativeUpperSiteDegreeBounds_of_shiftedCut
    (b : Box) (v : Interaction) (T : Temperature) {m : ℕ} (S : Finset (Child m)) [Nonempty S]
    {s h c K scale R : ℝ} (hs : 0 < s) (hShort : s < T.val⁻¹) (hh : 0 < h)
    (hc : 0 < c) (hK : 0 < K) (hScale : 0 < scale) (hR : 0 < R) (hScaleK : scale ≤ K * R ^ 2)
    (radiusFactor μ : ℝ) (q : ℝ≥0∞) {θ M mass Y : ℝ}
    (hθ : 0 ≤ θ) (hθSmall : θ ≤ 1 / 2) (hM : 0 ≤ M)
    (hCharge : ENNReal.ofReal (Real.exp (s * μ)) * q ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ)
    (hHeat : ∀ x y, freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hBath : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T)
    (hCut : ∀ k ≤ b.particles,
      let B := b.withParticles (b.particles - k)
      let D := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K)))
      let t := 2 * θ * D
      ENNReal.ofReal (canonicalShiftedRemovalActivity b v T μ k) *
        (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum B (sparseTorusEnvelopeReal b.side R
            (fun i : S ↦ torusMeshCenter b.side i.val)) X)) ∂canonicalCutLaw B v T) ≤
          ENNReal.ofReal (Real.exp (2 * Real.exp 1 * t * mass)))
    (hBudget : let D := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K)))
      let A := D * ((S.card : ℝ) * (6 * R) ^ 3)
      θ * M * A + 2 * (θ * M) * (θ * A) + 2 * Real.exp 1 * (2 * θ * D) * mass ≤ (S.card : ℝ) * Y) :
    coldNativeUpperSiteDegreeBounds b v T S s h (radiusFactor * R) c scale q Y := by
  let z (i : S) := torusMeshCenter b.side i.val
  let D := Real.exp (radiusFactor + 1 / (4 * ((c / 2) / K)))
  let E := 2 * Real.exp 1 * (2 * θ * D) * mass
  let ψ := coldCoverGaussianProfile b.side z (radiusFactor * R) c scale
  have hCut' (j : ℕ) (hj : j ≤ b.particles) :
      let B := b.withParticles j
      ENNReal.ofReal (coldCutSectorFugacityRatio b v T μ j) *
        (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * θ * D) * cutFieldSum B
            (sparseTorusEnvelopeReal b.side R z) X)) ∂canonicalCutLaw B v T) ≤ ENNReal.ofReal (Real.exp E) := by
    have hk := Nat.sub_le b.particles j
    have h := hCut (b.particles - j) hk
    dsimp only at h
    rw [Nat.sub_sub_self hj, ← coldCutSectorFugacityRatio_removed_eq b v T μ hk, Nat.sub_sub_self hj] at h
    exact h
  intro j hj
  have hGeometric : canonicalColdCloseKernelCoefficient b v T s h ψ q j ≤
      ((2 : ℝ≥0∞)⁻¹) ^ j * ENNReal.ofReal (Real.exp (θ * M * (D * ((S.card : ℝ) * (6 * R) ^ 3)) +
        2 * (θ * M) * (θ * (D * ((S.card : ℝ) * (6 * R) ^ 3))) + E)) := by
    cases v with
    | hardSphere a =>
      simpa only [Fintype.card_coe] using canonicalColdCloseKernelCoefficient_le_shifted_sparseCover b a T z
        hs hShort hh hc hK hScale hR hScaleK radiusFactor μ q hθ hθSmall hM hCharge hHeat hZ hBath hCut' j hj
    | bounded w =>
      simpa only [Fintype.card_coe] using canonicalBoundedColdCloseKernelCoefficient_le_shifted_sparseCover b w T z
        hs hShort hh hc hK hScale hR hScaleK radiusFactor μ q hθ hθSmall hM hCharge hHeat hCut' j hj
  exact hGeometric.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hBudget)))

private theorem coldNativeUpperDegreeCharge {θ s μ Q : ℝ} (hs : 0 ≤ s)
    (hμ : μ ≤ 1) (hsQ : s ≤ Q) {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hSmall : Real.exp Q * q.toReal ≤ θ / 2) :
    ENNReal.ofReal (Real.exp (s * μ)) * q ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal θ := by
  have hE : Real.exp (s * μ) ≤ Real.exp Q := Real.exp_le_exp.mpr
    ((mul_le_of_le_one_right hs hμ).trans hsQ)
  calc
    _ ≤ ENNReal.ofReal (Real.exp Q) * q := mul_le_mul' (ENNReal.ofReal_le_ofReal hE) le_rfl
    _ = ENNReal.ofReal (Real.exp Q * q.toReal) := by
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal hq]
    _ ≤ ENNReal.ofReal (θ / 2) := ENNReal.ofReal_le_ofReal hSmall
    _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 2500000 in
/-- A single uniform sparse-cut activity bound handles all three upper tests.
The degree and cap choices are independent of the dilute scale and box. -/
theorem exists_eventually_canonicalSubperiodJointSiteBounds_of_shiftedCuts
    {t tmin Rmax cut massDensity : ℝ} (ht : 0 < t) (htmin : 0 < tmin)
    (hRmax : 2 ≤ Rmax) (hCut : 0 < cut) (hMass : 0 ≤ massDensity)
    {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) :
    ∃ cap : ℕ, ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (b : Box) (v : Interaction) (T : Temperature) (μ : ℝ),
      μ ≤ 1 → 1 ≤ b.side.val → max 16 (32 * (t + t)) ≤ b.side.val ^ 2 →
      0 < interactionPartitionFunction b v T →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T) →
      (2 : ℝ) < T.val⁻¹ / 2 → t + t < T.val⁻¹ / 2 →
      ∀ {l r : ℝ}, 0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 → tmin ≤ r → r ≤ t + t →
      ∀ {m n L : ℕ}, 0 < m → m = n * L → 2 ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ Rmax →
      ∀ (period ζ quota : ℝ) (anchorCap visitorCap : ℕ), cap ≤ anchorCap → cap ≤ visitorCap →
      (∀ (V : Finset GoodSiteWitness.Position) (_hV : BalancedPeriodicSites n L period ζ V)
        (hValid : ∀ w ∈ V, ∀ j, w j < m),
        let S := subperiodWitnessSites V hValid
        let R := torusMeshWidth b.side m
        ∀ k ≤ b.particles, ∀ charge ∈ Icc (0 : ℝ) cut,
          ENNReal.ofReal (canonicalShiftedRemovalActivity b v T μ k) *
            (∫⁻ X, ENNReal.ofReal (Real.exp (charge * cutFieldSum (b.withParticles (b.particles - k))
              (sparseTorusEnvelopeReal b.side R (fun i : S ↦ torusMeshCenter b.side i.val)) X))
              ∂canonicalCutLaw (b.withParticles (b.particles - k)) v T) ≤
                ENNReal.ofReal (Real.exp (2 * Real.exp 1 * charge * (massDensity * ((S.card : ℝ) * R ^ 3))))) →
      (∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L period ζ V →
        canonicalSubperiodLiftedMeasure b v T l hr {x | ∀ w ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r (torusMeshWidth b.side m) u (u ^ (1 / 16 : ℝ))
            anchorCap visitorCap quota) x w} ≤ p ^ V.card) →
      CanonicalSubperiodJointSiteBounds b r (torusMeshWidth b.side m) u (u ^ (1 / 16 : ℝ))
        anchorCap visitorCap (m := m) (canonicalSubperiodLiftedMeasure b v T l hr) n L period ζ quota p := by
  obtain ⟨cV, cI, cC, CV, CC, qI, hcV, hcI, hcC, hCV, hCC, hqI, hqILimit, hSites⟩ :=
    exists_eventually_canonicalSubperiodJointSiteBounds_of_upperDegrees ht htmin 1 1 1 hp hp₁
  obtain ⟨H, hH, hGaussian⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let d := t + t
  have hd : 0 < d := add_pos ht ht
  let K := max 1 (max d 8)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let DV := Real.exp (201 + 1 / (4 * ((cV / 2) / K)))
  let DI := Real.exp (201 + 1 / (4 * ((cI / 2) / K)))
  let DC := Real.exp (202 + 1 / (4 * ((((2 * cC) / 2) / K))))
  let D := max DV (max DI DC)
  have hD : 0 < D := (Real.exp_pos _).trans_le (le_max_left DV _)
  let G (h : ℝ) := H / Real.sqrt (h + h) ^ 3
  let M := G (4 * d) + G (16 * d) + G 8
  have hG (h : ℝ) : 0 ≤ G h := div_nonneg hH (by positivity)
  have hM : 0 ≤ M := add_nonneg (add_nonneg (hG _) (hG _)) (hG _)
  let J := 2 * M * D * (6 * Rmax) ^ 3 + 2 * Real.exp 1 * (2 * D) * massDensity * Rmax ^ 3
  have hMax : 0 ≤ Rmax := (by norm_num : (0 : ℝ) ≤ 2).trans hRmax
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let θ := min (1 / 2 : ℝ) (min (cut / (2 * D)) (1 / (1 + J)))
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min (div_pos hCut (by positivity)) (by positivity))
  have hθHalf : θ ≤ 1 / 2 := min_le_left _ _
  have hθCut : 2 * θ * D ≤ cut := by
    have h := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _)
      : θ ≤ cut / (2 * D))
    linarith only [h, show θ * (2 * D) = 2 * θ * D by ring]
  have hθJ : θ * J ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 1 + J by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _)
      : θ ≤ 1 / (1 + J))
    nlinarith only [h, hθ]
  let Q := max 2 d
  let HCV := Real.exp Q * CV.toReal
  have hHCV : 0 ≤ HCV := mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg
  let η := min 1 (θ / (2 * (1 + HCV)))
  have hη : 0 < η := lt_min one_pos (div_pos hθ (by positivity))
  have hηOne : η ≤ 1 := min_le_left _ _
  have hηSmall : Real.exp Q * (ENNReal.ofReal η * CV).toReal ≤ θ / 2 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le]
    have h := (le_div_iff₀ (show 0 < 2 * (1 + HCV) by positivity)).mp (min_le_right _ _ : η ≤ _)
    calc
      _ = η * HCV := by dsimp only [HCV]; ring
      _ ≤ θ / 2 := by nlinarith only [h, hη]
  obtain ⟨cap, hSites⟩ := hSites hη hηOne
  let qC (u : ℝ) := ENNReal.ofReal (u ^ (1 / 200 : ℝ)) * CC
  have hqC (u : ℝ) : qC u ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCC
  have hqCLimit : Tendsto (fun u ↦ (qC u).toReal) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 200 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    rw [Real.zero_rpow (by norm_num : (1 / 200 : ℝ) ≠ 0)] at h
    refine (by simpa only [zero_mul] using h.mul_const CC.toReal : Tendsto
      (fun u : ℝ ↦ u ^ (1 / 200 : ℝ) * CC.toReal) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu
    simp only [qC, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (mem_Ioi.mp hu).le _)]
  have hSmall (q : ℝ → ℝ≥0∞) (hq : Tendsto (fun u ↦ (q u).toReal) (𝓝[>] 0) (𝓝 0)) :
      ∀ᶠ u : ℝ in 𝓝[>] 0, Real.exp Q * (q u).toReal < θ / 2 := by
    have h := hq.const_mul (Real.exp Q)
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 _ (by positivity)
  refine ⟨cap, ?_⟩
  filter_upwards [hSites, hSmall qI hqILimit, hSmall qC hqCLimit] with u huSites huI huC
  intro b v T μ hμ hSide hHeatSide hZ hBath hShortC hShortVI l r hl hr hClock hLo hHi m n L hm hMesh hR hRmax'
    period ζ quota anchorCap visitorCap hAnchor hVisitor hCutLaw hShortage
  let R := torusMeshWidth b.side m
  have hR₀ : 0 < R := (by norm_num : (0 : ℝ) < 2).trans_le hR
  have hSideVI : 8 * d ≤ b.side.val ^ 2 := by
    have h := (le_max_right (16 : ℝ) (32 * d)).trans hHeatSide
    linarith only [h, hd]
  have hβ (s : ℝ) (hs : s < T.val⁻¹ / 2) : s < T.val⁻¹ :=
    hs.trans (half_lt_self (inv_pos.mpr T.property))
  have hHeat (h : ℝ) (hh : 0 < h) (hHS : h + h ≤ b.side.val ^ 2) (hGM : G h ≤ M) (x y : Torus b.side) :
      freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M := by
    refine (hGaussian b.side (add_pos hh hh) hHS x y).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (mul_le_of_le_one_right (hG h) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans hGM
  have hScaleK (s : ℝ) (hs : s ≤ K) : s ≤ K * R ^ 2 := hs.trans
    (le_mul_of_one_le_right hK.le (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hR)))
  refine huSites b v T hSide hSideVI hZ hShortC hShortVI hl hr hClock hLo hHi hm hMesh hR
    period ζ quota anchorCap visitorCap hAnchor hVisitor ?_ hShortage
  intro V hV hValid S hS
  let : Nonempty S := hS
  have hShift (D' : ℝ) (hD'₀ : 0 ≤ D') (hD' : D' ≤ D) (k : ℕ) (hk : k ≤ b.particles) :=
    hCutLaw V hV hValid k hk (2 * θ * D') ⟨by positivity,
      (mul_le_mul_of_nonneg_left hD' (by positivity : 0 ≤ 2 * θ)).trans hθCut⟩
  have hBudget (D' : ℝ) (hD'₀ : 0 ≤ D') (hD' : D' ≤ D) :
      let A := D' * ((S.card : ℝ) * (6 * R) ^ 3)
      θ * M * A + 2 * (θ * M) * (θ * A) +
        2 * Real.exp 1 * (2 * θ * D') * (massDensity * ((S.card : ℝ) * R ^ 3)) ≤ (S.card : ℝ) * 1 := by
    intro A
    have hPow : R ^ 3 ≤ Rmax ^ 3 := pow_le_pow_left₀ hR₀.le hRmax' _
    have hPow' : (6 * R) ^ 3 ≤ (6 * Rmax) ^ 3 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hRmax' (by norm_num)) _
    have hA : A ≤ (S.card : ℝ) * (D * (6 * Rmax) ^ 3) := by
      dsimp only [A]
      rw [show (S.card : ℝ) * (D * (6 * Rmax) ^ 3) = D * ((S.card : ℝ) * (6 * Rmax) ^ 3) by ring]
      exact mul_le_mul hD' (mul_le_mul_of_nonneg_left hPow' (by positivity)) (by positivity) hD.le
    have hRing : θ * M * A + 2 * (θ * M) * (θ * A) ≤ 2 * (θ * M * A) := by
      nlinarith only [mul_le_mul_of_nonneg_right hθHalf (show 0 ≤ 2 * (θ * M * A) by dsimp only [A]; positivity)]
    have hPress : 2 * Real.exp 1 * (2 * θ * D') * (massDensity * ((S.card : ℝ) * R ^ 3)) ≤
        2 * Real.exp 1 * (2 * θ * D) * (massDensity * ((S.card : ℝ) * Rmax ^ 3)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD' (by positivity)) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow (by positivity)) hMass) (by positivity) (by positivity)
    calc
      _ ≤ 2 * (θ * M * ((S.card : ℝ) * (D * (6 * Rmax) ^ 3))) +
          2 * Real.exp 1 * (2 * θ * D) * (massDensity * ((S.card : ℝ) * Rmax ^ 3)) :=
        add_le_add (hRing.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (by positivity)) (by norm_num))) hPress
      _ = (S.card : ℝ) * (θ * J) := by dsimp only [J]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hθJ (by positivity)
  have hV : DV ≤ D := le_max_left _ _
  have hI : DI ≤ D := (le_max_left DI DC).trans (le_max_right DV _)
  have hC : DC ≤ D := (le_max_right DI DC).trans (le_max_right DV _)
  have hdK : d ≤ K := (le_max_left d (8 : ℝ)).trans (le_max_right 1 _)
  have h8K : (8 : ℝ) ≤ K := (le_max_right d (8 : ℝ)).trans (le_max_right 1 _)
  have h32 : 32 * d ≤ b.side.val ^ 2 := (le_max_right (16 : ℝ) _).trans hHeatSide
  have h16 : (16 : ℝ) ≤ b.side.val ^ 2 := (le_max_left (16 : ℝ) _).trans hHeatSide
  have hGV : G (4 * d) ≤ M := by dsimp only [M]; linarith only [hG (16 * d), hG 8]
  have hGI : G (16 * d) ≤ M := by dsimp only [M]; linarith only [hG (4 * d), hG 8]
  have hGC : G 8 ≤ M := by dsimp only [M]; linarith only [hG (4 * d), hG (16 * d)]
  exact ⟨coldNativeUpperSiteDegreeBounds_of_shiftedCut b v T S hd (hβ d hShortVI) (by positivity) hcV hK hd
      hR₀ (hScaleK d hdK) 201 μ (ENNReal.ofReal η * CV) hθ.le hθHalf hM
      (coldNativeUpperDegreeCharge hd.le hμ (le_max_right _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCV) hηSmall)
      (hHeat (4 * d) (by positivity) (by linarith only [h32, hd]) hGV) hZ hBath
      (hShift DV (Real.exp_nonneg _) hV) (hBudget DV (Real.exp_nonneg _) hV),
    coldNativeUpperSiteDegreeBounds_of_shiftedCut b v T S hd (hβ d hShortVI) (by positivity) hcI hK hd
      hR₀ (hScaleK d hdK) 201 μ (qI u) hθ.le hθHalf hM
      (coldNativeUpperDegreeCharge hd.le hμ (le_max_right _ _) (hqI u) huI.le)
      (hHeat (16 * d) (by positivity) (by linarith only [h32]) hGI) hZ hBath
      (hShift DI (Real.exp_nonneg _) hI) (hBudget DI (Real.exp_nonneg _) hI),
    coldNativeUpperSiteDegreeBounds_of_shiftedCut b v T S (by norm_num : (0 : ℝ) < 2) (hβ 2 hShortC)
      (by norm_num) (by positivity : 0 < 2 * cC) hK (by norm_num) hR₀ (hScaleK 8 h8K) 202 μ (qC u)
      hθ.le hθHalf hM (coldNativeUpperDegreeCharge (by norm_num) hμ (le_max_left _ _) (hqC u) huC.le)
      (hHeat 8 (by norm_num) (by simpa only [show (8 : ℝ) + 8 = 16 by norm_num] using h16) hGC) hZ hBath
      (hShift DC (Real.exp_nonneg _) hC) (hBudget DC (Real.exp_nonneg _) hC)⟩

/-- Enlarged attractive pressure on the actual fine-site witness envelope. -/
def coldNativeUpperSparsePressureBound (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (S : Finset (Child m)) (gain μ massDensity : ℝ) : Prop :=
  let R := torusMeshWidth b.side m
  let Rwide := (Real.pi / 2) * R
  let z (i : S) := torusMeshCenter b.side i.val
  T.val * Real.log (staticFieldMaxSectorRatio b v T
    (fun x ↦ (gain / Rwide ^ 2) * sparseTorusEnvelopeReal b.side Rwide z x) 1 μ) ≤
      gain / Rwide ^ 2 * (massDensity * ((S.card : ℝ) * R ^ 3))

set_option maxHeartbeats 2500000 in
/-- In the ordered cold limit, only the enlarged sparse pressure and the
physical shortage tail are needed for the joint test on the rounded mesh. -/
theorem exists_eventually_coldNativeJointSiteBounds_of_sparsePressure
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain massDensity t₀ : ℝ}
    (hGain : 0 < gain) (hMass : 0 ≤ massDensity) (ht₀ : 0 < t₀)
    {p : ℝ≥0∞} (hp : 0 < p) (hp₁ : p ≤ 1) (coarseMultiplier : ℝ := 4) :
    ∃ cap : ℝ → ℕ, ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let f := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      let μ := 108 / rescaledKineticCoefficient * f.scatteringLength
      ∀ mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val,
        let m := mesh.siteCount
        let R := torusMeshWidth b.side m
        let r := t₀ * R ^ 2
        let l := τ.val⁻¹ / 2 - r
        let u := f.scatteringLength
        let n := base ^ mesh.coarseLevel
        let L := base ^ mesh.fineLevel
        let period := 4 * K / R
        ∀ (hr : 0 < r) (quota : ℝ) (anchorCap visitorCap : ℕ), cap nominal ≤ anchorCap → cap nominal ≤ visitorCap →
        (∀ (V : Finset GoodSiteWitness.Position) (_hV : BalancedPeriodicSites n L period ζ V)
          (hValid : ∀ w ∈ V, ∀ j, w j < m),
          coldNativeUpperSparsePressureBound b f τ (subperiodWitnessSites V hValid) gain μ massDensity) →
        (∀ V : Finset GoodSiteWitness.Position, BalancedPeriodicSites n L period ζ V →
          canonicalSubperiodLiftedMeasure b f τ l hr {x | ∀ w ∈ V, subperiodFineSiteTest (m := m)
            (canonicalSubperiodSiteShortageFailure b r R u (u ^ (1 / 16 : ℝ)) anchorCap visitorCap quota) x w} ≤
              p ^ V.card) →
        CanonicalSubperiodJointSiteBounds b r R u (u ^ (1 / 16 : ℝ)) anchorCap visitorCap (m := m)
          (canonicalSubperiodLiftedMeasure b f τ l hr) n L period ζ quota p := by
  obtain ⟨cut, hCut, hCutLaw⟩ := exists_eventually_canonicalColdSparseCut_of_pressure v ρ T hρ hρ₀ hCold
    (A := 54) (by norm_num) ζ hGain
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let u (i : ℕ) := (v.densityDilation (hρ i)).scatteringLength
  let K (i : ℕ) := densityDilationHealingLength v (hρ i)
  let μ (i : ℕ) := 108 / rescaledKineticCoefficient * u i
  let Rmax (nominal : ℝ) := (base : ℝ) * nominal
  let t (nominal : ℝ) := t₀ * (Rmax nominal) ^ 2 / 2
  let tmin (nominal : ℝ) := t₀ * nominal ^ 2
  have hWidth (nominal : ℝ) (h : 2 ≤ nominal) : 2 ≤ Rmax nominal :=
    h.trans (le_mul_of_one_le_left (by linarith only [h]) (by exact_mod_cast hBase))
  have hT (nominal : ℝ) (h : 2 ≤ nominal) : 0 < t nominal := by
    dsimp only [t]
    positivity [(show 0 < Rmax nominal by linarith only [hWidth nominal h])]
  have hTmin (nominal : ℝ) (h : 2 ≤ nominal) : 0 < tmin nominal := by
    dsimp only [tmin]
    positivity [(show 0 < nominal by linarith only [h])]
  let caps (nominal : ℝ) (h : 2 ≤ nominal) :=
    exists_eventually_canonicalSubperiodJointSiteBounds_of_shiftedCuts (hT nominal h) (hTmin nominal h)
      (hWidth nominal h) hCut hMass hp hp₁
  let cap (nominal : ℝ) := if h : 2 ≤ nominal then Classical.choose (caps nominal h) else 0
  refine ⟨cap, ?_⟩
  have hu₀ : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have hu : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu₀, Eventually.of_forall fun i ↦ (v.densityDilation (hρ i)).scatteringLength_pos⟩
  have hμ₀ : Tendsto μ atTop (𝓝 0) := by
    simpa only [μ, mul_zero] using hu₀.const_mul (108 / rescaledKineticCoefficient)
  have hβ := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPartition := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ le_rfl zero_lt_one hCold
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with nominal hNominal
  have hCaps := Classical.choose_spec (caps nominal hNominal)
  let d := t nominal + t nominal
  have hd : 0 < d := add_pos (hT nominal hNominal) (hT nominal hNominal)
  have hdEq : d = t₀ * Rmax nominal ^ 2 := by dsimp only [d, t]; ring
  have hRmax₀ : 0 ≤ Rmax nominal := (by norm_num : (0 : ℝ) ≤ 2).trans (hWidth nominal hNominal)
  filter_upwards [hCutLaw, hPartition, hu.eventually hCaps, hμ₀.eventually_lt_const zero_lt_one,
    hβ.eventually_gt_atTop (max (max 4 (2 * d)) (Rmax nominal ^ 2)),
    hK.eventually_ge_atTop ((Real.pi / 2) * Rmax nominal)] with i hiCut hiPart hiSites hiμ hiβ hiK
  let sMin := max 1 (Real.sqrt (max 16 (32 * d)))
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiCut, hiPart, hSide.eventually_gt_atTop (max (4 * K i) sMin)] with box hbCut hbPart hbSide
  intro b f T' K' μ' mesh m R r l u' n L period hr quota anchorCap visitorCap hAnchor hVisitor hPressure hShortage
  have hCapId : cap nominal = Classical.choose (caps nominal hNominal) := dite_eq_left hNominal
  rw [hCapId] at hAnchor hVisitor
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hMesh : m = n * L := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hRound : R ∈ Ico nominal (Rmax nominal) := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal (Rmax nominal)
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hR : 2 ≤ R := hNominal.trans hRound.1
  have hR₀ : 0 < R := (by norm_num : (0 : ℝ) < 2).trans_le hR
  have hLo : tmin nominal ≤ r := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [hNominal]) hRound.1 2) ht₀.le
  have hHi : r ≤ d := by
    rw [hdEq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀.le hRound.2.le 2) ht₀.le
  have hβC : (2 : ℝ) < T'.val⁻¹ / 2 := by
    have h := ((le_max_left (4 : ℝ) (2 * d)).trans (le_max_left _ (Rmax nominal ^ 2))).trans_lt hiβ
    change 2 < (τ i).val⁻¹ / 2
    linarith only [h]
  have hβVI : d < T'.val⁻¹ / 2 := by
    have h := ((le_max_right (4 : ℝ) (2 * d)).trans (le_max_left _ (Rmax nominal ^ 2))).trans_lt hiβ
    change d < (τ i).val⁻¹ / 2
    linarith only [h]
  have hColdR : R ^ 2 ≤ T'.val⁻¹ := (pow_le_pow_left₀ hR₀.le hRound.2.le 2).trans
    ((le_max_right _ (Rmax nominal ^ 2)).trans hiβ.le)
  have hl : 0 < l := sub_pos.mpr (hHi.trans_lt hβVI)
  have hZ : 0 < interactionPartitionFunction b f T' := (hbPart 0 (Nat.zero_le _)).2.1
  have hBath (j : ℕ) (hj : j ≤ b.particles) : 0 < interactionPartitionFunction (b.withParticles j) f T' := by
    have h := (hbPart (b.particles - j) (Nat.sub_le _ _)).1
    rwa [Nat.sub_sub_self hj] at h
  have hSide₁ : 1 ≤ b.side.val := ((le_max_left (1 : ℝ) _).trans (le_max_right (4 * K i) sMin)).trans hbSide.le
  have hHeatSide : max 16 (32 * d) ≤ b.side.val ^ 2 := by
    have hSq : 0 ≤ max (16 : ℝ) (32 * d) := (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left _ _)
    rw [← Real.sq_sqrt hSq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right (1 : ℝ) _).trans
      ((le_max_right (4 * K i) sMin).trans hbSide.le)) 2
  refine hiSites b f T' μ' hiμ.le hSide₁ hHeatSide hZ hBath hβC hβVI hl hr (sub_add_cancel _ _) hLo hHi
    hm hMesh hR hRound.2.le period ζ quota anchorCap visitorCap hAnchor hVisitor ?_ hShortage
  intro V hV hValid S R' k hk charge hCharge
  let z (j : S) := torusMeshCenter b.side j.val
  have hS : 0 < Fintype.card S := by rw [Fintype.card_coe, card_subperiodWitnessSites]; exact Finset.card_pos.mpr hV.1
  let e := (Fintype.equivFin S).symm
  have hGrowth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
  have hGrowthFin := (sparseTorusGrowth_reindex b.side z e R K' 54 ζ).2 hGrowth
  have hWide : (Real.pi / 2) * R ≤ K' :=
    (mul_le_mul_of_nonneg_left hRound.2.le (by positivity : 0 ≤ Real.pi / 2)).trans hiK
  have hSideK : 4 * K' < b.side.val := (le_max_left (4 * K i) sMin).trans_lt hbSide
  have hSmall : charge ≤ cut * min 1 (T'.val⁻¹ / R ^ 2) := by
    rw [min_eq_left ((le_div_iff₀ (sq_pos_of_pos hR₀)).mpr (by simpa only [one_mul] using hColdR)), mul_one]
    exact hCharge.2
  have hP := hPressure V hV hValid
  have hPFin : T'.val * Real.log (staticFieldMaxSectorRatio b f T'
      (fun x ↦ (gain / ((Real.pi / 2) * R) ^ 2) * sparseTorusEnvelopeReal b.side ((Real.pi / 2) * R) (z ∘ e) x)
      1 μ') ≤ gain / ((Real.pi / 2) * R) ^ 2 * (massDensity * ((S.card : ℝ) * R ^ 3)) := by
    rw [sparseTorusEnvelopeReal_reindex b.side _ z e]
    exact hP
  have hB := hbCut hS (z ∘ e) hR₀ hWide hSideK hGrowthFin hCharge.1 hSmall hPFin k hk
  rw [sparseTorusEnvelopeReal_reindex b.side R z e] at hB
  exact hB

end
end BoseEinstein
