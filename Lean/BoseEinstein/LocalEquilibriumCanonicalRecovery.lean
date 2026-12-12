import BoseEinstein.SharpFreeEnergyDensityInterpolationCanonical

/-!
# Recovery of sharp canonical equilibrium in finite volume

The thermodynamic free-energy limit controls the finite-volume error at the
actual density, uniformly on compact subsets of the packing interval. The
cutoff can be chosen so that this error is `o(u)` for every admissible box
sequence. The equality case also passes to the successive dilute and
thermodynamic limits by extracting a diagonal from any proposed failure.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- At fixed interaction and temperature, all sufficiently large boxes with
density in a compact interior set approximate the bulk free energy at their
own densities. The error is measured in units of the given dilute scale. -/
theorem exists_side_scaled_canonicalSpecificFreeEnergy_close_to_bulk
    {v : Interaction} {T : Temperature} {u D ε : ℝ} {S : Set ℝ}
    (hPacking : CanonicalPacking v D) (hS : IsCompact S) (hInterior : S ⊆ Ioo 0 D)
    (hε : 0 < ε) :
    ∃ L : ℝ, ∀ B : Box, L ≤ B.side.val → B.density ∈ S →
      |(canonicalSpecificFreeEnergy B v T - canonicalBulkFreeEnergy v T B.density) / u| < ε := by
  by_contra! h
  choose B hSide hMem hBad using h
  obtain ⟨d, hd, φ, hφ, hDensity⟩ :=
    hS.tendsto_subseq (x := fun n : ℕ ↦ (B (n : ℝ)).density) (fun n ↦ hMem (n : ℝ))
  have hSides : Tendsto (fun n ↦ (B (φ n : ℝ)).side.val) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ hSide (φ n : ℝ))
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hBoxes : Tendsto (fun n ↦ B (φ n : ℝ)) atTop (thermodynamic d) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 hSides, tendsto_comap_iff.2 hDensity⟩
  obtain ⟨hSpecific, hDerivative, _⟩ := (canonicalPacking_bulk_limits v T hPacking).2 d (hInterior hd)
  have hBulk := hDerivative.continuousAt.tendsto.comp hDensity
  have hError : Tendsto (fun n ↦
      (canonicalSpecificFreeEnergy (B (φ n : ℝ)) v T -
        canonicalBulkFreeEnergy v T (B (φ n : ℝ)).density) / u) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div, Function.comp_apply] using
      ((hSpecific.comp hBoxes).sub hBulk).div_const u
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hError ε hε).exists
  exact (not_lt_of_ge (hBad (φ n : ℝ))) (by simpa only [Real.dist_eq, sub_zero] using hn)

/-- A shared side cutoff makes the finite-volume-to-bulk error `o(u)` on
every sequence of boxes in a compact interior density set. -/
theorem exists_side_scaled_canonicalSpecificFreeEnergy_sub_bulk_tendsto_zero
    {v : ℕ → Interaction} {T : ℕ → Temperature} {u : ℕ → ℝ} {D : ℝ} {S : Set ℝ}
    (hPacking : ∀ᶠ n in atTop, CanonicalPacking (v n) D) (hS : IsCompact S)
    (hInterior : S ⊆ Ioo 0 D) (K : ℕ → ℝ) :
    ∃ L : ℕ → ℝ, (∀ n, max (K n) (n : ℝ) ≤ L n) ∧
      ∀ B : ℕ → Box, (∀ᶠ n in atTop, L n ≤ (B n).side.val) →
        (∀ᶠ n in atTop, (B n).density ∈ S) →
        Tendsto (fun n ↦ (canonicalSpecificFreeEnergy (B n) (v n) (T n) -
          canonicalBulkFreeEnergy (v n) (T n) (B n).density) / u n) atTop (𝓝 0) := by
  let error (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hError : Tendsto error atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  classical
  let L₀ (n : ℕ) : ℝ := if h : CanonicalPacking (v n) D then
    (exists_side_scaled_canonicalSpecificFreeEnergy_close_to_bulk
      (T := T n) (u := u n) h hS hInterior (show 0 < error n by dsimp [error]; positivity)).choose
    else 0
  refine ⟨fun n ↦ max (max (K n) (n : ℝ)) (L₀ n), fun _ ↦ le_max_left _ _, ?_⟩
  intro B hSide hDensity
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hSide, hDensity, hPacking, (tendsto_order.1 hError).2 ε hε] with n hBn hMem hPack he
  rw [Real.dist_eq, sub_zero]
  have hL₀ : L₀ n ≤ (B n).side.val := (le_max_right _ _).trans hBn
  exact ((exists_side_scaled_canonicalSpecificFreeEnergy_close_to_bulk
    hPack hS hInterior (show 0 < error n by dsimp [error]; positivity)).choose_spec
    (B n) (by simpa only [L₀, dite_eq_left hPack] using hL₀) hMem).trans he

/-- Fixed-offset sharp limits along one center sequence control every
moving density with the same limit. Convexity bounds both the moving value
and its reflection about the center from above, and the midpoint inequality
then gives the lower bound on the moving value. -/
theorem tendsto_scaled_canonicalBulkFreeEnergy_of_fixed_offsets_and_tendsto_density
    {v : ℕ → Interaction} {T : ℕ → Temperature} {u P d x : ℕ → ℝ} {b₀ d₀ η D : ℝ}
    (hη : 0 < η) (hη₀ : η ≤ d₀) (hηD : d₀ + η ≤ D)
    (hu : ∀ᶠ n in atTop, 0 < u n) (hd : Tendsto d atTop (𝓝 d₀)) (hx : Tendsto x atTop (𝓝 d₀))
    (hPacking : ∀ᶠ n in atTop, CanonicalPacking (v n) D)
    (hBulk : ∀ t ∈ Ioo (-η) η, Tendsto
      (fun n ↦ (canonicalBulkFreeEnergy (v n) (T n) (d n + t) + P n) / u n)
      atTop (𝓝 (localScatteringPolynomial b₀ (d₀ + t)))) :
    Tendsto (fun n ↦ (canonicalBulkFreeEnergy (v n) (T n) (x n) + P n) / u n)
      atTop (𝓝 (localScatteringPolynomial b₀ d₀)) := by
  let f (n : ℕ) (s : ℝ) := (canonicalBulkFreeEnergy (v n) (T n) s + P n) / u n
  let J := localScatteringPolynomial b₀ d₀
  have hCont : Continuous (fun t : ℝ ↦ localScatteringPolynomial b₀ (d₀ + t)) := by
    unfold localScatteringPolynomial
    fun_prop
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨a, ha, hNear⟩ := Metric.continuousAt_iff.mp (hCont.continuousAt (x := 0))
    (ε / 8) (by positivity)
  let t := min (η / 2) (a / 2)
  have ht : 0 < t := lt_min (half_pos hη) (half_pos ha)
  have htη : t < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hta : t < a := (min_le_right _ _).trans_lt (half_lt_self ha)
  have hLeft : -t ∈ Ioo (-η) η := ⟨by linarith only [htη], by linarith only [ht, hη]⟩
  have hRight : t ∈ Ioo (-η) η := ⟨by linarith only [ht, hη], htη⟩
  have hSmall (s : ℝ) (hs : s ∈ Ioo (-η) η) (hsa : |s| < a) :
      ∀ᶠ n in atTop, |f n (d n + s) - J| < ε / 4 := by
    have hNear' := hNear (show dist s 0 < a by simpa only [Real.dist_eq, sub_zero] using hsa)
    simp only [Real.dist_eq, add_zero] at hNear'
    filter_upwards [Metric.tendsto_nhds.1 (hBulk s hs) (ε / 8) (by positivity)] with n hn
    rw [Real.dist_eq] at hn
    exact (abs_sub_le (f n (d n + s)) (localScatteringPolynomial b₀ (d₀ + s)) J).trans_lt
      ((add_lt_add hn hNear').trans_eq (by ring))
  have hCenter := hSmall 0 ⟨neg_neg_of_pos hη, hη⟩ (by simpa only [abs_zero] using ha)
  have hMem (s : ℝ) (hs : s ∈ Ioo (-η) η) : ∀ᶠ n in atTop, d n + s ∈ Ioo 0 D :=
    (hd.add_const s).eventually (Ioo_mem_nhds
      (by linarith only [hη₀, hs.1]) (by linarith only [hηD, hs.2]))
  have hDiff : Tendsto (fun n ↦ x n - d n) atTop (𝓝 0) := by simpa only [sub_self] using hx.sub hd
  filter_upwards [hu, hPacking, hMem (-t) hLeft, hMem t hRight, hCenter,
    hSmall (-t) hLeft (by rwa [abs_neg, abs_of_pos ht]), hSmall t hRight (by rwa [abs_of_pos ht]),
    Metric.tendsto_nhds.1 hDiff t ht] with n hun hPack hLo hHi hMid hL hR hClose
  let y := 2 * d n - x n
  rw [Real.dist_eq, sub_zero, abs_lt] at hClose
  have hX : x n ∈ Icc (d n + -t) (d n + t) :=
    ⟨by linarith only [hClose.1], by linarith only [hClose.2]⟩
  have hY : y ∈ Icc (d n + -t) (d n + t) := by
    dsimp only [y]
    exact ⟨by linarith only [hClose.2], by linarith only [hClose.1]⟩
  have hSub : Icc (d n + -t) (d n + t) ⊆ Ioo 0 D :=
    fun _ hz ↦ ⟨hLo.1.trans_le hz.1, hz.2.trans_lt hHi.2⟩
  have hf : ConvexOn ℝ (Ioo 0 D) (f n) := by
    have hConvex := (canonicalPacking_bulk_limits (v n) (T n) hPack).1
    simpa only [f, smul_eq_mul, div_eq_inv_mul, Pi.add_apply] using
      ((hConvex.add_const (P n)).smul (inv_nonneg.mpr hun.le))
  have hUpper {s : ℝ} (hs : s ∈ Icc (d n + -t) (d n + t)) : f n s < J + ε / 4 := by
    refine (hf.le_max_of_mem_Icc hLo hHi hs).trans_lt (max_lt ?_ ?_)
    · linarith only [(abs_lt.mp hL).2]
    · linarith only [(abs_lt.mp hR).2]
  have hAverage := hf.2 (hSub hX) (hSub hY) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [smul_eq_mul, smul_eq_mul, show (1 / 2 : ℝ) * x n + (1 / 2 : ℝ) * y = d n by dsimp [y]; ring,
    smul_eq_mul, smul_eq_mul] at hAverage
  rw [add_zero] at hMid
  change |f n (x n) - J| < ε
  rw [abs_lt]
  constructor
  · linarith only [(abs_lt.mp hMid).1, hAverage, hUpper hY, hε]
  · linarith only [hUpper hX, hε]

/-- Sharp bulk asymptotics along the actual densities give the corresponding
finite-volume asymptotics beyond one side cutoff. The equality hypothesis
then applies to every such sequence of boxes. -/
theorem exists_side_canonical_local_recovery_of_sharp_bulk
    {X : Type*} [TopologicalSpace X] {state : ℕ → Box → X} {ω : X}
    {v : ℕ → Interaction} {T : ℕ → Temperature} {u P K : ℕ → ℝ}
    {b₀ d₀ D : ℝ} {S : Set ℝ}
    (hPacking : ∀ᶠ n in atTop, CanonicalPacking (v n) D) (hS : IsCompact S)
    (hInterior : S ⊆ Ioo 0 D)
    (hBulk : ∀ d : ℕ → ℝ, (∀ᶠ n in atTop, d n ∈ S) → Tendsto d atTop (𝓝 d₀) →
      Tendsto (fun n ↦ (canonicalBulkFreeEnergy (v n) (T n) (d n) + P n) / u n)
        atTop (𝓝 (localScatteringPolynomial b₀ d₀)))
    (hEquality : ∀ B : ℕ → Box, (∀ᶠ n in atTop, K n ≤ (B n).side.val) →
      Tendsto (fun n ↦ (B n).side.val) atTop atTop →
      Tendsto (fun n ↦ (B n).density) atTop (𝓝 d₀) →
      Tendsto (fun n ↦ (canonicalSpecificFreeEnergy (B n) (v n) (T n) + P n) / u n)
        atTop (𝓝 (localScatteringPolynomial b₀ d₀)) →
      Tendsto (fun n ↦ state n (B n)) atTop (𝓝 ω)) :
    ∃ L : ℕ → ℝ, (∀ n, max (K n) (n : ℝ) ≤ L n) ∧
      ∀ B : ℕ → Box, (∀ᶠ n in atTop, L n ≤ (B n).side.val) →
        (∀ᶠ n in atTop, (B n).density ∈ S) →
        Tendsto (fun n ↦ (B n).density) atTop (𝓝 d₀) →
        Tendsto (fun n ↦ (canonicalSpecificFreeEnergy (B n) (v n) (T n) + P n) / u n)
          atTop (𝓝 (localScatteringPolynomial b₀ d₀)) ∧
        Tendsto (fun n ↦ state n (B n)) atTop (𝓝 ω) := by
  obtain ⟨L, hL, hError⟩ := exists_side_scaled_canonicalSpecificFreeEnergy_sub_bulk_tendsto_zero
    (T := T) (u := u) hPacking hS hInterior K
  refine ⟨L, hL, fun B hSide hMem hDensity ↦ ?_⟩
  have hK := hSide.mono fun n hn ↦ ((le_max_left (K n) (n : ℝ)).trans (hL n)).trans hn
  have hLarge : Tendsto (fun n ↦ (B n).side.val) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    filter_upwards [hSide, tendsto_atTop.1 tendsto_natCast_atTop_atTop R] with n hn hRn
    exact hRn.trans (((le_max_right (K n) (n : ℝ)).trans (hL n)).trans hn)
  have hSpecific : Tendsto (fun n ↦ (canonicalSpecificFreeEnergy (B n) (v n) (T n) + P n) / u n)
      atTop (𝓝 (localScatteringPolynomial b₀ d₀)) := by
    have h := (hError B hSide hMem).add (hBulk _ hMem hDensity)
    simpa only [← add_div, ← add_assoc, sub_add_cancel, zero_add] using h
  exact ⟨hSpecific, hEquality B hK hLarge hDensity hSpecific⟩

/-- A sharp bulk limit and the sequential equality case imply local
convergence in the successive dilute and thermodynamic limits. The
equality case is tested on subsequences of the dilute parameters, with
the full density and side limits retained in the bad-box diagonal. -/
theorem eventually_thermodynamic_canonical_local_recovery_of_sharp_bulk
    {X : Type*} [PseudoMetricSpace X] {state : ℕ → Box → X} {ω : X}
    {v : ℕ → Interaction} {T : ℕ → Temperature} {u P d K : ℕ → ℝ}
    {b₀ d₀ D : ℝ} (hd : Tendsto d atTop (𝓝 d₀)) (hd₀ : d₀ ∈ Ioo 0 D)
    (hPacking : ∀ᶠ n in atTop, CanonicalPacking (v n) D)
    (hBulk : Tendsto (fun n ↦ (canonicalBulkFreeEnergy (v n) (T n) (d n) + P n) / u n)
      atTop (𝓝 (localScatteringPolynomial b₀ d₀)))
    (hEquality : ∀ (φ : ℕ → ℕ) (B : ℕ → Box), StrictMono φ →
      (∀ᶠ n in atTop, K (φ n) ≤ (B n).side.val) →
      Tendsto (fun n ↦ (B n).side.val) atTop atTop →
      Tendsto (fun n ↦ (B n).density) atTop (𝓝 d₀) →
      Tendsto (fun n ↦ (canonicalSpecificFreeEnergy (B n) (v (φ n)) (T (φ n)) + P (φ n)) / u (φ n))
        atTop (𝓝 (localScatteringPolynomial b₀ d₀)) →
      Tendsto (fun n ↦ state (φ n) (B n)) atTop (𝓝 ω)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ B in thermodynamic (d n), dist (state n B) ω < ε := by
  intro ε hε
  by_contra h
  have hBad : ∃ᶠ n in atTop, ¬ (∀ᶠ B in thermodynamic (d n), dist (state n B) ω < ε) := by
    simpa only [Filter.Frequently, not_not] using h
  have hMem := hd.eventually (Ioo_mem_nhds hd₀.1 hd₀.2)
  obtain ⟨φ, hφ, hφBad⟩ := extraction_of_frequently_atTop (hBad.and_eventually (hPacking.and hMem))
  let specific (n : ℕ) (B : Box) := (canonicalSpecificFreeEnergy B (v n) (T n) + P n) / u n
  let bulk (n : ℕ) := (canonicalBulkFreeEnergy (v n) (T n) (d n) + P n) / u n
  change Tendsto bulk atTop (𝓝 (localScatteringPolynomial b₀ d₀)) at hBulk
  let error (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hError : Tendsto error atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hChoice (n : ℕ) : ∃ B : Box, ε ≤ dist (state (φ n) B) ω ∧
      max (K (φ n)) (n : ℝ) ≤ B.side.val ∧ dist B.density (d (φ n)) < error n ∧
      dist (specific (φ n) B) (bulk (φ n)) < error n := by
    obtain ⟨hFails, hPack, hD⟩ := hφBad n
    have hOften : ∃ᶠ B in thermodynamic (d (φ n)), ε ≤ dist (state (φ n) B) ω := by
      intro hGood
      exact hFails (hGood.mono fun _ hB ↦ lt_of_not_ge hB)
    have hPos : 0 < error n := by dsimp [error]; positivity
    have hSide := tendsto_atTop.1 (tendsto_side_thermodynamic (d (φ n))) (max (K (φ n)) (n : ℝ))
    have hDensity := Metric.tendsto_nhds.1 (tendsto_density_thermodynamic (d (φ n))) (error n) hPos
    have hThermodynamic := ((canonicalPacking_bulk_limits (v (φ n)) (T (φ n)) hPack).2 (d (φ n)) hD).1
    have hEnergy : Tendsto (specific (φ n)) (thermodynamic (d (φ n))) (𝓝 (bulk (φ n))) :=
      (hThermodynamic.add_const (P (φ n))).div_const (u (φ n))
    exact (hOften.and_eventually (hSide.and
      (hDensity.and (Metric.tendsto_nhds.1 hEnergy (error n) hPos)))).exists
  choose B hViolation hSide hDensity hEnergy using hChoice
  have hSmall {f g : ℕ → ℝ} (hClose : ∀ n, dist (f n) (g n) < error n) :
      Tendsto (fun n ↦ f n - g n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [(tendsto_order.1 hError).2 δ hδ] with n he
    simpa only [Real.dist_eq, sub_zero] using (hClose n).trans he
  have hK : ∀ᶠ n in atTop, K (φ n) ≤ (B n).side.val :=
    Eventually.of_forall fun n ↦ (le_max_left _ _).trans (hSide n)
  have hLarge : Tendsto (fun n ↦ (B n).side.val) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right _ _).trans (hSide n)) tendsto_natCast_atTop_atTop
  have hD : Tendsto (fun n ↦ (B n).density) atTop (𝓝 d₀) := by
    simpa only [sub_add_cancel, zero_add, Function.comp_apply] using
      (hSmall hDensity).add (hd.comp hφ.tendsto_atTop)
  have hA : Tendsto (fun n ↦ specific (φ n) (B n)) atTop (𝓝 (localScatteringPolynomial b₀ d₀)) := by
    simpa only [sub_add_cancel, zero_add, Function.comp_apply] using
      (hSmall hEnergy).add (hBulk.comp hφ.tendsto_atTop)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 (hEquality φ B hφ hK hLarge hD hA) ε hε).exists
  exact (not_lt_of_ge (hViolation n)) hn

/-- The Fock trial upper bounds and the sharp sequential canonical lower
bound supply the bulk expansion and chemical potential. Sharp equality on
dilute subsequences then gives the successive local canonical limit. -/
theorem canonical_local_recovery_and_deriv_of_fockDensityUpperBounds
    {X : Type*} [PseudoMetricSpace X] {state : ℕ → Box → X} {ω : X}
    {v : ℕ → Interaction} {T : ℕ → Temperature} {u b P d K : ℕ → ℝ} {b₀ d₀ η D : ℝ}
    (hη : 0 < η) (hη₀ : η ≤ d₀) (hηD : d₀ + η ≤ D)
    (hu : ∀ᶠ n in atTop, 0 < u n) (hb : Tendsto b atTop (𝓝 b₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hPacking : ∀ᶠ n in atTop, CanonicalPacking (v n) D)
    (hTrial : HasLocalFockDensityUpperBounds atTop v T u b P d η)
    (hLower : ∀ t ∈ Ioo (-η) η, ∀ B : ℕ → Box, (∀ᶠ n in atTop, K n ≤ (B n).side.val) →
      Tendsto (fun n ↦ (B n).side.val) atTop atTop →
      Tendsto (fun n ↦ (B n).density) atTop (𝓝 (d₀ + t)) →
      (∃ C : ℝ, ∀ᶠ n in atTop, (canonicalSpecificFreeEnergy (B n) (v n) (T n) + P n) / u n ≤ C) →
      ∀ x < localScatteringPolynomial b₀ (d₀ + t), ∀ᶠ n in atTop,
        x < (canonicalSpecificFreeEnergy (B n) (v n) (T n) + P n) / u n)
    (hEquality : ∀ (φ : ℕ → ℕ) (B : ℕ → Box), StrictMono φ →
      (∀ᶠ n in atTop, K (φ n) ≤ (B n).side.val) →
      Tendsto (fun n ↦ (B n).side.val) atTop atTop →
      Tendsto (fun n ↦ (B n).density) atTop (𝓝 d₀) →
      Tendsto (fun n ↦ (canonicalSpecificFreeEnergy (B n) (v (φ n)) (T (φ n)) + P (φ n)) / u (φ n))
        atTop (𝓝 (localScatteringPolynomial b₀ d₀)) →
      Tendsto (fun n ↦ state (φ n) (B n)) atTop (𝓝 ω)) :
    (∀ t ∈ Ioo (-η) η, Tendsto
      (fun n ↦ (canonicalBulkFreeEnergy (v n) (T n) (d n + t) + P n) / u n)
      atTop (𝓝 (localScatteringPolynomial b₀ (d₀ + t)))) ∧
    Tendsto (fun n ↦ deriv (canonicalBulkFreeEnergy (v n) (T n)) (d n) / u n)
      atTop (𝓝 (2 * (d₀ + b₀))) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ B in thermodynamic (d n), dist (state n B) ω < ε) ∧
    (∀ {S : Set ℝ}, IsCompact S → S ⊆ Ioo 0 D →
      ∃ L : ℕ → ℝ, (∀ n, max (K n) (n : ℝ) ≤ L n) ∧
        ∀ B : ℕ → Box, (∀ᶠ n in atTop, L n ≤ (B n).side.val) →
          (∀ᶠ n in atTop, (B n).density ∈ S) →
          Tendsto (fun n ↦ (B n).density) atTop (𝓝 d₀) →
          Tendsto (fun n ↦ (canonicalSpecificFreeEnergy (B n) (v n) (T n) + P n) / u n)
            atTop (𝓝 (localScatteringPolynomial b₀ d₀)) ∧
          Tendsto (fun n ↦ state n (B n)) atTop (𝓝 ω)) := by
  obtain ⟨hBulk, hDerivative⟩ := tendsto_scaled_canonical_bulk_and_deriv_of_fockDensityUpperBounds
    hη hη₀ hηD hu hb hd hPacking hTrial hLower
  have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_neg_of_pos hη, hη⟩
  refine ⟨hBulk, hDerivative, eventually_thermodynamic_canonical_local_recovery_of_sharp_bulk hd
    ⟨hη.trans_le hη₀, by linarith only [hηD, hη]⟩ hPacking
    (by simpa only [add_zero] using hBulk 0 h0) hEquality, ?_⟩
  intro S hS hInterior
  exact exists_side_canonical_local_recovery_of_sharp_bulk hPacking hS hInterior
    (fun _ _ hx ↦ tendsto_scaled_canonicalBulkFreeEnergy_of_fixed_offsets_and_tendsto_density
      hη hη₀ hηD hu hd hx hPacking hBulk)
    (fun B hK hSide hDensity hSpecific ↦ hEquality id B strictMono_id hK hSide hDensity hSpecific)

end
end BoseEinstein
