import CausalStochastic.Averages

/-!
# One-sided weights

The one-sided condition compares the future mass of the output weight with the past mass of the
input weight.  It characterises the uniform boundedness of the causal averages.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CausalStochastic

/-- The one-sided condition with constant `K`.  For `σ = w^{-1/(r-1)}` this is the class
`A_r^-` of Sawyer and Martín-Reyes. -/
def OneSided (r : ℝ) (K : ℝ≥0∞) (w σ : ℝ → ℝ≥0∞) : Prop :=
  ∀ c l : ℝ, 0 < l →
    (∫⁻ t in Ico c (c + l), w t) * (∫⁻ s in Ico (c - l) c, σ s) ^ (r - 1) ≤
      K * ENNReal.ofReal l ^ r

theorem OneSided.kernelTest {r h : ℝ} {K : ℝ≥0∞} {w σ : ℝ → ℝ≥0∞} (hw : Measurable w)
    (H : OneSided r K w σ) : KernelTest r h K (fun _ _ => 1) w σ := by
  intro c l hl _
  simp only [ENNReal.one_rpow, one_mul]
  rw [lintegral_const_mul _ hw, mul_comm]
  exact H c l hl

/-- **Sufficiency.**  The causal averages are bounded, uniformly in the window. -/
theorem OneSided.pastAvg_bound {r h : ℝ} (hr : 1 < r) (hh : 0 < h) {K : ℝ≥0∞}
    {w σ f : ℝ → ℝ≥0∞} (hw : Measurable w) (hσ : Measurable σ) (hf : Measurable f)
    (H : OneSided r K w σ) :
    ∫⁻ t, pastAvg (fun _ _ => 1) h (fun s => f s * σ s) t ^ r * w t ≤
      2 ^ r * K * ∫⁻ s, f s ^ r * σ s :=
  CausalStochastic.pastAvg_bound hr hh measurable_const hw hσ hf (H.kernelTest hw)

/-- The algebraic step in the necessity arguments. -/
theorem mul_rpow_le_of_lower {r : ℝ} (hr : 1 < r) {κ S W C : ℝ≥0∞} (hκ0 : κ ≠ 0) (hκt : κ ≠ ⊤)
    (hSt : S ≠ ⊤) (h : (κ * S) ^ r * W ≤ C * S) : W * S ^ (r - 1) ≤ κ⁻¹ ^ r * C := by
  have hr0 : 0 < r := by linarith
  rcases eq_or_ne S 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by linarith), mul_zero]; exact zero_le
  have hSr : S ^ r = S ^ (r - 1) * S := by
    nth_rewrite 3 [← ENNReal.rpow_one S]
    rw [← ENNReal.rpow_add _ _ h0 hSt]; congr 1; ring
  have h2 : κ ^ r * (W * S ^ (r - 1)) ≤ C := by
    have h3 : κ ^ r * (W * S ^ (r - 1)) * S ≤ C * S := by
      refine le_trans (le_of_eq ?_) h
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, hSr]; ring
    have h4 := mul_le_mul_left h3 S⁻¹
    rwa [mul_assoc (κ ^ r * (W * S ^ (r - 1))) S S⁻¹, mul_assoc C S S⁻¹,
      ENNReal.mul_inv_cancel h0 hSt, mul_one, mul_one] at h4
  calc W * S ^ (r - 1) = κ⁻¹ ^ r * (κ ^ r * (W * S ^ (r - 1))) := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.inv_mul_cancel hκ0 hκt,
          ENNReal.one_rpow, one_mul]
    _ ≤ κ⁻¹ ^ r * C := mul_le_mul_right h2 _

/-- The energy of the indicator of an interval. -/
theorem lintegral_indicator_energy {r : ℝ} (hr : 0 < r) (I : Set ℝ) (hI : MeasurableSet I)
    (σ : ℝ → ℝ≥0∞) :
    ∫⁻ s, I.indicator (fun _ => (1 : ℝ≥0∞)) s ^ r * σ s = ∫⁻ s in I, σ s := by
  rw [← lintegral_indicator hI]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ I
  · simp only [indicator_of_mem hs, ENNReal.one_rpow, one_mul]
  · simp only [indicator_of_notMem hs, ENNReal.zero_rpow_of_pos hr, zero_mul]

/-- **Necessity.**  A uniform bound for the causal averages forces the one-sided condition. -/
theorem oneSided_of_pastAvg_bound {r : ℝ} (hr : 1 < r) {C : ℝ≥0∞} {w σ : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hfin : ∀ a b : ℝ, ∫⁻ s in Ico a b, σ s ≠ ⊤)
    (H : ∀ h : ℝ, 0 < h → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ t, pastAvg (fun _ _ => 1) h (fun s => f s * σ s) t ^ r * w t ≤ C * ∫⁻ s, f s ^ r * σ s) :
    OneSided r (2 ^ r * C) w σ := by
  intro c l hl
  have hr0 : 0 < r := by linarith
  have hT := H (2 * l) (by positivity) ((Ico (c - l) c).indicator fun _ => 1)
    (measurable_const.indicator measurableSet_Ico)
  rw [lintegral_indicator_energy hr0 _ measurableSet_Ico] at hT
  have hD0 : ENNReal.ofReal (2 * l) ≠ 0 := by simpa using hl
  have hDt : ENNReal.ofReal (2 * l) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlow : ((ENNReal.ofReal (2 * l))⁻¹ * ∫⁻ s in Ico (c - l) c, σ s) ^ r *
      ∫⁻ t in Ico c (c + l), w t ≤ C * ∫⁻ s in Ico (c - l) c, σ s := by
    refine le_trans ?_ hT
    rw [← lintegral_const_mul _ hw]
    refine le_trans (setLIntegral_mono' measurableSet_Ico fun t ht => ?_)
      (setLIntegral_le_lintegral (Ico c (c + l)) _)
    refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hr0.le) _
    unfold pastAvg
    refine mul_le_mul_right ?_ _
    have hsub : Ico (c - l) c ⊆ Ico (t - 2 * l) t := fun s hs =>
      ⟨by linarith [hs.1, ht.2], hs.2.trans_le ht.1⟩
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
    refine setLIntegral_congr_fun measurableSet_Ico fun s hs => ?_
    simp only [indicator_of_mem hs, one_mul]
  refine (mul_rpow_le_of_lower hr (ENNReal.inv_ne_zero.2 hDt) (ENNReal.inv_ne_top.2 hD0)
    (hfin _ _) hlow).trans (le_of_eq ?_)
  rw [inv_inv, ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
  norm_num; ring

/-- Multiplication by a nonincreasing weight does not increase the one-sided constant. -/
theorem OneSided.mul_antitone {r : ℝ} (hr : 1 < r) {K : ℝ≥0∞} {w σ d : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hσ : Measurable σ) (H : OneSided r K w σ) (hd : Antitone d)
    (hd0 : ∀ t, d t ≠ 0) (hdt : ∀ t, d t ≠ ⊤) :
    OneSided r K (fun t => w t * d t) (fun t => σ t * d t ^ (-(r - 1)⁻¹)) := by
  intro c l hl
  have hr1 : 0 < r - 1 := by linarith
  have h1 : ∫⁻ t in Ico c (c + l), w t * d t ≤ (∫⁻ t in Ico c (c + l), w t) * d c := by
    rw [← lintegral_mul_const _ hw]
    exact setLIntegral_mono' measurableSet_Ico fun t ht => mul_le_mul_right (hd ht.1) _
  have h2 : ∫⁻ s in Ico (c - l) c, σ s * d s ^ (-(r - 1)⁻¹) ≤
      (∫⁻ s in Ico (c - l) c, σ s) * d c ^ (-(r - 1)⁻¹) := by
    rw [← lintegral_mul_const _ hσ]
    refine setLIntegral_mono' measurableSet_Ico fun s hs => mul_le_mul_right ?_ _
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    exact ENNReal.rpow_le_rpow (hd hs.2.le) (by positivity)
  have h3 : d c * (d c ^ (-(r - 1)⁻¹)) ^ (r - 1) = 1 := by
    rw [← ENNReal.rpow_mul, neg_mul, inv_mul_cancel₀ hr1.ne', ENNReal.rpow_neg_one,
      ENNReal.mul_inv_cancel (hd0 c) (hdt c)]
  calc (∫⁻ t in Ico c (c + l), w t * d t) *
        (∫⁻ s in Ico (c - l) c, σ s * d s ^ (-(r - 1)⁻¹)) ^ (r - 1)
      ≤ ((∫⁻ t in Ico c (c + l), w t) * d c) *
        ((∫⁻ s in Ico (c - l) c, σ s) * d c ^ (-(r - 1)⁻¹)) ^ (r - 1) :=
        mul_le_mul' h1 (ENNReal.rpow_le_rpow h2 hr1.le)
    _ = ((∫⁻ t in Ico c (c + l), w t) * (∫⁻ s in Ico (c - l) c, σ s) ^ (r - 1)) *
          (d c * (d c ^ (-(r - 1)⁻¹)) ^ (r - 1)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr1.le]; ring
    _ ≤ K * ENNReal.ofReal l ^ r := by rw [h3, mul_one]; exact H c l hl

theorem oneSided_one (r : ℝ) : OneSided r 1 (fun _ => 1) (fun _ => 1) := by
  intro c l hl
  have hl0 : ENNReal.ofReal l ≠ 0 := by simpa using hl
  simp only [setLIntegral_const, one_mul, Real.volume_Ico, add_sub_cancel_left, sub_sub_cancel]
  refine le_of_eq ?_
  nth_rewrite 1 [← ENNReal.rpow_one (ENNReal.ofReal l)]
  rw [← ENNReal.rpow_add _ _ hl0 ENNReal.ofReal_ne_top]
  congr 1; ring

/-- Every positive nonincreasing weight has one-sided constant at most one. -/
theorem oneSided_of_antitone {r : ℝ} (hr : 1 < r) {w : ℝ → ℝ≥0∞} (hw : Antitone w)
    (h0 : ∀ t, w t ≠ 0) (ht : ∀ t, w t ≠ ⊤) :
    OneSided r 1 w (fun t => w t ^ (-(r - 1)⁻¹)) := by
  simpa using (oneSided_one r).mul_antitone hr measurable_const measurable_const hw h0 ht

/-- The exponential weight `e^{-αt}`. -/
noncomputable def expWeight (α t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(α * t)))

theorem expWeight_antitone {α : ℝ} (hα : 0 ≤ α) : Antitone (expWeight α) := fun _ _ hst =>
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hst hα)))

theorem oneSided_expWeight {r α : ℝ} (hr : 1 < r) (hα : 0 ≤ α) :
    OneSided r 1 (expWeight α) (fun t => expWeight α t ^ (-(r - 1)⁻¹)) :=
  oneSided_of_antitone hr (expWeight_antitone hα)
    (fun _ => by unfold expWeight; simpa using Real.exp_pos _) fun _ => ENNReal.ofReal_ne_top

/-- The two-sided Muckenhoupt product of `e^{-αt}` over the interval `(0, T)`. -/
noncomputable def expTwoSided (r α T : ℝ) : ℝ :=
  (T⁻¹ * ∫ t in (0 : ℝ)..T, Real.exp (-(α * t))) *
    (T⁻¹ * ∫ t in (0 : ℝ)..T, Real.exp (-(α * t)) ^ (-(r - 1)⁻¹)) ^ (r - 1)

theorem expTwoSided_eq {r α T : ℝ} (hr : 1 < r) (hα : 0 < α) :
    expTwoSided r α T = (1 - Real.exp (-(α * T))) / (α * T) *
      ((Real.exp (α * T / (r - 1)) - 1) / (α * T / (r - 1))) ^ (r - 1) := by
  have hr1 : 0 < r - 1 := by linarith
  have key : ∀ b : ℝ, b ≠ 0 → ∫ t in (0 : ℝ)..T, Real.exp (b * t) = (Real.exp (b * T) - 1) / b := by
    intro b hb
    rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) hb, integral_exp, mul_zero,
      Real.exp_zero, smul_eq_mul]
    field_simp
  have e1 : ∀ t : ℝ, Real.exp (-(α * t)) = Real.exp (-α * t) := fun t => by ring_nf
  have e2 : ∀ t : ℝ, Real.exp (-(α * t)) ^ (-(r - 1)⁻¹) = Real.exp (α / (r - 1) * t) := by
    intro t; rw [← Real.exp_mul]; congr 1; field_simp
  unfold expTwoSided
  simp only [e2]
  simp only [e1]
  rw [key _ (neg_ne_zero.2 hα.ne'), key _ (by positivity)]
  have a0 : α / (r - 1) * T = α * T / (r - 1) := by ring
  have a1 : T⁻¹ * ((Real.exp (-α * T) - 1) / -α) = (1 - Real.exp (-(α * T))) / (α * T) := by
    rw [neg_mul, div_neg, ← neg_div, neg_sub, inv_mul_eq_div, div_div]
  have a2 : T⁻¹ * ((Real.exp (α / (r - 1) * T) - 1) / (α / (r - 1))) =
      (Real.exp (α * T / (r - 1)) - 1) / (α * T / (r - 1)) := by
    rw [inv_mul_eq_div, div_div, a0]
  rw [a1, a2, neg_mul]

/-- **Separation.**  The two-sided product of `e^{-αt}` over `(0, T)` tends to infinity with `T`,
although the one-sided constant is at most one. -/
theorem expTwoSided_tendsto {r α : ℝ} (hr : 1 < r) (hα : 0 < α) :
    Tendsto (expTwoSided r α) atTop atTop := by
  have hr1 : 0 < r - 1 := by linarith
  set c : ℝ := 1 / 2 * ((r - 1) / 2) ^ (r - 1) with hc
  have hc0 : 0 < c := by positivity
  have hlim : Tendsto (fun T : ℝ => c * (Real.exp (α * T) / (α * T) ^ r)) atTop atTop :=
    ((tendsto_exp_div_rpow_atTop r).comp (tendsto_id.const_mul_atTop hα)).const_mul_atTop hc0
  refine tendsto_atTop_mono' _ ?_ hlim
  have hev : ∀ᶠ T : ℝ in atTop, max 1 (r - 1) ≤ α * T :=
    (tendsto_id.const_mul_atTop hα).eventually_ge_atTop _
  filter_upwards [hev, eventually_gt_atTop 0] with T hT hT0
  change c * (Real.exp (α * T) / (α * T) ^ r) ≤ expTwoSided r α T
  rw [expTwoSided_eq hr hα]
  set x := α * T with hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hT
  have hx0 : 0 < x := by linarith
  clear_value x
  have hxr : 1 ≤ x / (r - 1) := (one_le_div hr1).2 ((le_max_right _ _).trans hT)
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 / 2 ≤ 1 - Real.exp (-x) := by
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 : 2 ≤ Real.exp x := he.trans (Real.exp_le_exp.2 hx1)
    nlinarith [Real.exp_pos (-x)]
  have h2 : Real.exp (x / (r - 1)) / 2 ≤ Real.exp (x / (r - 1)) - 1 := by
    linarith [he.trans (Real.exp_le_exp.2 hxr)]
  calc c * (Real.exp x / x ^ r)
      = (1 / 2) / x * (Real.exp (x / (r - 1)) / 2 / (x / (r - 1))) ^ (r - 1) := by
        have h3 : Real.exp (x / (r - 1)) / 2 / (x / (r - 1)) =
            Real.exp (x / (r - 1)) * ((r - 1) / 2) / x := by field_simp
        have h4 : Real.exp (x / (r - 1)) ^ (r - 1) = Real.exp x := by
          rw [← Real.exp_mul]; congr 1; field_simp
        have h5 : x ^ r = x * x ^ (r - 1) := by
          nth_rewrite 2 [← Real.rpow_one x]
          rw [← Real.rpow_add hx0]; congr 1; ring
        rw [h3, Real.div_rpow (by positivity) hx0.le, Real.mul_rpow (by positivity) (by positivity),
          h4, h5, hc]
        have : x ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
        field_simp
    _ ≤ _ := by gcongr

end CausalStochastic
