import CausalStochastic.Weights

/-!
# Exponential modes

The operator `F ↦ ∫_{-∞}^t 2λ e^{-2λ(t-s)} a(t,s) F(s) ds` is a mixture of causal averages.  With
`a = 1` and `F = ‖g‖²` it is twice the second moment of `λ^{1/2} ∫ e^{-λ(t-s)} g(s) dW(s)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace CausalStochastic

/-- The exponential mode with rate `lam` and kernel `a`. -/
noncomputable def expMode (a : ℝ → ℝ → ℝ≥0∞) (lam : ℝ) (F : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Iio t, ENNReal.ofReal (2 * lam * Real.exp (-(2 * lam) * (t - s))) * (a t s * F s)

/-- The mixing measure `4λ² h e^{-2λh} dh` on `(0, ∞)`. -/
noncomputable def mixMeasure (lam : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun h =>
    ENNReal.ofReal (4 * lam ^ 2 * Real.exp (-(2 * lam) * h)) * ENNReal.ofReal h

theorem measurable_mixDensity (lam : ℝ) : Measurable fun h : ℝ =>
    ENNReal.ofReal (4 * lam ^ 2 * Real.exp (-(2 * lam) * h)) * ENNReal.ofReal h := by fun_prop

instance sFinite_mixMeasure (lam : ℝ) : SFinite (mixMeasure lam) := by
  unfold mixMeasure; infer_instance

theorem measurable_pastAvg_uncurry {a : ℝ → ℝ → ℝ≥0∞} (ha : Measurable (Function.uncurry a))
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (Function.uncurry fun t h : ℝ => pastAvg a h F t) := by
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ Ico (q.1.1 - q.1.2) q.1.1} :=
    (measurableSet_le (by fun_prop) measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop))
  have h1 : Measurable ({q : (ℝ × ℝ) × ℝ | q.2 ∈ Ico (q.1.1 - q.1.2) q.1.1}.indicator
      fun q => a q.1.1 q.2 * F q.2) :=
    ((ha.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2))).mul
      (hF.comp measurable_snd)).indicator hset
  have h2 := h1.lintegral_prod_right' (ν := volume)
  have h3 : Measurable fun q : ℝ × ℝ => (ENNReal.ofReal q.2)⁻¹ :=
    (ENNReal.measurable_ofReal.comp measurable_snd).inv
  have e : (Function.uncurry fun t h : ℝ => pastAvg a h F t) = fun q : ℝ × ℝ =>
      (ENNReal.ofReal q.2)⁻¹ * ∫⁻ s, {q : (ℝ × ℝ) × ℝ | q.2 ∈ Ico (q.1.1 - q.1.2) q.1.1}.indicator
        (fun q => a q.1.1 q.2 * F q.2) (q, s) := by
    funext q
    obtain ⟨t, h⟩ := q
    simp only [Function.uncurry_apply_pair, pastAvg]
    rw [← lintegral_indicator measurableSet_Ico]
    rfl
  rw [e]
  exact h3.mul h2

theorem measurable_pastAvg_window {a : ℝ → ℝ → ℝ≥0∞} (ha : Measurable (Function.uncurry a))
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (t : ℝ) : Measurable fun h : ℝ => pastAvg a h F t := by
  have h1 : Measurable fun h : ℝ => (t, h) := measurable_const.prodMk measurable_id
  have h2 := (measurable_pastAvg_uncurry ha hF).comp h1
  exact h2

theorem lintegral_exp_tail {lam u : ℝ} (hl : 0 < lam) :
    ∫⁻ h in Ici u, ENNReal.ofReal (4 * lam ^ 2 * Real.exp (-(2 * lam) * h)) =
      ENNReal.ofReal (2 * lam * Real.exp (-(2 * lam) * u)) := by
  have hneg : -(2 * lam) < 0 := by linarith
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi hneg u).const_mul _) (Filter.Eventually.of_forall fun x => by
      positivity), integral_const_mul, integral_exp_mul_Ioi hneg]
  congr 1; field_simp; ring

/-- Interchange of the integrals over the window and over the past. -/
theorem lintegral_window_swap {ρ b : ℝ → ℝ≥0∞} (hρ : Measurable ρ) (hb : Measurable b) (t : ℝ) :
    ∫⁻ h in Ioi (0 : ℝ), ρ h * ∫⁻ s in Ico (t - h) t, b s =
      ∫⁻ s in Iio t, (∫⁻ h in Ici (t - s), ρ h) * b s := by
  have hset : MeasurableSet {q : ℝ × ℝ | t - q.1 ≤ q.2} :=
    measurableSet_le (by fun_prop) measurable_snd
  have hm : Measurable (Function.uncurry fun h s : ℝ => if t - h ≤ s then ρ h * b s else 0) :=
    Measurable.ite hset ((hρ.comp measurable_fst).mul (hb.comp measurable_snd)) measurable_const
  calc ∫⁻ h in Ioi (0 : ℝ), ρ h * ∫⁻ s in Ico (t - h) t, b s
      = ∫⁻ h in Ioi (0 : ℝ), ∫⁻ s in Iio t, if t - h ≤ s then ρ h * b s else 0 := by
        refine lintegral_congr fun h => ?_
        have e : Ico (t - h) t = Ici (t - h) ∩ Iio t := by ext; simp
        rw [← lintegral_const_mul _ hb, e, ← Measure.restrict_restrict measurableSet_Ici,
          ← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun s => ?_
        by_cases hs : t - h ≤ s
        · rw [indicator_of_mem (show s ∈ Ici (t - h) from hs)]
          simp only [hs, ite_true]
        · rw [indicator_of_notMem (show s ∉ Ici (t - h) from hs)]
          simp only [hs, ite_false]
    _ = ∫⁻ s in Iio t, ∫⁻ h in Ioi (0 : ℝ), if t - h ≤ s then ρ h * b s else 0 :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ s in Iio t, (∫⁻ h in Ici (t - s), ρ h) * b s := by
        refine setLIntegral_congr_fun measurableSet_Iio fun s hs => ?_
        have hs' : 0 < t - s := sub_pos.2 hs
        have e : (volume : Measure ℝ).restrict (Ici (t - s)) =
            (volume.restrict (Ioi 0)).restrict (Ici (t - s)) := by
          rw [Measure.restrict_restrict measurableSet_Ici,
            inter_eq_left.2 fun x (hx : x ∈ Ici (t - s)) => lt_of_lt_of_le hs' hx]
        rw [e, ← lintegral_mul_const _ hρ, ← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun h => ?_
        by_cases hh : t - s ≤ h
        · rw [indicator_of_mem (show h ∈ Ici (t - s) from hh)]
          have h1 : t - h ≤ s := by linarith
          simp only [h1, ite_true]
        · rw [indicator_of_notMem (show h ∉ Ici (t - s) from hh)]
          have h1 : ¬ t - h ≤ s := fun h2 => hh (by linarith)
          simp only [h1, ite_false]

/-- The exponential mode is a mixture of causal averages. -/
theorem expMode_eq_mix {a : ℝ → ℝ → ℝ≥0∞} (ha : Measurable (Function.uncurry a)) {lam : ℝ}
    (hl : 0 < lam) {F : ℝ → ℝ≥0∞} (hF : Measurable F) (t : ℝ) :
    expMode a lam F t = ∫⁻ h, pastAvg a h F t ∂(mixMeasure lam) := by
  have haF : Measurable fun s => a t s * F s :=
    (ha.comp measurable_prodMk_left : Measurable (a t)).mul hF
  have hρm : Measurable fun h : ℝ =>
      ENNReal.ofReal (4 * lam ^ 2 * Real.exp (-(2 * lam) * h)) := by fun_prop
  have hpa : Measurable fun h : ℝ => pastAvg a h F t :=
    measurable_pastAvg_window ha hF t
  symm
  unfold mixMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_mixDensity lam) hpa]
  calc _ = ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (4 * lam ^ 2 * Real.exp (-(2 * lam) * h)) *
          ∫⁻ s in Ico (t - h) t, a t s * F s := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
        have hh0 : ENNReal.ofReal h ≠ 0 := by simpa using hh
        simp only [Pi.mul_apply, pastAvg]
        rw [mul_assoc, ← mul_assoc (ENNReal.ofReal h),
          ENNReal.mul_inv_cancel hh0 ENNReal.ofReal_ne_top, one_mul]
    _ = _ := lintegral_window_swap hρm haF t
    _ = expMode a lam F t := by
        unfold expMode
        refine lintegral_congr fun s => ?_
        rw [lintegral_exp_tail hl]

theorem mixMeasure_univ {lam : ℝ} (hl : 0 < lam) : mixMeasure lam univ ≤ 1 := by
  have h1 := expMode_eq_mix (a := fun _ _ => 1) measurable_const hl
    (measurable_const (a := (1 : ℝ≥0∞))) 0
  have h2 : ∀ᵐ h ∂(mixMeasure lam), pastAvg (fun _ _ => 1) h (fun _ => 1) 0 = 1 := by
    have h3 : ∀ᵐ h ∂(volume.restrict (Ioi (0 : ℝ))),
        pastAvg (fun _ _ => 1) h (fun _ => 1) 0 = 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      have hh0 : ENNReal.ofReal h ≠ 0 := by simpa using hh
      simp only [pastAvg, mul_one, setLIntegral_const, one_mul, Real.volume_Ico, zero_sub,
        sub_neg_eq_add, zero_add]
      exact ENNReal.inv_mul_cancel hh0 ENNReal.ofReal_ne_top
    exact (withDensity_absolutelyContinuous _ _).ae_le h3
  rw [lintegral_congr_ae h2, lintegral_one] at h1
  rw [← h1]
  unfold expMode
  have hpos : (0 : ℝ) < 2 * lam := by positivity
  simp only [mul_one, zero_sub, mul_neg, neg_mul, neg_neg]
  rw [setLIntegral_congr Iio_ae_eq_Iic, ← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Iic hpos 0).const_mul _) (Filter.Eventually.of_forall fun x => by
      positivity), integral_const_mul, integral_exp_mul_Iic hpos, mul_zero, Real.exp_zero,
    mul_one_div_cancel hpos.ne', ENNReal.ofReal_one]

/-- The testing condition controls the exponential modes, uniformly in the rate. -/
theorem expMode_kernel_bound {r lam : ℝ} (hr : 1 < r) (hl : 0 < lam) {K : ℝ≥0∞}
    {a : ℝ → ℝ → ℝ≥0∞} {w σ f : ℝ → ℝ≥0∞} (ha : Measurable (Function.uncurry a))
    (hw : Measurable w) (hσ : Measurable σ) (hf : Measurable f)
    (H : ∀ h : ℝ, 0 < h → KernelTest r h K a w σ) :
    ∫⁻ t, expMode a lam (fun s => f s * σ s) t ^ r * w t ≤ 2 ^ r * K * ∫⁻ s, f s ^ r * σ s := by
  set F := fun s => f s * σ s
  have hF : Measurable F := hf.mul hσ
  set ν := mixMeasure lam
  have hν := mixMeasure_univ hl
  have hP := measurable_pastAvg_uncurry ha hF
  have hm : Measurable (Function.uncurry fun t h : ℝ => pastAvg a h F t ^ r * w t) :=
    (hP.pow_const r).mul (hw.comp measurable_fst)
  calc ∫⁻ t, expMode a lam F t ^ r * w t
      ≤ ∫⁻ t, ∫⁻ h, pastAvg a h F t ^ r * w t ∂ν := by
        refine lintegral_mono fun t => ?_
        have h1 : Measurable fun h => pastAvg a h F t := measurable_pastAvg_window ha hF t
        rw [expMode_eq_mix ha hl hF, lintegral_mul_const _ (h1.pow_const r)]
        refine mul_le_mul_left ((rpow_lintegral_le ν hr h1.aemeasurable).trans ?_) _
        exact mul_le_of_le_one_left zero_le
          (ENNReal.rpow_le_one hν (by linarith))
    _ = ∫⁻ h, (∫⁻ t, pastAvg a h F t ^ r * w t) ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _, (2 ^ r * K * ∫⁻ s, f s ^ r * σ s) ∂ν := by
        refine lintegral_mono_ae ?_
        have h3 : ∀ᵐ h ∂(volume.restrict (Ioi (0 : ℝ))), ∫⁻ t, pastAvg a h F t ^ r * w t ≤
            2 ^ r * K * ∫⁻ s, f s ^ r * σ s := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
          exact pastAvg_bound hr hh ha hw hσ hf (H h hh)
        exact (withDensity_absolutelyContinuous _ _).ae_le h3
    _ ≤ 2 ^ r * K * ∫⁻ s, f s ^ r * σ s := by
        rw [lintegral_const]; exact mul_le_of_le_one_right zero_le hν

/-- **Exponential modes, sufficiency.** -/
theorem OneSided.expMode_bound {r lam : ℝ} (hr : 1 < r) (hl : 0 < lam) {K : ℝ≥0∞}
    {w σ f : ℝ → ℝ≥0∞} (hw : Measurable w) (hσ : Measurable σ) (hf : Measurable f)
    (H : OneSided r K w σ) :
    ∫⁻ t, expMode (fun _ _ => 1) lam (fun s => f s * σ s) t ^ r * w t ≤
      2 ^ r * K * ∫⁻ s, f s ^ r * σ s :=
  expMode_kernel_bound hr hl measurable_const hw hσ hf fun _ _ => H.kernelTest hw

/-- **Exponential modes, necessity.**  If the modes are bounded uniformly in the rate, then the
weights satisfy the one-sided condition. -/
theorem oneSided_of_expMode_bound {r : ℝ} (hr : 1 < r) {C : ℝ≥0∞} {w σ : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hσ : Measurable σ) (hfin : ∀ a b : ℝ, ∫⁻ s in Ico a b, σ s ≠ ⊤)
    (H : ∀ lam : ℝ, 0 < lam → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ t, expMode (fun _ _ => 1) lam (fun s => f s * σ s) t ^ r * w t ≤
        C * ∫⁻ s, f s ^ r * σ s) :
    OneSided r (ENNReal.ofReal (2 * Real.exp 1) ^ r * C) w σ := by
  intro c l hl
  have hr0 : 0 < r := by linarith
  have hT := H (1 / (4 * l)) (by positivity) ((Ico (c - l) c).indicator fun _ => 1)
    (measurable_const.indicator measurableSet_Ico)
  rw [lintegral_indicator_energy hr0 _ measurableSet_Ico] at hT
  set κ := ENNReal.ofReal (2 * Real.exp 1 * l)⁻¹ with hκ
  have hpos : 0 < 2 * Real.exp 1 * l := by positivity
  have hκ0 : κ ≠ 0 := by rw [hκ]; simpa using inv_pos.2 hpos
  have hlow : (κ * ∫⁻ s in Ico (c - l) c, σ s) ^ r * ∫⁻ t in Ico c (c + l), w t ≤
      C * ∫⁻ s in Ico (c - l) c, σ s := by
    refine le_trans ?_ hT
    rw [← lintegral_const_mul _ hw]
    refine le_trans (setLIntegral_mono' measurableSet_Ico fun t ht => ?_)
      (setLIntegral_le_lintegral (Ico c (c + l)) _)
    refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hr0.le) _
    unfold expMode
    have hsub : Ico (c - l) c ⊆ Iio t := fun s hs => hs.2.trans_le ht.1
    refine le_trans ?_ (lintegral_mono_set hsub)
    rw [← lintegral_const_mul _ hσ]
    refine setLIntegral_mono' measurableSet_Ico fun s hs => ?_
    simp only [indicator_of_mem hs, one_mul]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hts : t - s ≤ 2 * l := by linarith [hs.1, ht.2]
    have h1 : Real.exp (-1) ≤ Real.exp (-(2 * (1 / (4 * l))) * (t - s)) := by
      refine Real.exp_le_exp.2 ?_
      have : 2 * (1 / (4 * l)) * (t - s) ≤ 2 * (1 / (4 * l)) * (2 * l) :=
        mul_le_mul_of_nonneg_left hts (by positivity)
      have h2 : 2 * (1 / (4 * l)) * (2 * l) = 1 := by field_simp; norm_num
      linarith
    calc (2 * Real.exp 1 * l)⁻¹ = 2 * (1 / (4 * l)) * Real.exp (-1) := by
          rw [Real.exp_neg]; field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  refine (mul_rpow_le_of_lower hr hκ0 ENNReal.ofReal_ne_top (hfin _ _) hlow).trans (le_of_eq ?_)
  rw [hκ, ENNReal.ofReal_inv_of_pos hpos, inv_inv, ENNReal.ofReal_mul (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
  ring

end CausalStochastic
