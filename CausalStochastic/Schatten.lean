import CausalStochastic.Averages

/-!
# Averages in Schatten classes

Finite-dimensional forms of the known obstructions to the averaging condition on the diagonal of the
Schatten class of `N × N` matrices, that is, on `ℓ^q_N`, and the isometric identity in the
Hilbert--Schmidt case.
-/

open MeasureTheory Set Matrix
open scoped ENNReal

namespace CausalStochastic

/-- The Schatten `q`-norm, defined through the eigenvalues of `Mᴴ M`. -/
noncomputable def schattenNorm {N : ℕ} (q : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ i, (isHermitian_conjTranspose_mul_self M).eigenvalues i ^ (q / 2)) ^ (1 / q)

theorem eigenvalues_diagonal {N : ℕ} (a : Fin N → ℂ) :
    Multiset.map (isHermitian_conjTranspose_mul_self (diagonal a)).eigenvalues Finset.univ.val =
      Multiset.map (fun i => ‖a i‖ ^ 2) Finset.univ.val := by
  have h1 := (isHermitian_conjTranspose_mul_self (diagonal a)).roots_charpoly_eq_eigenvalues
  have h2 : (diagonal a)ᴴ * diagonal a = diagonal fun i => ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; funext i
    simp only [Pi.star_apply, RCLike.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : ((diagonal a)ᴴ * diagonal a).charpoly.roots =
      Multiset.map (fun i => ((‖a i‖ ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [h2, charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ _
  rw [h3] at h1
  refine Multiset.map_injective Complex.ofReal_injective ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact h1.symm

/-- On diagonal matrices the Schatten norm is the `ℓ^q`-norm of the entries. -/
theorem schattenNorm_diagonal {N : ℕ} (q : ℝ) (a : Fin N → ℂ) :
    schattenNorm q (diagonal a) = (∑ i, ‖a i‖ ^ q) ^ (1 / q) := by
  unfold schattenNorm
  congr 1
  have h := congrArg (fun S : Multiset ℝ => (S.map fun x => x ^ (q / 2)).sum)
    (eigenvalues_diagonal a)
  simp only [Multiset.map_map, Function.comp_def] at h
  change (Multiset.map _ Finset.univ.val).sum = (Multiset.map _ Finset.univ.val).sum
  rw [h]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

/-- The Schatten `2`-norm is the Hilbert--Schmidt norm. -/
theorem schattenNorm_two {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    schattenNorm 2 M ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hnn : ∀ i, 0 ≤ (isHermitian_conjTranspose_mul_self M).eigenvalues i :=
    eigenvalues_conjTranspose_mul_self_nonneg M
  have h1 := (isHermitian_conjTranspose_mul_self M).trace_eq_sum_eigenvalues
  have h2 : (Mᴴ * M).trace = ((∑ i, ∑ j, ‖M i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      RCLike.star_def]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have h3 : ∑ i, (isHermitian_conjTranspose_mul_self M).eigenvalues i =
      ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    have := h1.symm.trans h2
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    exact this
  unfold schattenNorm
  simp only [div_self (two_ne_zero' ℝ), Real.rpow_one]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hnn i), h3]

/-- The entries of the square function of the causal average with window `h`:
`(h⁻¹ ∫_{t-h}^t |f_n(s)|² ds)^{1/2}`. -/
noncomputable def sqAvg {N : ℕ} (h : ℝ) (f : ℝ → Fin N → ℂ) (t : ℝ) (n : Fin N) : ℝ :=
  Real.sqrt (pastAvg (fun _ _ => 1) h (fun s => ‖f s n‖ₑ ^ 2) t).toReal

/-- Boundedness, uniformly in the window, of the averaging square functions on the diagonal of the
Schatten class. -/
def AveragingBound (p q C : ℝ) (N : ℕ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ f : ℝ → Fin N → ℂ, (∀ n, Measurable fun s => f s n) →
    ∫⁻ t, ENNReal.ofReal (schattenNorm q (diagonal fun n => (sqAvg h f t n : ℂ))) ^ p ≤
      ENNReal.ofReal C ^ p * ∫⁻ t, ENNReal.ofReal (schattenNorm q (diagonal (f t))) ^ p

theorem sum_ite_rpow {N : ℕ} {q : ℝ} (hq : 0 < q) (k : Fin N) :
    (∑ i : Fin N, ‖(if i = k then (1 : ℂ) else 0)‖ ^ q) ^ (1 / q) = 1 := by
  have : ∀ i : Fin N, ‖(if i = k then (1 : ℂ) else 0)‖ ^ q = if i = k then 1 else 0 := by
    intro i; split_ifs <;> simp [hq.ne']
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Real.one_rpow]

/-- A comparison of squares with a loss which can be made arbitrarily small. -/
theorem le_of_forall_window {A C : ℝ} (hC : 0 ≤ C)
    (h : ∀ B : ℝ, 1 < B → (1 - 1 / B) * A ^ 2 ≤ C ^ 2) : A ≤ C := by
  by_contra hlt
  push Not at hlt
  have hD : 0 < A ^ 2 - C ^ 2 := by nlinarith
  have hA : 0 < A ^ 2 := by nlinarith [sq_nonneg C]
  have hq : 0 < A ^ 2 / (A ^ 2 - C ^ 2) := div_pos hA hD
  set B := A ^ 2 / (A ^ 2 - C ^ 2) + 1 with hB
  have hB0 : 0 < B := by linarith
  have h1 := h B (by linarith)
  have h2 : (A ^ 2 - C ^ 2) * B = A ^ 2 + (A ^ 2 - C ^ 2) := by
    rw [hB, mul_add, mul_div_cancel₀ _ hD.ne', mul_one]
  have h3 : A ^ 2 / B < A ^ 2 - C ^ 2 := by
    rw [div_lt_iff₀ hB0, h2]; linarith
  have h4 : (1 - 1 / B) * A ^ 2 = A ^ 2 - A ^ 2 / B := by ring
  linarith

/-- **The range `q < 2`.**  Lower bound for the averaging constant on the diagonal of the Schatten
class obtained from a window of length `M N`, `M > 1`. -/
theorem averagingBound_window {p q C M : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C) (hM : 1 < M)
    {N : ℕ} (hN : 0 < N) (H : AveragingBound p q C N) :
    (M - 1) ^ (1 / p) * M ^ (-(1 / 2) : ℝ) * (N : ℝ) ^ (1 / q - 1 / 2) ≤ C := by
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set f : ℝ → Fin N → ℂ := fun s n => (Ico (n : ℝ) (n + 1)).indicator (fun _ => 1) s with hf
  have hfm : ∀ n, Measurable fun s => f s n := fun n =>
    measurable_const.indicator measurableSet_Ico
  have h := H (M * N) (by positivity) f hfm
  -- the input
  have hin : ∫⁻ t, ENNReal.ofReal (schattenNorm q (diagonal (f t))) ^ p ≤ N := by
    calc _ ≤ ∫⁻ t, (Ico (0 : ℝ) N).indicator (fun _ => (1 : ℝ≥0∞)) t := by
          refine lintegral_mono fun t => ?_
          simp only [schattenNorm_diagonal]
          by_cases ht : t ∈ Ico (0 : ℝ) N
          · have hk : ⌊t⌋₊ < N := (Nat.floor_lt ht.1).2 ht.2
            have e : f t = fun i => if i = ⟨⌊t⌋₊, hk⟩ then 1 else 0 := by
              funext i
              have : t ∈ Ico (i : ℝ) (i + 1) ↔ i = ⟨⌊t⌋₊, hk⟩ := by
                rw [Fin.ext_iff, eq_comm, Nat.floor_eq_iff ht.1]; rfl
              simp only [hf, indicator, this]
            rw [e, sum_ite_rpow hq, indicator_of_mem ht, ENNReal.ofReal_one, ENNReal.one_rpow]
          · have e : ∀ i, f t i = 0 := by
              intro i
              refine indicator_of_notMem (fun hi => ht ⟨?_, ?_⟩) _
              · exact le_trans (Nat.cast_nonneg _) hi.1
              · have : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.2
                linarith [hi.2]
            simp only [e, norm_zero, Real.zero_rpow hq.ne', Finset.sum_const_zero,
              Real.zero_rpow (one_div_ne_zero hq.ne'), ENNReal.ofReal_zero,
              ENNReal.zero_rpow_of_pos hp]
            exact zero_le
      _ = N := by
          rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
          simp
  -- the output
  set v : ℝ := (N : ℝ) ^ (1 / q) * (M * N : ℝ) ^ (-(1 / 2) : ℝ) with hv
  have hv0 : 0 ≤ v := by positivity
  have hout : ENNReal.ofReal ((M - 1) * N) * ENNReal.ofReal v ^ p ≤
      ∫⁻ t, ENNReal.ofReal (schattenNorm q (diagonal fun n => (sqAvg (M * N) f t n : ℂ))) ^ p := by
    calc ENNReal.ofReal ((M - 1) * N) * ENNReal.ofReal v ^ p
        = ∫⁻ _ in Ico (N : ℝ) (M * N), ENNReal.ofReal v ^ p := by
          rw [setLIntegral_const, Real.volume_Ico, show M * (N : ℝ) - N = (M - 1) * N by ring,
            mul_comm]
      _ = ∫⁻ t in Ico (N : ℝ) (M * N),
            ENNReal.ofReal (schattenNorm q (diagonal fun n => (sqAvg (M * N) f t n : ℂ))) ^ p := by
          refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
          have hs : ∀ n : Fin N, sqAvg (M * N) f t n = (M * N : ℝ) ^ (-(1 / 2) : ℝ) := by
            intro n
            have hn1 : ((n : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast n.2
            have hsub : Ico ((n : ℕ) : ℝ) (n + 1) ⊆ Ico (t - M * N) t := fun s hs' =>
              ⟨by linarith [hs'.1, ht.2, (Nat.cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (n : ℕ))],
                by linarith [hs'.2, ht.1]⟩
            have hi : ∫⁻ s in Ico (t - M * N) t, 1 * ‖f s n‖ₑ ^ 2 = 1 := by
              have : ∀ s, 1 * ‖f s n‖ₑ ^ 2 =
                  (Ico ((n : ℕ) : ℝ) (n + 1)).indicator (fun _ => (1 : ℝ≥0∞)) s := by
                intro s
                simp only [hf, indicator]; split_ifs <;> simp
              simp only [this]
              rw [lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
                inter_eq_left.2 hsub, setLIntegral_const, Real.volume_Ico]
              simp
            unfold sqAvg pastAvg
            rw [hi, mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
              Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]
            congr 1; norm_num
          simp only [schattenNorm_diagonal, hs]
          congr 2
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.mul_rpow hN'.le (by positivity), ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hq.ne', Real.rpow_one]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hfinal := hout.trans (h.trans ((mul_le_mul_right hin _).trans (le_of_eq (mul_comm _ _))))
  rw [ENNReal.ofReal_rpow_of_nonneg hv0 hp.le, ENNReal.ofReal_rpow_of_nonneg hC hp.le,
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (mul_nonneg hM1.le hN'.le),
    ← ENNReal.ofReal_mul hN'.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hN'.le (Real.rpow_nonneg hC _))] at hfinal
  have h5 : (M - 1) * v ^ p ≤ C ^ p :=
    le_of_mul_le_mul_left (a := (N : ℝ)) (by linarith) hN'
  have h6 : ((M - 1) ^ (1 / p) * v) ^ p = (M - 1) * v ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hM1.le _) hv0, ← Real.rpow_mul hM1.le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have h7 : (M - 1) ^ (1 / p) * v ≤ C :=
    (Real.rpow_le_rpow_iff (mul_nonneg (Real.rpow_nonneg hM1.le _) hv0) hC hp).1 (by rw [h6]; exact h5)
  refine le_trans (le_of_eq ?_) h7
  rw [hv, Real.mul_rpow hM0.le hN'.le, sub_eq_add_neg (1 / q) (1 / 2), Real.rpow_add hN']
  ring

/-- **The range `q < 2`.**  For every `p > 0` the averaging constant on the diagonal of the
Schatten class is at least `2^{-1/2} N^{1/q - 1/2}`. -/
theorem averagingBound_growth {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C) {N : ℕ}
    (hN : 0 < N) (H : AveragingBound p q C N) :
    (2 : ℝ) ^ (-(1 / 2) : ℝ) * (N : ℝ) ^ (1 / q - 1 / 2) ≤ C := by
  have h := averagingBound_window hp hq hC one_lt_two hN H
  rwa [show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow, one_mul] at h

/-- At `p = 2` the averaging constant on the diagonal of the Schatten class is at least
`N^{1/q - 1/2}`. -/
theorem averagingBound_growth_two {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) {N : ℕ}
    (hN : 0 < N) (H : AveragingBound 2 q C N) : (N : ℝ) ^ (1 / q - 1 / 2) ≤ C := by
  refine le_of_forall_window hC fun M hM => ?_
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have h := averagingBound_window two_pos hq hC hM hN H
  have e1 : ((M - 1) ^ (1 / 2 : ℝ)) ^ 2 = M - 1 := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hM1.le]
  have e2 : (M ^ (-(1 / 2) : ℝ)) ^ 2 = M⁻¹ := by
    rw [Real.rpow_neg hM0.le, inv_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hM0.le]
  have e3 : 1 - 1 / M = (M - 1) * M⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hM0.ne', one_mul, one_div]
  have h0 : 0 ≤ (M - 1) ^ (1 / 2 : ℝ) * M ^ (-(1 / 2) : ℝ) * (N : ℝ) ^ (1 / q - 1 / 2) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hM1.le _) (Real.rpow_nonneg hM0.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc (1 - 1 / M) * ((N : ℝ) ^ (1 / q - 1 / 2)) ^ 2
      = ((M - 1) ^ (1 / 2 : ℝ) * M ^ (-(1 / 2) : ℝ) * (N : ℝ) ^ (1 / q - 1 / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, e1, e2, e3]
    _ ≤ C ^ 2 := pow_le_pow_left₀ h0 h 2

/-- The sign attached to a Boolean. -/
def sgn (e : Bool) : ℂ := if e then 1 else -1

/-- The entries of the square function of `∑ₘ εₘ A_{hₘ} fₘ`, where `A_h f(t)` is the function
`s ↦ h^{-1/2} 1_{[t-h,t)}(s) f(s)`. -/
noncomputable def sqSum {N : ℕ} (h : Fin N → ℝ) (f : Fin N → ℝ → Fin N → ℂ) (e : Fin N → Bool)
    (t : ℝ) (n : Fin N) : ℝ :=
  Real.sqrt (∫⁻ s, ‖∑ m, sgn (e m) *
    (Ico (t - h m) t).indicator (fun s => ((h m) ^ (-(1 / 2) : ℝ) : ℝ) * f m s n) s‖ₑ ^ 2).toReal

/-- The randomised averaging inequality with `N` windows at `p = 2`, on the diagonal of the
Schatten class. -/
def RandomizedAveragingBound (q C : ℝ) (N : ℕ) : Prop :=
  ∀ h : Fin N → ℝ, (∀ m, 0 < h m) → ∀ f : Fin N → ℝ → Fin N → ℂ,
    (∀ m n, Measurable fun s => f m s n) →
    ∑ e : Fin N → Bool,
        ∫⁻ t, ENNReal.ofReal (schattenNorm q (diagonal fun n => (sqSum h f e t n : ℂ))) ^ 2 ≤
      ENNReal.ofReal C ^ 2 * ∑ e : Fin N → Bool,
        ∫⁻ t, ENNReal.ofReal (schattenNorm q (diagonal fun n => ∑ m, sgn (e m) * f m t n)) ^ 2

theorem norm_sgn (e : Bool) : ‖sgn e‖ = 1 := by unfold sgn; split_ifs <;> simp

/-- **The edge `p = 2`, `q > 2`.**  Lower bound obtained from the windows `B^{m+1}`, `B > 1`. -/
theorem randomizedAveragingBound_base {q C B : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (hB : 1 < B) {N : ℕ}
    (hN : 0 < N) (H : RandomizedAveragingBound q C N) :
    (N : ℝ) * (1 - 1 / B) ≤ (C * (N : ℝ) ^ (1 / q)) ^ 2 := by
  have hB0 : 0 < B := by linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set h : Fin N → ℝ := fun m => B ^ ((m : ℕ) + 1) with hh
  set f : Fin N → ℝ → Fin N → ℂ := fun m s n =>
    if n = m then (Ico (0 : ℝ) 1).indicator (fun _ => 1) s else 0 with hf
  have hfm : ∀ m n, Measurable fun s => f m s n := by
    intro m n
    by_cases hmn : n = m
    · simp only [hf, hmn, ite_true]; exact measurable_const.indicator measurableSet_Ico
    · simp only [hf, hmn, ite_false]; exact measurable_const
  have h0 := H h (fun m => by positivity) f hfm
  -- the input
  have hin : ∀ e : Fin N → Bool, ∫⁻ t, ENNReal.ofReal (schattenNorm q
      (diagonal fun n => ∑ m, sgn (e m) * f m t n)) ^ 2 =
      ENNReal.ofReal ((N : ℝ) ^ (1 / q)) ^ 2 := by
    intro e
    have h1 : ∀ t, ENNReal.ofReal (schattenNorm q
        (diagonal fun n => ∑ m, sgn (e m) * f m t n)) ^ 2 =
        (Ico (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal ((N : ℝ) ^ (1 / q)) ^ 2) t := by
      intro t
      have h2 : ∀ n, ∑ m, sgn (e m) * f m t n =
          sgn (e n) * (Ico (0 : ℝ) 1).indicator (fun _ => 1) t := by
        intro n; simp [hf]
      simp only [schattenNorm_diagonal, h2, norm_mul, norm_sgn, one_mul]
      by_cases ht : t ∈ Ico (0 : ℝ) 1
      · simp only [indicator_of_mem ht, norm_one, Real.one_rpow, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      · simp only [indicator_of_notMem ht, norm_zero, Real.zero_rpow hq.ne',
          Finset.sum_const_zero, Real.zero_rpow (one_div_ne_zero hq.ne'), ENNReal.ofReal_zero]
        norm_num
    simp only [h1]
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
    simp
  -- the output
  have hentry : ∀ (e : Fin N → Bool) (k : Fin N), ∀ t ∈ Ico (B ^ (k : ℕ)) (B ^ ((k : ℕ) + 1)),
      sqSum h f e t k = Real.sqrt (B ^ ((k : ℕ) + 1))⁻¹ := by
    intro e k t ht
    have ht1 : (1 : ℝ) ≤ t := (one_le_pow₀ hB.le).trans ht.1
    unfold sqSum
    congr 1
    have h2 : ∀ s, ‖∑ m, sgn (e m) * (Ico (t - h m) t).indicator
        (fun s => ((h m) ^ (-(1 / 2) : ℝ) : ℝ) * f m s k) s‖ₑ ^ 2 =
        (Ico (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (B ^ ((k : ℕ) + 1))⁻¹) s := by
      intro s
      have h3 : ∑ m, sgn (e m) * (Ico (t - h m) t).indicator
          (fun s => ((h m) ^ (-(1 / 2) : ℝ) : ℝ) * f m s k) s =
          sgn (e k) * (Ico (0 : ℝ) 1).indicator (fun _ => (((h k) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) s := by
        rw [Finset.sum_eq_single k]
        · congr 1
          by_cases hs : s ∈ Ico (0 : ℝ) 1
          · have hs' : s ∈ Ico (t - h k) t :=
              ⟨by simp only [hh]; linarith [hs.1, ht.2], by linarith [hs.2]⟩
            simp only [indicator_of_mem hs', indicator_of_mem hs, hf, ite_true, mul_one]
          · have h0' : f k s k = 0 := by
              simp only [hf, ite_true]; exact indicator_of_notMem hs _
            rw [indicator_of_notMem hs]
            simp only [indicator_apply, h0', mul_zero, ite_self]
        · intro m _ hmk
          simp [indicator, hf, hmk.symm]
        · simp
      rw [h3]
      by_cases hs : s ∈ Ico (0 : ℝ) 1
      · simp only [indicator_of_mem hs]
        have h4 : (0 : ℝ) < h k := by simp only [hh]; positivity
        rw [← ofReal_norm, norm_mul, norm_sgn, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul h4.le]
        norm_num [Real.rpow_neg_one, hh]
      · simp [indicator_of_notMem hs]
    simp only [h2]
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
    simp only [sub_zero, ENNReal.ofReal_one, mul_one]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin N =>
      Ico (B ^ (k : ℕ)) (B ^ ((k : ℕ) + 1))) := by
    have key : ∀ i j : Fin N, i < j → Disjoint (Ico (B ^ (i : ℕ)) (B ^ ((i : ℕ) + 1)))
        (Ico (B ^ (j : ℕ)) (B ^ ((j : ℕ) + 1))) := fun i j hij =>
      Set.disjoint_left.2 fun x hx hy => absurd (hx.2.trans_le
        ((pow_le_pow_right₀ hB.le (Nat.succ_le_of_lt hij)).trans hy.1)) (lt_irrefl _)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact key i j h1
    · exact (key j i h1).symm
  have hout : ∀ e : Fin N → Bool, (N : ℝ≥0∞) * ENNReal.ofReal (1 - 1 / B) ≤
      ∫⁻ t, ENNReal.ofReal (schattenNorm q (diagonal fun n => (sqSum h f e t n : ℂ))) ^ 2 := by
    intro e
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 - 1 / B) = ∑ k : Fin N, ENNReal.ofReal (1 - 1 / B) := by simp
      _ ≤ ∑ k : Fin N, ∫⁻ t in Ico (B ^ (k : ℕ)) (B ^ ((k : ℕ) + 1)),
            ENNReal.ofReal (schattenNorm q (diagonal fun n => (sqSum h f e t n : ℂ))) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc ENNReal.ofReal (1 - 1 / B)
              = ∫⁻ _ in Ico (B ^ (k : ℕ)) (B ^ ((k : ℕ) + 1)),
                  ENNReal.ofReal (B ^ ((k : ℕ) + 1))⁻¹ := by
                rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have h5 : B ^ (k : ℕ) ≠ 0 := by positivity
                have h6 : B ^ ((k : ℕ) + 1) ≠ 0 := by positivity
                rw [mul_sub, inv_mul_cancel₀ h6, pow_succ, _root_.mul_inv_rev, mul_assoc,
                  inv_mul_cancel₀ h5, mul_one, one_div]
            _ ≤ _ := by
                refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
                rw [← ENNReal.ofReal_pow (by
                  rw [schattenNorm_diagonal]; positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                have h5 : Real.sqrt (B ^ ((k : ℕ) + 1))⁻¹ ≤
                    schattenNorm q (diagonal fun n => (sqSum h f e t n : ℂ)) := by
                  rw [schattenNorm_diagonal, ← hentry e k t ht]
                  have h6 : 0 ≤ sqSum h f e t k := Real.sqrt_nonneg _
                  have h7 : sqSum h f e t k ^ q ≤ ∑ i, ‖(sqSum h f e t i : ℂ)‖ ^ q := by
                    have := Finset.single_le_sum (f := fun i => ‖(sqSum h f e t i : ℂ)‖ ^ q)
                      (fun i _ => by positivity) (Finset.mem_univ k)
                    simpa only [Complex.norm_real, Real.norm_of_nonneg h6] using this
                  calc sqSum h f e t k = (sqSum h f e t k ^ q) ^ (1 / q) := by
                        rw [← Real.rpow_mul h6, mul_one_div_cancel hq.ne', Real.rpow_one]
                    _ ≤ _ := Real.rpow_le_rpow (by positivity) h7 (by positivity)
                calc (B ^ ((k : ℕ) + 1))⁻¹
                    = Real.sqrt (B ^ ((k : ℕ) + 1))⁻¹ ^ 2 := by
                      rw [Real.sq_sqrt (by positivity)]
                  _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
      _ = ∫⁻ t in ⋃ k : Fin N, Ico (B ^ (k : ℕ)) (B ^ ((k : ℕ) + 1)),
            ENNReal.ofReal (schattenNorm q (diagonal fun n => (sqSum h f e t n : ℂ))) ^ 2 := by
          rw [lintegral_iUnion (fun _ => measurableSet_Ico) hdisj, tsum_fintype]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hsum := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hout e).trans h0
  simp only [hin, Finset.sum_const, nsmul_eq_mul] at hsum
  set c : ℝ≥0∞ := ((Finset.univ : Finset (Fin N → Bool)).card : ℝ≥0∞) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; exact_mod_cast Finset.card_ne_zero_of_mem (Finset.mem_univ fun _ => true)
  have hct : c ≠ ⊤ := ENNReal.natCast_ne_top _
  have h6 : (N : ℝ≥0∞) * ENNReal.ofReal (1 - 1 / B) ≤
      ENNReal.ofReal C ^ 2 * ENNReal.ofReal ((N : ℝ) ^ (1 / q)) ^ 2 := by
    have := mul_le_mul_right hsum c⁻¹
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul] at this
    refine this.trans (le_of_eq ?_)
    calc _ = c⁻¹ * c * (ENNReal.ofReal C ^ 2 * ENNReal.ofReal ((N : ℝ) ^ (1 / q)) ^ 2) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hc0 hct, one_mul]
  have hpos : 0 ≤ C * (N : ℝ) ^ (1 / q) := by positivity
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [ENNReal.ofReal_mul hN'.le, ENNReal.ofReal_natCast, ENNReal.ofReal_pow hpos,
    ENNReal.ofReal_mul hC, mul_pow]
  exact h6

/-- **The edge `p = 2`, `q > 2`.**  The randomised averaging constant with `N` windows is at least
`N^{1/2 - 1/q}`. -/
theorem randomizedAveragingBound_growth {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) {N : ℕ} (hN : 0 < N)
    (H : RandomizedAveragingBound q C N) : (N : ℝ) ^ (1 / 2 - 1 / q) ≤ C := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNq : 0 < (N : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos hN' _
  have h8 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ C * (N : ℝ) ^ (1 / q) := by
    refine le_of_forall_window (by positivity) fun B hB => ?_
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hN'.le, mul_comm]
    exact randomizedAveragingBound_base hq hC hB hN H
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h8) hNq
  rw [← Real.rpow_add hN']
  congr 1; ring

/-- Averaging over the window preserves the integral. -/
theorem lintegral_pastAvg {h : ℝ} (hh : 0 < h) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, pastAvg (fun _ _ => 1) h F t = ∫⁻ s, F s := by
  have hset : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ico (q.1 - h) q.1} :=
    (measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_lt measurable_snd
      measurable_fst)
  have hm : Measurable (Function.uncurry fun t s : ℝ =>
      {q : ℝ × ℝ | q.2 ∈ Ico (q.1 - h) q.1}.indicator (fun q => F q.2) (t, s)) :=
    (hF.comp measurable_snd).indicator hset
  have hh0 : ENNReal.ofReal h ≠ 0 := by simpa using hh
  have e : ∀ t, pastAvg (fun _ _ => 1) h F t = (ENNReal.ofReal h)⁻¹ *
      ∫⁻ s, {q : ℝ × ℝ | q.2 ∈ Ico (q.1 - h) q.1}.indicator (fun q => F q.2) (t, s) := by
    intro t
    unfold pastAvg
    simp only [one_mul]
    rw [← lintegral_indicator measurableSet_Ico]
    rfl
  have hm1 : Measurable fun t : ℝ => ∫⁻ s,
      {q : ℝ × ℝ | q.2 ∈ Ico (q.1 - h) q.1}.indicator (fun q => F q.2) (t, s) :=
    Measurable.lintegral_prod_right' (ν := volume) hm
  simp only [e]
  rw [lintegral_const_mul _ hm1,
    lintegral_lintegral_swap hm.aemeasurable]
  have e2 : ∀ s, ∫⁻ t, {q : ℝ × ℝ | q.2 ∈ Ico (q.1 - h) q.1}.indicator (fun q => F q.2) (t, s) =
      ENNReal.ofReal h * F s := by
    intro s
    have e3 : ∀ t, {q : ℝ × ℝ | q.2 ∈ Ico (q.1 - h) q.1}.indicator (fun q => F q.2) (t, s) =
        (Ioc s (s + h)).indicator (fun _ => F s) t := by
      intro t
      have : s ∈ Ico (t - h) t ↔ t ∈ Ioc s (s + h) := by
        simp only [mem_Ico, mem_Ioc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      simp only [indicator, mem_ofPred_eq, this]
    simp only [e3]
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
      add_sub_cancel_left, mul_comm]
  simp only [e2]
  rw [lintegral_const_mul _ hF, ← mul_assoc, ENNReal.inv_mul_cancel hh0 ENNReal.ofReal_ne_top,
    one_mul]

/-- **The Hilbert--Schmidt case.**  For matrix-valued `f` the averages preserve the integral of the
square of the Schatten `2`-norm. -/
theorem hilbertSchmidt_isometry {N : ℕ} {h : ℝ} (hh : 0 < h) {f : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ i j, Measurable fun t => f t i j) :
    ∫⁻ t, pastAvg (fun _ _ => 1) h (fun s => ENNReal.ofReal (schattenNorm 2 (f s) ^ 2)) t =
      ∫⁻ t, ENNReal.ofReal (schattenNorm 2 (f t) ^ 2) := by
  refine lintegral_pastAvg hh ?_
  simp only [schattenNorm_two]
  refine ENNReal.measurable_ofReal.comp ?_
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hf i j).norm.pow_const 2

end CausalStochastic
