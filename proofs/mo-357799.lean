import OMAStatements.S_mo_357799
open Complex

namespace MO357799

open OMA.S_mo_357799

lemma f_cont (T N : ℝ) : Continuous (f T N) := by
  unfold f; fun_prop

lemma f_piece1 {T N t : ℝ} (hT : 0 < T) (hN : 0 < N) (h1 : -N ≤ t) (h2 : t ≤ 0) :
    f T N t = (t + N) / N := by
  have a0 : 0 ≤ (t + N) / N := div_nonneg (by linarith) hN.le
  have a1 : (t + N) / N ≤ 1 := (div_le_one hN).2 (by linarith)
  have a2 : (t + N) / N ≤ (T + N - t) / N := div_le_div_of_nonneg_right (by linarith) hN.le
  unfold f
  rw [min_eq_left a2, min_eq_right a1, max_eq_right a0]

lemma f_piece2 {T N t : ℝ} (hT : 0 < T) (hN : 0 < N) (h1 : 0 ≤ t) (h2 : t ≤ T) :
    f T N t = 1 := by
  have a1 : 1 ≤ (t + N) / N := (le_div_iff₀ hN).2 (by linarith)
  have a2 : 1 ≤ (T + N - t) / N := (le_div_iff₀ hN).2 (by linarith)
  unfold f
  rw [min_eq_left (le_min a1 a2), max_eq_right zero_le_one]

lemma f_piece3 {T N t : ℝ} (hT : 0 < T) (hN : 0 < N) (h1 : T ≤ t) (h2 : t ≤ T + N) :
    f T N t = (T + N - t) / N := by
  have a0 : 0 ≤ (T + N - t) / N := div_nonneg (by linarith) hN.le
  have a1 : (T + N - t) / N ≤ 1 := (div_le_one hN).2 (by linarith)
  have a2 : (T + N - t) / N ≤ (t + N) / N := div_le_div_of_nonneg_right (by linarith) hN.le
  unfold f
  rw [min_eq_right a2, min_eq_right a1, max_eq_right a0]

lemma f_zero {T N t : ℝ} (hT : 0 < T) (hN : 0 < N) (h : t ∉ Set.Ioo (-N) (T + N)) :
    f T N t = 0 := by
  unfold f
  simp only [Set.mem_Ioo, not_and_or, not_lt] at h
  apply max_eq_left
  rcases h with h | h
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le))

/-- antiderivative of `(α t + β) e^{c t}` -/
lemma hasDeriv_aff (α β : ℂ) {c : ℂ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (α * s + β) * exp (c * s) / c - α * exp (c * s) / c ^ 2)
      ((α * t + β) * exp (c * t)) t := by
  have he : HasDerivAt (fun s : ℝ => exp (c * s)) (exp (c * t) * c) t := by
    have := ((hasDerivAt_id (t : ℂ)).const_mul c).cexp
    simpa using this.comp_ofReal
  have hl : HasDerivAt (fun s : ℝ => α * (s : ℂ) + β) α t := by
    have := ((hasDerivAt_id (t : ℂ)).const_mul α).add_const β
    simpa using this.comp_ofReal
  have := ((hl.mul he).div_const c).sub ((he.const_mul α).div_const (c ^ 2))
  refine this.congr_deriv ?_
  field_simp
  ring


lemma piece {a b : ℝ} (hab : a ≤ b) (α β : ℂ) {c : ℂ} (hc : c ≠ 0) (g : ℝ → ℂ)
    (hg : ∀ t, a ≤ t → t ≤ b → g t = (α * t + β) * exp (c * t)) :
    ∫ t in a..b, g t =
      ((α * b + β) * exp (c * b) / c - α * exp (c * b) / c ^ 2) -
      ((α * a + β) * exp (c * a) / c - α * exp (c * a) / c ^ 2) := by
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => (α * t + β) * exp (c * t))]
  · apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDeriv_aff α β hc t)
    apply Continuous.intervalIntegrable
    fun_prop
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hg t ht.1 ht.2

end MO357799

open OMA.S_mo_357799 MO357799 in
theorem OMA.solution : type_of% @OMA.S_mo_357799.main := by
  refine ⟨4, fun T N x hT hN hx => ?_⟩
  have hL : 0 < Real.log x := Real.log_pos hx
  set L := Real.log x with hLdef
  set c : ℂ := (L : ℂ) * I with hcdef
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hL.ne') I_ne_zero
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
  have hpow : ∀ t : ℝ, (x : ℂ) ^ (I * t) = exp (c * t) := by
    intro t
    rw [cpow_def_of_ne_zero hx0, ← ofReal_log (by linarith)]
    congr 1; rw [hcdef, hLdef]; ring
  have hn : ∀ t : ℝ, ‖exp (c * t)‖ = 1 := by
    intro t
    have : c * t = ((L * t : ℝ) : ℂ) * I := by rw [hcdef]; push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  set g : ℝ → ℂ := fun t => (f T N t : ℂ) * exp (c * t) with hgdef
  have hfun : (fun t : ℝ => (f T N t : ℂ) * (x : ℂ) ^ (I * t)) = g := by
    funext t; rw [hpow]
  rw [hfun]
  have hg : Continuous g := by
    rw [hgdef]
    have := f_cont T N
    fun_prop
  have hsupp : Function.support g ⊆ Set.Ioc (-N) (T + N) := by
    intro t ht
    by_contra hcon
    apply ht
    have : t ∉ Set.Ioo (-N) (T + N) := fun h => hcon (Set.Ioo_subset_Ioc_self h)
    simp [hgdef, f_zero hT hN this]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := T)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [piece (by linarith) (1 / N) 1 hc g (fun t h1 h2 => by
        simp only [hgdef, f_piece1 hT hN h1 h2]; push_cast; field_simp),
      piece hT.le 0 1 hc g (fun t h1 h2 => by
        simp only [hgdef, f_piece2 hT hN h1 h2]; push_cast; ring),
      piece (by linarith) (-1 / N) ((T + N) / N) hc g (fun t h1 h2 => by
        simp only [hgdef, f_piece3 hT hN h1 h2]; push_cast; field_simp; ring)]
  have key : ((1 / (N : ℂ) * (0 : ℝ) + 1) * exp (c * (0 : ℝ)) / c -
        1 / (N : ℂ) * exp (c * (0 : ℝ)) / c ^ 2 -
        ((1 / (N : ℂ) * ((-N : ℝ) : ℂ) + 1) * exp (c * ((-N : ℝ) : ℂ)) / c -
          1 / (N : ℂ) * exp (c * ((-N : ℝ) : ℂ)) / c ^ 2)) +
      (((0 : ℂ) * (T : ℂ) + 1) * exp (c * T) / c - 0 * exp (c * T) / c ^ 2 -
        ((0 * ((0 : ℝ) : ℂ) + 1) * exp (c * ((0 : ℝ) : ℂ)) / c -
          0 * exp (c * ((0 : ℝ) : ℂ)) / c ^ 2)) +
      ((-1 / (N : ℂ) * ((T + N : ℝ) : ℂ) + (T + N) / N) * exp (c * ((T + N : ℝ) : ℂ)) / c -
          -1 / (N : ℂ) * exp (c * ((T + N : ℝ) : ℂ)) / c ^ 2 -
        ((-1 / (N : ℂ) * (T : ℂ) + (T + N) / N) * exp (c * T) / c -
          -1 / (N : ℂ) * exp (c * T) / c ^ 2)) =
      (exp (c * ((-N : ℝ) : ℂ)) - 1 + exp (c * ((T + N : ℝ) : ℂ)) -
        exp (c * T)) / ((N : ℂ) * c ^ 2) := by
    simp only [ofReal_zero, mul_zero, exp_zero]
    push_cast
    field_simp
    ring
  rw [← add_assoc, key]
  have hcn : ‖c‖ = L := by
    rw [hcdef, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hL.le]
  have hden : ‖(N : ℂ) * c ^ 2‖ = N * L ^ 2 := by
    rw [norm_mul, norm_pow, hcn, norm_real, Real.norm_of_nonneg hN.le]
  rw [norm_div, hden]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc ‖exp (c * ((-N : ℝ) : ℂ)) - 1 + exp (c * ((T + N : ℝ) : ℂ)) -
        exp (c * T)‖
      ≤ ‖exp (c * ((-N : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ + ‖exp (c * ((T + N : ℝ) : ℂ))‖ +
        ‖exp (c * T)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ = 4 := by rw [hn, hn, hn, norm_one]; norm_num
