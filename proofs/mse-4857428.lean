import OMAStatements.S_mse_4857428
open Complex

open Filter
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mse_4857428.main := by
  intro z θ hz hw
  dsimp only
  let w := exp ((θ : ℂ) * I) * z
  change Tendsto (fun n : ℕ =>
    ((n : ℂ) ^ w / (n : ℂ) ^ z) *
      (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) /
      (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))))
    atTop (𝓝 (Gamma w / Gamma z))
  refine ((GammaSeq_tendsto_Gamma w).div
    (GammaSeq_tendsto_Gamma z) (Gamma_ne_zero hz)).congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpz : (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by simpa [add_eq_zero_iff_eq_neg] using hz j
  have hpw : (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by simpa [add_eq_zero_iff_eq_neg] using hw j
  have hnz : (n : ℂ) ^ z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn')
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  dsimp [GammaSeq]
  field_simp
