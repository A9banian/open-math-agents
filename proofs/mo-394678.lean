import OMAStatements.S_mo_394678
open Real

theorem OMA.solution : type_of% @OMA.S_mo_394678.main := by
  intro x q φ hq hqx hφ
  have hqpos : 0 < q := by linarith
  have hx1 : 1 < x := lt_trans hq hqx
  have hxpos : 0 < x := by linarith
  have hlx : log x ≠ 0 := (log_pos hx1).ne'
  have hlq : log q < log x := log_lt_log hqpos hqx
  have hsub : log x - log q ≠ 0 := sub_ne_zero.mpr hlq.ne'
  have hsub1 : 1 - log q / log x ≠ 0 := by
    intro h
    apply hsub
    have h1 : log q / log x = 1 := by linarith
    have h2 : log q = log x := (div_eq_one_iff_eq hlx).mp h1
    exact sub_eq_zero.mpr h2.symm
  rw [log_div hxpos.ne' hqpos.ne']
  field_simp [hφ, hlx, hsub, hsub1]
