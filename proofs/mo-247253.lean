import OMAStatements.S_mo_247253
open Complex

theorem OMA.solution : type_of% @OMA.S_mo_247253.main := by
  constructor
  · exact ofReal_injective
  constructor
  · refine ⟨I, I_ne_zero, ?_⟩
    norm_num [I_sq]
  · rintro ⟨v, _, hv⟩
    have hs : 0 ≤ v ^ 2 := sq_nonneg v
    nlinarith
