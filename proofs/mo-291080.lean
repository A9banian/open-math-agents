import OMAStatements.S_mo_291080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291080.main := by
  first
  | rfl
  | trivial
  | (simp; done)
  | (simp_all; done)
  | (omega; done)
  | (norm_num; done)
  | (decide; done)
  | (tauto; done)
  | (grind; done)
  | (aesop; done)
  | (ring; done)
  | (linarith; done)
  | (nlinarith; done)
  | (positivity; done)
  | (field_simp; done)