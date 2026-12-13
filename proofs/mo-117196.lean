import OMAStatements.S_mo_117196
open Complex

open CategoryTheory AlgebraicTopology OMA.S_mo_117196

theorem OMA.solution : type_of% @OMA.S_mo_117196.main := by
  intro g b χ
  let Φ : TopCat.of (DualTorus g) ⟶ TopCat.of (DualTorus g) :=
    TopCat.ofHom ⟨fun x => χ * x, continuous_const.mul continuous_id⟩
  refine ⟨Φ, ?_, ?_⟩
  · intro x j
    change (↑(χ j * x j) : ℂ) = _
    rw [Circle.coe_mul]
    unfold sliceCharacter
    rw [mul_assoc, ← exp_add]
    congr 1
    have hi : (dualCoordinate b x j).im = (x j : ℂ).arg / (2 * Real.pi) := by
      simp only [dualCoordinate, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
    have he : (Real.pi : ℂ) * dualCoordinate b x j +
        (-Real.pi : ℂ) * star (dualCoordinate b x j) =
        ((x j : ℂ).arg : ℂ) * I := by
      apply ext <;> simp [mul_re, mul_im, hi] <;>
        field_simp [Real.pi_ne_zero] <;> ring
    rw [he, ← Circle.coe_exp, Circle.exp_arg]
  · let T := TopCat.of (DualTorus g)
    let H : TopCat.Homotopy (𝟙 T) Φ :=
      { toFun := fun p j => Circle.exp ((p.1 : ℝ) * (χ j : ℂ).arg) * p.2 j
        continuous_toFun := by apply continuous_pi; intro j; fun_prop
        map_zero_left := by intro x; ext j; simp
        map_one_left := by intro x; funext j; simp [Φ] }
    have h := H.congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) 1
    simpa [integralChains] using h.symm
