import OMAStatements.S_mo_248118
open Finset
open Function

theorem OMA.mo248118_sum_update {m a : ℕ} (i : Fin m) (g : (Fin m → Fin a) → ℝ) :
    ∑ x : Fin m → Fin a, ∑ t : Fin a, g (update x i t) = (a : ℝ) * ∑ x, g x := by
  classical
  let eq := Equiv.piSplitAt i (fun _ : Fin m => Fin a)
  have key : ∀ (s t : Fin a) (w : {j // j ≠ i} → Fin a),
      update (eq.symm (s, w)) i t = eq.symm (t, w) := by
    intro s t w
    funext k
    by_cases hk : k = i
    · subst hk; simp [eq, Equiv.piSplitAt_symm_apply]
    · simp [eq, Equiv.piSplitAt_symm_apply, hk]
  have e1 : ∑ x : Fin m → Fin a, ∑ t : Fin a, g (update x i t)
      = ∑ p : Fin a × ({j // j ≠ i} → Fin a), ∑ t : Fin a, g (update (eq.symm p) i t) :=
    Fintype.sum_equiv eq _ _ (fun x => by simp)
  have e2 : ∑ x : Fin m → Fin a, g x = ∑ p : Fin a × ({j // j ≠ i} → Fin a), g (eq.symm p) :=
    Fintype.sum_equiv eq _ _ (fun x => by simp)
  rw [e1, e2, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [key]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  exact sum_comm

theorem OMA.mo248118_zero {n m a : ℕ} (ha : 0 < a) (L : (Fin n → Fin a) → ℝ)
    (hL : OMA.S_mo_248118.uniformDeletions L) (e e' : Fin n ↪ Fin m) (j : Fin n)
    (hj : ∀ k, e k ≠ e' j) :
    ∑ x : Fin m → Fin a, (L (x ∘ e) - 1) * (L (x ∘ e') - 1) = 0 := by
  classical
  have h1 : ∑ x : Fin m → Fin a, ∑ t : Fin a,
      (L ((update x (e' j) t) ∘ e) - 1) * (L ((update x (e' j) t) ∘ e') - 1)
      = (a : ℝ) * ∑ x : Fin m → Fin a, (L (x ∘ e) - 1) * (L (x ∘ e') - 1) :=
    OMA.mo248118_sum_update (e' j) (fun x : Fin m → Fin a => (L (x ∘ e) - 1) * (L (x ∘ e') - 1))
  have h2 : ∀ x : Fin m → Fin a, ∑ t : Fin a,
      (L ((update x (e' j) t) ∘ e) - 1) * (L ((update x (e' j) t) ∘ e') - 1) = 0 := by
    intro x
    have he : ∀ t, (update x (e' j) t) ∘ e = x ∘ e := by
      intro t; funext k; simp [comp, update_of_ne (hj k)]
    have he' : ∀ t, (update x (e' j) t) ∘ e' = update (x ∘ e') j t := by
      intro t; funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [comp, update_of_ne hk, update_of_ne (e'.injective.ne hk)]
    simp only [he, he']
    rw [← mul_sum, sum_sub_distrib, hL j (x ∘ e')]
    simp
  rw [sum_congr rfl (fun x _ => h2 x), sum_const_zero] at h1
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  exact (mul_eq_zero.mp h1.symm).resolve_left ha'

theorem OMA.mo248118_card {n m : ℕ} (hn : 0 < n) (e : Fin n ↪ Fin m) :
    ((univ : Finset (Fin n ↪ Fin m)).filter (fun e' => ∀ j, ∃ k, e k = e' j)).card ≤ n ^ n := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := card_le_card_of_injOn (s := (univ : Finset (Fin n ↪ Fin m)).filter
      (fun e' => ∀ j, ∃ k, e k = e' j)) (t := (univ : Finset (Fin n → Fin n)))
      (fun e' => invFun e ∘ e') (fun _ _ => mem_coe.mpr (mem_univ _)) (by
        intro e1 h1 e2 h2 heq
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h1 h2
        ext j
        have hj := congrFun heq j
        simp only [comp] at hj
        rw [← invFun_eq (h1 j), ← invFun_eq (h2 j), hj])
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_248118.main := by
  classical
  refine ⟨4, by norm_num, ?_⟩
  intro C r
  refine ⟨C ^ 2 + 2 * r + 2, by omega, ?_⟩
  intro n hn a ha1 haC L hL0 hL
  have hn2 : 2 ≤ n := by omega
  have hapos : (0:ℝ) < a := by exact_mod_cast ha1
  have ha1R : (1:ℝ) ≤ a := by exact_mod_cast ha1
  have hLle : ∀ y, L y ≤ a := by
    intro y
    have h := hL ⟨0, by omega⟩ y
    have h2 : L y ≤ ∑ t : Fin a, L (update y ⟨0, by omega⟩ t) := by
      have := single_le_sum (f := fun t => L (update y ⟨0, by omega⟩ t))
        (fun t _ => hL0 _) (mem_univ (y ⟨0, by omega⟩))
      simpa using this
    rw [h] at h2
    simpa using h2
  have hM : ∀ y, |L y - 1| ≤ a := by
    intro y
    have h1 := hL0 y
    have h2 := hLle y
    rw [abs_le]; constructor <;> linarith
  have hprod : ∀ u v, (L u - 1) * (L v - 1) ≤ (a:ℝ) ^ 2 := by
    intro u v
    calc (L u - 1) * (L v - 1) ≤ |(L u - 1) * (L v - 1)| := le_abs_self _
      _ = |L u - 1| * |L v - 1| := abs_mul _ _
      _ ≤ (a:ℝ) * a := mul_le_mul (hM u) (hM v) (abs_nonneg _) hapos.le
      _ = (a:ℝ) ^ 2 := by ring
  have hcardE : Fintype.card (Fin n ↪ Fin (n ^ 4)) = (n ^ 4).descFactorial n := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hbigN : n ^ n * a ^ 2 * n ^ (2 * r) ≤ Fintype.card (Fin n ↪ Fin (n ^ 4)) := by
    rw [hcardE]
    have h1 : a ^ 2 ≤ n ^ n := by
      calc a ^ 2 ≤ (C ^ n) ^ 2 := Nat.pow_le_pow_left haC 2
        _ = (C ^ 2) ^ n := by ring
        _ ≤ n ^ n := Nat.pow_le_pow_left (by omega) n
    have h2 : n ^ (2 * r) ≤ n ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n ^ 3 ≤ n ^ 4 + 1 - n := by
      have h4 : n ≤ n ^ 3 := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h5 : 2 * n ^ 3 ≤ n ^ 4 := by
        calc 2 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hn2
          _ = n ^ 4 := by ring
      omega
    calc n ^ n * a ^ 2 * n ^ (2 * r) ≤ n ^ n * n ^ n * n ^ n := by
          gcongr
      _ = (n ^ 3) ^ n := by ring
      _ ≤ (n ^ 4 + 1 - n) ^ n := Nat.pow_le_pow_left h3 n
      _ ≤ (n ^ 4).descFactorial n := Nat.pow_sub_le_descFactorial (n ^ 4) n
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbigR : (n:ℝ) ^ n * (a:ℝ) ^ 2 * (n:ℝ) ^ (2 * r) ≤ (Fintype.card (Fin n ↪ Fin (n ^ 4)) : ℝ) := by
    exact_mod_cast hbigN
  have hEpos : (0:ℝ) < (Fintype.card (Fin n ↪ Fin (n ^ 4)) : ℝ) :=
    lt_of_lt_of_le (by positivity) hbigR
  have hXpos : (0:ℝ) < (Fintype.card (Fin (n ^ 4) → Fin a) : ℝ) := by
    have : Nonempty (Fin (n ^ 4) → Fin a) := ⟨fun _ => ⟨0, ha1⟩⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin (n ^ 4) → Fin a))
  set cE : ℝ := (Fintype.card (Fin n ↪ Fin (n ^ 4)) : ℝ) with hcE
  set cX : ℝ := (Fintype.card (Fin (n ^ 4) → Fin a) : ℝ) with hcX
  set S : (Fin (n ^ 4) → Fin a) → ℝ := fun x => ∑ e : Fin n ↪ Fin (n ^ 4), (L (x ∘ e) - 1) with hS
  have hSx : ∀ x : Fin (n ^ 4) → Fin a,
      (∑ e : Fin n ↪ Fin (n ^ 4), L (x ∘ e)) / cE - 1 = S x / cE := by
    intro x
    rw [div_sub_one hEpos.ne']
    congr 1
    simp only [hS, hcE, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hinner : ∀ e : Fin n ↪ Fin (n ^ 4),
      ∑ e' : Fin n ↪ Fin (n ^ 4), ∑ x : Fin (n ^ 4) → Fin a, (L (x ∘ e) - 1) * (L (x ∘ e') - 1)
        ≤ (n:ℝ) ^ n * (cX * (a:ℝ) ^ 2) := by
    intro e
    calc ∑ e' : Fin n ↪ Fin (n ^ 4), ∑ x : Fin (n ^ 4) → Fin a, (L (x ∘ e) - 1) * (L (x ∘ e') - 1)
        ≤ ∑ e' : Fin n ↪ Fin (n ^ 4), (if (∀ j, ∃ k, e k = e' j) then cX * (a:ℝ) ^ 2 else 0) := by
          apply sum_le_sum
          intro e' _
          split_ifs with hg
          · calc ∑ x : Fin (n ^ 4) → Fin a, (L (x ∘ e) - 1) * (L (x ∘ e') - 1)
                ≤ ∑ x : Fin (n ^ 4) → Fin a, (a:ℝ) ^ 2 := sum_le_sum (fun x _ => hprod _ _)
              _ = cX * (a:ℝ) ^ 2 := by
                rw [sum_const, card_univ, nsmul_eq_mul]
          · push_neg at hg
            obtain ⟨j, hj⟩ := hg
            rw [OMA.mo248118_zero ha1 L hL e e' j hj]
      _ = (((univ : Finset (Fin n ↪ Fin (n ^ 4))).filter
              (fun e' => ∀ j, ∃ k, e k = e' j)).card : ℝ) * (cX * (a:ℝ) ^ 2) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ (n:ℝ) ^ n * (cX * (a:ℝ) ^ 2) := by
          gcongr
          exact_mod_cast OMA.mo248118_card (by omega) e
  have hsq : ∑ x : Fin (n ^ 4) → Fin a, (S x) ^ 2 ≤ cE * ((n:ℝ) ^ n * (cX * (a:ℝ) ^ 2)) := by
    have hexp : ∑ x : Fin (n ^ 4) → Fin a, (S x) ^ 2 =
        ∑ e : Fin n ↪ Fin (n ^ 4), ∑ e' : Fin n ↪ Fin (n ^ 4),
          ∑ x : Fin (n ^ 4) → Fin a, (L (x ∘ e) - 1) * (L (x ∘ e') - 1) := by
      simp only [hS, sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun e _ => sum_comm)
    rw [hexp]
    calc ∑ e : Fin n ↪ Fin (n ^ 4), ∑ e' : Fin n ↪ Fin (n ^ 4),
          ∑ x : Fin (n ^ 4) → Fin a, (L (x ∘ e) - 1) * (L (x ∘ e') - 1)
        ≤ ∑ e : Fin n ↪ Fin (n ^ 4), (n:ℝ) ^ n * (cX * (a:ℝ) ^ 2) :=
          sum_le_sum (fun e _ => hinner e)
      _ = cE * ((n:ℝ) ^ n * (cX * (a:ℝ) ^ 2)) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
  set A : ℝ := ∑ x : Fin (n ^ 4) → Fin a, |S x| with hA
  have hA0 : 0 ≤ A := sum_nonneg (fun x _ => abs_nonneg _)
  have hCS : A ^ 2 ≤ cX * ∑ x : Fin (n ^ 4) → Fin a, (S x) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (n ^ 4) → Fin a)))
      (f := fun x => |S x|)
    simp only [sq_abs, card_univ] at this
    exact this
  have hA2 : A ^ 2 ≤ (cX * cE / (n:ℝ) ^ r) ^ 2 := by
    have hnr : (0:ℝ) < (n:ℝ) ^ (2 * r) := by positivity
    have hk : (n:ℝ) ^ n * (a:ℝ) ^ 2 ≤ cE / (n:ℝ) ^ (2 * r) := by
      rw [le_div_iff₀ hnr]; linarith [hbigR]
    calc A ^ 2 ≤ cX * (cE * ((n:ℝ) ^ n * (cX * (a:ℝ) ^ 2))) :=
          le_trans hCS (mul_le_mul_of_nonneg_left hsq hXpos.le)
      _ = cX ^ 2 * cE * ((n:ℝ) ^ n * (a:ℝ) ^ 2) := by ring
      _ ≤ cX ^ 2 * cE * (cE / (n:ℝ) ^ (2 * r)) := by gcongr
      _ = (cX * cE / (n:ℝ) ^ r) ^ 2 := by
          rw [pow_mul]; field_simp; ring
  have hAle : A ≤ cX * cE / (n:ℝ) ^ r :=
    (abs_le_of_sq_le_sq' hA2 (by positivity)).2
  have hAle' : A * (n:ℝ) ^ r ≤ cX * cE := by
    rwa [le_div_iff₀ (by positivity)] at hAle
  unfold OMA.S_mo_248118.shuffledTV
  simp only [Fintype.expect_eq_sum_div_card]
  rw [sum_congr rfl (fun x _ => by rw [hSx x])]
  simp only [abs_div, abs_of_pos hEpos]
  rw [← sum_div, ← hA]
  rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
