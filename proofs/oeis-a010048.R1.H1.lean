import OMAReductions.R_oeis_a010048_R1

-- Step oeis-a010048.R1.H1: hypothesis H1 of reduction oeis-a010048.R1
-- Credit: @shtorin

/-! Odd rows of the Fibonomial triangle are symmetric, so `x = -1` is a root of
`fibPoly n` for odd `n`; the leading coefficient is `1` and `n > 1`, so the
cofactor of `X + 1` is not a unit. Symmetry needs the exact division in
`fibonomial`: with `ff m = F 1 ⋯ F m`, `ff k * ff l ∣ ff (k + l)` by induction on
`k + l`, from `F (k + l + 2) = F (k + 1) F l + F (k + 2) F (l + 1)`. -/

namespace OMA.P_oeis_a010048_R1_H1

open OMA.S_oeis_a010048 Polynomial Finset

/-- The Fibonacci factorial `F 1 * ⋯ * F m`. -/
def ff (m : ℕ) : ℕ := ∏ i ∈ range m, Nat.fib (i + 1)

lemma ff_succ (m : ℕ) : ff (m + 1) = ff m * Nat.fib (m + 1) := by
  simp [ff, prod_range_succ]

lemma ff_zero : ff 0 = 1 := by simp [ff]

lemma ff_pos (m : ℕ) : 0 < ff m :=
  prod_pos fun i _ => Nat.fib_pos.mpr (Nat.succ_pos i)

lemma ff_dvd (s : ℕ) : ∀ k l : ℕ, k + l = s → ∃ c, c * ff k * ff l = ff (k + l) := by
  induction s with
  | zero =>
    intro k l h
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    exact ⟨1, by simp [ff_zero]⟩
  | succ s ih =>
    intro k l h
    rcases k with _ | k
    · exact ⟨1, by simp [ff_zero]⟩
    rcases l with _ | l
    · exact ⟨1, by simp [ff_zero]⟩
    obtain ⟨c1, h1⟩ := ih (k + 1) l (by omega)
    obtain ⟨c2, h2⟩ := ih k (l + 1) (by omega)
    refine ⟨c1 * Nat.fib (k + 2) + c2 * Nat.fib l, ?_⟩
    have hf : Nat.fib (k + l + 1 + 1) =
        Nat.fib (k + 1) * Nat.fib l + Nat.fib (k + 2) * Nat.fib (l + 1) := by
      have := Nat.fib_add (k + 1) l
      rw [show k + 1 + l + 1 = k + l + 1 + 1 by ring] at this
      exact this
    rw [show k + 1 + l = k + l + 1 by ring, ff_succ k] at h1
    rw [show k + (l + 1) = k + l + 1 by ring, ff_succ l] at h2
    rw [show k + 1 + (l + 1) = k + l + 1 + 1 by ring, ff_succ (k + l + 1), hf, ff_succ k,
      ff_succ l]
    zify at h1 h2 ⊢
    linear_combination (↑(Nat.fib (k + 2)) * ↑(Nat.fib (l + 1)) : ℤ) * h1 +
      (↑(Nat.fib (k + 1)) * ↑(Nat.fib l) : ℤ) * h2

lemma prod_top (n : ℕ) : ∀ k, k ≤ n → (∏ i ∈ range k, Nat.fib (n - i)) * ff (n - k) = ff n := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [prod_range_succ, ← ih (by omega), mul_assoc]
    congr 1
    rw [show n - k = (n - (k + 1)) + 1 by omega, ff_succ, mul_comm]

lemma fibonomial_mul (n k : ℕ) (hk : k ≤ n) : fibonomial n k * ff k * ff (n - k) = ff n := by
  obtain ⟨c, hc⟩ := ff_dvd (k + (n - k)) k (n - k) rfl
  rw [Nat.add_sub_cancel' hk] at hc
  have hP : (∏ i ∈ range k, Nat.fib (n - i)) = c * ff k := by
    have h := prod_top n k hk
    rw [← hc] at h
    exact Nat.eq_of_mul_eq_mul_right (ff_pos (n - k)) h
  have hfib : fibonomial n k = c := by
    change (∏ i ∈ range k, Nat.fib (n - i)) / ff k = c
    rw [hP, Nat.mul_div_cancel _ (ff_pos k)]
  rw [hfib, hc]

lemma fibonomial_symm (n k : ℕ) (hk : k ≤ n) : fibonomial n (n - k) = fibonomial n k := by
  have h1 := fibonomial_mul n k hk
  have h2 := fibonomial_mul n (n - k) (Nat.sub_le n k)
  rw [Nat.sub_sub_self hk] at h2
  rw [← h2, mul_assoc, mul_assoc, mul_comm (ff (n - k))] at h1
  exact (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (ff_pos k) (ff_pos (n - k))) h1).symm

lemma fibonomial_self (n : ℕ) : fibonomial n n = 1 := by
  have h := fibonomial_mul n n le_rfl
  rw [Nat.sub_self, ff_zero, mul_one] at h
  exact Nat.eq_of_mul_eq_mul_right (ff_pos n) (by rw [h, one_mul])

lemma eval_neg_one (n : ℕ) (hn : Odd n) : (fibPoly n).eval (-1) = 0 := by
  set S := (fibPoly n).eval (-1) with hS
  have hsum : S = ∑ k ∈ range (n + 1), ((fibonomial n k : ℕ) : ℚ) * (-1) ^ k := by
    simp [hS, fibPoly, eval_finsetSum]
  have hrefl : S = -S := by
    conv_lhs => rw [hsum, ← sum_range_reflect]
    rw [hsum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using mem_range.1 hk
    rw [show n + 1 - 1 - k = n - k by omega, fibonomial_symm n k hk']
    have hpow : ((-1 : ℚ)) ^ (n - k) * (-1) ^ k = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hk', hn.neg_one_pow]
    have hsq : ((-1 : ℚ)) ^ k * (-1) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have : ((-1 : ℚ)) ^ (n - k) = -(-1) ^ k := by
      linear_combination (-1) ^ k * hpow - (-1) ^ (n - k) * hsq
    rw [this]; ring
  linarith

lemma coeff_top (n : ℕ) : (fibPoly n).coeff n = 1 := by
  simp [fibPoly, fibonomial_self]

theorem odd_reducible (n : ℕ) (hn : Odd n) (h1 : 1 < n) : ¬ Irreducible (fibPoly n) := by
  intro hirr
  have hroot : (fibPoly n).IsRoot (-1) := eval_neg_one n hn
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · exact not_isUnit_X_sub_C _ hu
  · have hq0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hle : (fibPoly n).natDegree ≤ 1 := by
      rw [hq]
      calc ((X - C (-1 : ℚ)) * q).natDegree ≤ (X - C (-1 : ℚ)).natDegree + q.natDegree :=
            natDegree_mul_le
        _ = 1 := by rw [natDegree_X_sub_C, hq0]
    have hge : n ≤ (fibPoly n).natDegree :=
      le_natDegree_of_ne_zero (by rw [coeff_top]; exact one_ne_zero)
    omega

end OMA.P_oeis_a010048_R1_H1

theorem OMA.solution : OMA.R_oeis_a010048_R1.H1 :=
  fun n hn h1 => OMA.P_oeis_a010048_R1_H1.odd_reducible n hn h1
