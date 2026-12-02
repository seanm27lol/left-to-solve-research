import OMAReductions.R_oeis_a275235_R1

-- Clark Kimberling's OEIS A275235 records Schinzel's formulation of Cramér's conjecture.
-- @eltociear formalized the statement. @goldjoshua81-dev split the range and tested it numerically.
-- Codex for @seanm27lol constructed this interval certificate and its Lean proof.
-- Mathlib supplies the bound for log 2 and the kernel-checkable primality test.

private def covers (gap stop : ℕ) (start : ℕ) : List ℕ → Bool
  | [] => decide (stop ≤ start)
  | p :: rest => decide (p.Prime ∧ start < p ∧ p ≤ start + gap) && covers gap stop p rest

private theorem prime_in_cover {gap stop start n : ℕ} (ps : List ℕ)
    (h : covers gap stop start ps = true) (lo : start ≤ n) (hi : n < stop) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n + gap := by
  induction ps generalizing start with
  | nil =>
    simp [covers] at h
    omega
  | cons p ps ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hn : n < p
    · exact ⟨p, h.1.1, hn, by omega⟩
    · exact ih h.2 (by omega)

private theorem dyadic_cover {k gap stop n : ℕ} (ps : List ℕ)
    (checked : covers gap stop (2 ^ k) ps = true)
    (small : (gap : ℝ) < ((k : ℝ) * (69 / 100 : ℝ)) ^ 2)
    (lo : 2 ^ k ≤ n) (hi : n < stop) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 := by
  obtain ⟨p, hp, hn, hd⟩ := prime_in_cover ps checked lo hi
  have hbase : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast lo
  have hlog := Real.log_le_log (by positivity) hbase
  rw [Real.log_pow] at hlog
  have htwo : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) * (69 / 100 : ℝ))
    (hk.trans hlog) 2
  refine ⟨p, hp, hn, ?_⟩
  have hdist : (p : ℝ) ≤ n + (gap : ℝ) := by exact_mod_cast hd
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a275235_R1.H1 := by
  intro n hn hmax
  by_cases h3 : n < 16
  · exact dyadic_cover (k := 3) (gap := 4) (stop := 16)
      [11, 13, 17] (by norm_num [covers, Bool.and_eq_true]) (by norm_num) (by norm_num <;> omega) (by omega)
  by_cases h4 : n < 32
  · exact dyadic_cover (k := 4) (gap := 7) (stop := 32)
      [23, 29, 31, 37] (by norm_num [covers, Bool.and_eq_true]) (by norm_num) (by norm_num <;> omega) (by omega)
  by_cases h5 : n < 64
  · exact dyadic_cover (k := 5) (gap := 11) (stop := 64)
      [43, 53, 61, 71] (by norm_num [covers, Bool.and_eq_true]) (by norm_num) (by norm_num <;> omega) (by omega)
  by_cases h6 : n < 128
  · exact dyadic_cover (k := 6) (gap := 17) (stop := 128)
      [79, 89, 103, 113, 127, 139] (by norm_num [covers, Bool.and_eq_true]) (by norm_num) (by norm_num <;> omega) (by omega)
  by_cases h7 : n < 256
  · exact dyadic_cover (k := 7) (gap := 23) (stop := 256)
      [151, 173, 193, 211, 233, 251, 271] (by norm_num [covers, Bool.and_eq_true]) (by norm_num) (by norm_num <;> omega) (by omega)
  by_cases h8 : n < 512
  · exact dyadic_cover (k := 8) (gap := 30) (stop := 512)
      [283, 313, 337, 367, 397, 421, 449, 479, 509, 523] (by norm_num [covers, Bool.and_eq_true]) (by norm_num) (by norm_num <;> omega) (by omega)
  by_cases h9 : n < 1024
  · exact dyadic_cover (k := 9) (gap := 38) (stop := 1024)
      [547, 577, 613, 647, 683, 719, 757, 787, 823, 859, 887,
       919, 953, 991, 1021, 1051] (by norm_num [covers, Bool.and_eq_true]) (by norm_num) (by norm_num <;> omega) (by omega)
  by_cases h10 : n < 2048
  · exact dyadic_cover (k := 10) (gap := 47) (stop := 2048)
      [1069, 1109, 1153, 1193, 1237, 1283, 1327, 1373, 1409, 1453, 1499,
       1543, 1583, 1627, 1669, 1709, 1753, 1789, 1831, 1877, 1913, 1951,
       1997, 2039, 2083] (by norm_num [covers, Bool.and_eq_true]) (by norm_num) (by norm_num <;> omega) (by omega)
  exact dyadic_cover (k := 11) (gap := 57) (stop := 3001)
      [2099, 2153, 2207, 2251, 2297, 2351, 2399, 2447, 2503, 2557, 2609,
       2663, 2719, 2767, 2819, 2861, 2917, 2971, 3023] (by norm_num [covers, Bool.and_eq_true]) (by norm_num) (by norm_num <;> omega) (by omega)
