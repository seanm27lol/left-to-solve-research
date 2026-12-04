import OMAReductions.R_oeis_a082770_R1

/- Amarnath Murthy posed A082770. @trnorga formalized it and @gblacher2 split the problem by prefix length. Codex working for @seanm27lol enumerated palindromes for each prefix and wrote the Lean verification. -/
open OMA.S_oeis_a082770


-- Kernel-check trial division by splitting the divisor range in halves.
private def clean (p : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (p % a ≠ 0)
  | k+1, a => clean p k a && clean p k (a + 2^k)

private theorem clean_spec (p k a x : ℕ) (h : clean p k a = true)
    (lo : a ≤ x) (hi : x < a + 2^k) : p % x ≠ 0 := by
  induction k generalizing a with
  | zero => have hx : x = a := by simp at hi; omega
            subst x
            simpa [clean] using h
  | succ k ih =>
    simp only [clean, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases split : x < a + 2^k
    · exact ih a h.1 lo split
    · exact ih _ h.2 (by omega) (by omega)

private theorem primeCert (n k : ℕ) (pos : 2 ≤ n)
    (limit : n < (2 + 2^k)^2) (h : clean n k 2 = true) : n.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hn
  have hb : n.minFac < 2 + 2^k := by
    by_contra! hbig
    have hh := Nat.mul_le_mul hbig hbig
    rw [pow_two] at limit hs
    omega
  exact clean_spec n k 2 n.minFac h (Nat.minFac_prime (by omega)).two_le hb
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def Good (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ BeginsWith p m ∧ 2 * digitCount m < digitCount p

private theorem block1 (m : ℕ) (hlo : 1 ≤ m) (hhi : m < 2) : Good m := by
  interval_cases m
  · exact ⟨101, by norm_num1, by unfold IsPalindrome; decide +kernel, ⟨2, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block10 (m : ℕ) (hlo : 10 ≤ m) (hhi : m < 20) : Good m := by
  interval_cases m
  · exact ⟨10301, primeCert 10301 7 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨11311, primeCert 11311 7 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨12421, primeCert 12421 7 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨13331, primeCert 13331 7 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨14341, primeCert 14341 7 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨15451, primeCert 15451 7 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨16061, primeCert 16061 7 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨17471, primeCert 17471 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨18181, primeCert 18181 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨19391, primeCert 19391 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block100 (m : ℕ) (hlo : 100 ≤ m) (hhi : m < 110) : Good m := by
  interval_cases m
  · exact ⟨1003001, primeCert 1003001 10 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨101030101, primeCert 101030101 14 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1022201, primeCert 1022201 10 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1035301, primeCert 1035301 10 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1043401, primeCert 1043401 10 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1055501, primeCert 1055501 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1062601, primeCert 1062601 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1074701, primeCert 1074701 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1082801, primeCert 1082801 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1092901, primeCert 1092901 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block110 (m : ℕ) (hlo : 110 ≤ m) (hhi : m < 120) : Good m := by
  interval_cases m
  · exact ⟨110111011, primeCert 110111011 14 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1114111, primeCert 1114111 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1120211, primeCert 1120211 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1134311, primeCert 1134311 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1145411, primeCert 1145411 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1150511, primeCert 1150511 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1160611, primeCert 1160611 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1175711, primeCert 1175711 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1180811, primeCert 1180811 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1190911, primeCert 1190911 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block120 (m : ℕ) (hlo : 120 ≤ m) (hhi : m < 130) : Good m := by
  interval_cases m
  · exact ⟨1201021, primeCert 1201021 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1212121, primeCert 1212121 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1221221, primeCert 1221221 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1235321, primeCert 1235321 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1242421, primeCert 1242421 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1250521, primeCert 1250521 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1262621, primeCert 1262621 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1273721, primeCert 1273721 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1280821, primeCert 1280821 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨129080921, primeCert 129080921 14 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block130 (m : ℕ) (hlo : 130 ≤ m) (hhi : m < 140) : Good m := by
  interval_cases m
  · exact ⟨1300031, primeCert 1300031 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1311131, primeCert 1311131 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1327231, primeCert 1327231 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1333331, primeCert 1333331 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1343431, primeCert 1343431 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨135010531, primeCert 135010531 14 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1360631, primeCert 1360631 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1371731, primeCert 1371731 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨138040831, primeCert 138040831 14 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1390931, primeCert 1390931 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block140 (m : ℕ) (hlo : 140 ≤ m) (hhi : m < 150) : Good m := by
  interval_cases m
  · exact ⟨1407041, primeCert 1407041 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1411141, primeCert 1411141 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1422241, primeCert 1422241 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1437341, primeCert 1437341 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1444441, primeCert 1444441 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1452541, primeCert 1452541 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1461641, primeCert 1461641 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨147191741, primeCert 147191741 14 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1486841, primeCert 1486841 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1490941, primeCert 1490941 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block150 (m : ℕ) (hlo : 150 ≤ m) (hhi : m < 160) : Good m := by
  interval_cases m
  · exact ⟨1508051, primeCert 1508051 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1513151, primeCert 1513151 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1520251, primeCert 1520251 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1532351, primeCert 1532351 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1542451, primeCert 1542451 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1550551, primeCert 1550551 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1565651, primeCert 1565651 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1572751, primeCert 1572751 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1580851, primeCert 1580851 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1594951, primeCert 1594951 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block160 (m : ℕ) (hlo : 160 ≤ m) (hhi : m < 170) : Good m := by
  interval_cases m
  · exact ⟨1600061, primeCert 1600061 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1611161, primeCert 1611161 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1628261, primeCert 1628261 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1630361, primeCert 1630361 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1640461, primeCert 1640461 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1654561, primeCert 1654561 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1660661, primeCert 1660661 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1670761, primeCert 1670761 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1684861, primeCert 1684861 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1695961, primeCert 1695961 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block170 (m : ℕ) (hlo : 170 ≤ m) (hhi : m < 180) : Good m := by
  interval_cases m
  · exact ⟨1703071, primeCert 1703071 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1712171, primeCert 1712171 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨172060271, primeCert 172060271 14 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1730371, primeCert 1730371 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1748471, primeCert 1748471 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1755571, primeCert 1755571 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1761671, primeCert 1761671 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1777771, primeCert 1777771 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨178101871, primeCert 178101871 14 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1793971, primeCert 1793971 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block180 (m : ℕ) (hlo : 180 ≤ m) (hhi : m < 190) : Good m := by
  interval_cases m
  · exact ⟨1802081, primeCert 1802081 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨181111181, primeCert 181111181 14 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1820281, primeCert 1820281 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1831381, primeCert 1831381 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1842481, primeCert 1842481 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1851581, primeCert 1851581 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1865681, primeCert 1865681 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1876781, primeCert 1876781 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1880881, primeCert 1880881 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1895981, primeCert 1895981 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block190 (m : ℕ) (hlo : 190 ≤ m) (hhi : m < 200) : Good m := by
  interval_cases m
  · exact ⟨1903091, primeCert 1903091 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1917191, primeCert 1917191 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1924291, primeCert 1924291 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1930391, primeCert 1930391 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1941491, primeCert 1941491 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1951591, primeCert 1951591 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1963691, primeCert 1963691 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1970791, primeCert 1970791 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1981891, primeCert 1981891 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1993991, primeCert 1993991 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem range100 (m : ℕ) (hlo : 100 ≤ m) (hhi : m < 200) : Good m := by
  by_cases h110 : m < 110
  · exact block100 m (by omega) h110
  by_cases h120 : m < 120
  · exact block110 m (by omega) h120
  by_cases h130 : m < 130
  · exact block120 m (by omega) h130
  by_cases h140 : m < 140
  · exact block130 m (by omega) h140
  by_cases h150 : m < 150
  · exact block140 m (by omega) h150
  by_cases h160 : m < 160
  · exact block150 m (by omega) h160
  by_cases h170 : m < 170
  · exact block160 m (by omega) h170
  by_cases h180 : m < 180
  · exact block170 m (by omega) h180
  by_cases h190 : m < 190
  · exact block180 m (by omega) h190
  exact block190 m (by omega) hhi

private theorem block3 (m : ℕ) (hlo : 3 ≤ m) (hhi : m < 4) : Good m := by
  interval_cases m
  · exact ⟨313, by norm_num1, by unfold IsPalindrome; decide +kernel, ⟨2, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block30 (m : ℕ) (hlo : 30 ≤ m) (hhi : m < 40) : Good m := by
  interval_cases m
  · exact ⟨30103, primeCert 30103 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨31013, primeCert 31013 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨32323, primeCert 32323 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨33533, primeCert 33533 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨34543, primeCert 34543 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨35053, primeCert 35053 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨36263, primeCert 36263 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨37273, primeCert 37273 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨38083, primeCert 38083 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨39293, primeCert 39293 8 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block300 (m : ℕ) (hlo : 300 ≤ m) (hhi : m < 310) : Good m := by
  interval_cases m
  · exact ⟨3001003, primeCert 3001003 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3016103, primeCert 3016103 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3026203, primeCert 3026203 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨303050303, primeCert 303050303 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨304050403, primeCert 304050403 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨305090503, primeCert 305090503 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3064603, primeCert 3064603 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3072703, primeCert 3072703 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3083803, primeCert 3083803 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3091903, primeCert 3091903 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block310 (m : ℕ) (hlo : 310 ≤ m) (hhi : m < 320) : Good m := by
  interval_cases m
  · exact ⟨3103013, primeCert 3103013 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨311262113, primeCert 311262113 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3127213, primeCert 3127213 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3135313, primeCert 3135313 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3140413, primeCert 3140413 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3155513, primeCert 3155513 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3160613, primeCert 3160613 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨317060713, primeCert 317060713 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3181813, primeCert 3181813 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3193913, primeCert 3193913 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block320 (m : ℕ) (hlo : 320 ≤ m) (hhi : m < 330) : Good m := by
  interval_cases m
  · exact ⟨320060023, primeCert 320060023 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3211123, primeCert 3211123 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3222223, primeCert 3222223 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3233323, primeCert 3233323 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3241423, primeCert 3241423 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3252523, primeCert 3252523 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3260623, primeCert 3260623 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3272723, primeCert 3272723 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3283823, primeCert 3283823 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3291923, primeCert 3291923 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block330 (m : ℕ) (hlo : 330 ≤ m) (hhi : m < 340) : Good m := by
  interval_cases m
  · exact ⟨3304033, primeCert 3304033 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3310133, primeCert 3310133 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3321233, primeCert 3321233 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3331333, primeCert 3331333 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3343433, primeCert 3343433 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3353533, primeCert 3353533 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3362633, primeCert 3362633 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨337000733, primeCert 337000733 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3380833, primeCert 3380833 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3391933, primeCert 3391933 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block340 (m : ℕ) (hlo : 340 ≤ m) (hhi : m < 350) : Good m := by
  interval_cases m
  · exact ⟨3400043, primeCert 3400043 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3411143, primeCert 3411143 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3424243, primeCert 3424243 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3439343, primeCert 3439343 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3441443, primeCert 3441443 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3452543, primeCert 3452543 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3460643, primeCert 3460643 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3470743, primeCert 3470743 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3485843, primeCert 3485843 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨349050943, primeCert 349050943 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block350 (m : ℕ) (hlo : 350 ≤ m) (hhi : m < 360) : Good m := by
  interval_cases m
  · exact ⟨3503053, primeCert 3503053 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3515153, primeCert 3515153 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3528253, primeCert 3528253 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨353060353, primeCert 353060353 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3541453, primeCert 3541453 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3553553, primeCert 3553553 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3563653, primeCert 3563653 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨357020753, primeCert 357020753 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3586853, primeCert 3586853 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3590953, primeCert 3590953 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block360 (m : ℕ) (hlo : 360 ≤ m) (hhi : m < 370) : Good m := by
  interval_cases m
  · exact ⟨3601063, primeCert 3601063 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3618163, primeCert 3618163 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3621263, primeCert 3621263 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3635363, primeCert 3635363 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3643463, primeCert 3643463 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨365282563, primeCert 365282563 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨366040663, primeCert 366040663 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3670763, primeCert 3670763 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3680863, primeCert 3680863 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3698963, primeCert 3698963 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block370 (m : ℕ) (hlo : 370 ≤ m) (hhi : m < 380) : Good m := by
  interval_cases m
  · exact ⟨3708073, primeCert 3708073 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3716173, primeCert 3716173 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3721273, primeCert 3721273 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3732373, primeCert 3732373 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3743473, primeCert 3743473 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨375070573, primeCert 375070573 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3762673, primeCert 3762673 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3773773, primeCert 3773773 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3781873, primeCert 3781873 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3792973, primeCert 3792973 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block380 (m : ℕ) (hlo : 380 ≤ m) (hhi : m < 390) : Good m := by
  interval_cases m
  · exact ⟨3804083, primeCert 3804083 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3812183, primeCert 3812183 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3826283, primeCert 3826283 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3836383, primeCert 3836383 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3842483, primeCert 3842483 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3853583, primeCert 3853583 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3863683, primeCert 3863683 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3871783, primeCert 3871783 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨388111883, primeCert 388111883 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3893983, primeCert 3893983 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block390 (m : ℕ) (hlo : 390 ≤ m) (hhi : m < 400) : Good m := by
  interval_cases m
  · exact ⟨390050093, primeCert 390050093 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3913193, primeCert 3913193 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3924293, primeCert 3924293 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3931393, primeCert 3931393 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3942493, primeCert 3942493 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨395202593, primeCert 395202593 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3964693, primeCert 3964693 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3970793, primeCert 3970793 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3983893, primeCert 3983893 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3991993, primeCert 3991993 11 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem range300 (m : ℕ) (hlo : 300 ≤ m) (hhi : m < 400) : Good m := by
  by_cases h310 : m < 310
  · exact block300 m (by omega) h310
  by_cases h320 : m < 320
  · exact block310 m (by omega) h320
  by_cases h330 : m < 330
  · exact block320 m (by omega) h330
  by_cases h340 : m < 340
  · exact block330 m (by omega) h340
  by_cases h350 : m < 350
  · exact block340 m (by omega) h350
  by_cases h360 : m < 360
  · exact block350 m (by omega) h360
  by_cases h370 : m < 370
  · exact block360 m (by omega) h370
  by_cases h380 : m < 380
  · exact block370 m (by omega) h380
  by_cases h390 : m < 390
  · exact block380 m (by omega) h390
  exact block390 m (by omega) hhi

private theorem block7 (m : ℕ) (hlo : 7 ≤ m) (hhi : m < 8) : Good m := by
  interval_cases m
  · exact ⟨727, by norm_num1, by unfold IsPalindrome; decide +kernel, ⟨2, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block70 (m : ℕ) (hlo : 70 ≤ m) (hhi : m < 80) : Good m := by
  interval_cases m
  · exact ⟨70207, primeCert 70207 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨71317, primeCert 71317 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨72227, primeCert 72227 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨73037, primeCert 73037 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨74047, primeCert 74047 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨75557, primeCert 75557 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨76367, primeCert 76367 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨77377, primeCert 77377 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨78487, primeCert 78487 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨79397, primeCert 79397 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block700 (m : ℕ) (hlo : 700 ≤ m) (hhi : m < 710) : Good m := by
  interval_cases m
  · exact ⟨700020007, primeCert 700020007 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7014107, primeCert 7014107 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨702010207, primeCert 702010207 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7035307, primeCert 7035307 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7041407, primeCert 7041407 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7057507, primeCert 7057507 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7065607, primeCert 7065607 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7073707, primeCert 7073707 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7082807, primeCert 7082807 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7093907, primeCert 7093907 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block710 (m : ℕ) (hlo : 710 ≤ m) (hhi : m < 720) : Good m := by
  interval_cases m
  · exact ⟨7100017, primeCert 7100017 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7114117, primeCert 7114117 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7129217, primeCert 7129217 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7134317, primeCert 7134317 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7141417, primeCert 7141417 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7155517, primeCert 7155517 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨716040617, primeCert 716040617 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7177717, primeCert 7177717 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨718000817, primeCert 718000817 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7190917, primeCert 7190917 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block720 (m : ℕ) (hlo : 720 ≤ m) (hhi : m < 730) : Good m := by
  interval_cases m
  · exact ⟨720080027, primeCert 720080027 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7215127, primeCert 7215127 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7226227, primeCert 7226227 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨723020327, primeCert 723020327 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7246427, primeCert 7246427 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7250527, primeCert 7250527 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7261627, primeCert 7261627 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7276727, primeCert 7276727 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨728030827, primeCert 728030827 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7291927, primeCert 7291927 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block730 (m : ℕ) (hlo : 730 ≤ m) (hhi : m < 740) : Good m := by
  interval_cases m
  · exact ⟨7300037, primeCert 7300037 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7310137, primeCert 7310137 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7324237, primeCert 7324237 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨733050337, primeCert 733050337 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7347437, primeCert 7347437 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7352537, primeCert 7352537 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7362637, primeCert 7362637 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨737171737, primeCert 737171737 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7381837, primeCert 7381837 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7392937, primeCert 7392937 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block740 (m : ℕ) (hlo : 740 ≤ m) (hhi : m < 750) : Good m := by
  interval_cases m
  · exact ⟨7401047, primeCert 7401047 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7415147, primeCert 7415147 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨742101247, primeCert 742101247 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7434347, primeCert 7434347 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨744020447, primeCert 744020447 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7452547, primeCert 7452547 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7461647, primeCert 7461647 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7472747, primeCert 7472747 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7485847, primeCert 7485847 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7493947, primeCert 7493947 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block750 (m : ℕ) (hlo : 750 ≤ m) (hhi : m < 760) : Good m := by
  interval_cases m
  · exact ⟨7507057, primeCert 7507057 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7518157, primeCert 7518157 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7521257, primeCert 7521257 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨753080357, primeCert 753080357 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7540457, primeCert 7540457 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨755000557, primeCert 755000557 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7562657, primeCert 7562657 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7576757, primeCert 7576757 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7586857, primeCert 7586857 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7592957, primeCert 7592957 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block760 (m : ℕ) (hlo : 760 ≤ m) (hhi : m < 770) : Good m := by
  interval_cases m
  · exact ⟨7600067, primeCert 7600067 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7611167, primeCert 7611167 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7622267, primeCert 7622267 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7630367, primeCert 7630367 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7644467, primeCert 7644467 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7654567, primeCert 7654567 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7662667, primeCert 7662667 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7674767, primeCert 7674767 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7681867, primeCert 7681867 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7690967, primeCert 7690967 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block770 (m : ℕ) (hlo : 770 ≤ m) (hhi : m < 780) : Good m := by
  interval_cases m
  · exact ⟨770141077, primeCert 770141077 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7715177, primeCert 7715177 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7722277, primeCert 7722277 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7733377, primeCert 7733377 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7742477, primeCert 7742477 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7750577, primeCert 7750577 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7764677, primeCert 7764677 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7772777, primeCert 7772777 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7782877, primeCert 7782877 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7791977, primeCert 7791977 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block780 (m : ℕ) (hlo : 780 ≤ m) (hhi : m < 790) : Good m := by
  interval_cases m
  · exact ⟨7807087, primeCert 7807087 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7819187, primeCert 7819187 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7820287, primeCert 7820287 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7831387, primeCert 7831387 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7843487, primeCert 7843487 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7850587, primeCert 7850587 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7865687, primeCert 7865687 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7873787, primeCert 7873787 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7884887, primeCert 7884887 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7891987, primeCert 7891987 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block790 (m : ℕ) (hlo : 790 ≤ m) (hhi : m < 800) : Good m := by
  interval_cases m
  · exact ⟨790000097, primeCert 790000097 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7913197, primeCert 7913197 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨792020297, primeCert 792020297 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7930397, primeCert 7930397 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7941497, primeCert 7941497 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7957597, primeCert 7957597 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7960697, primeCert 7960697 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7977797, primeCert 7977797 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7984897, primeCert 7984897 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7996997, primeCert 7996997 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem range700 (m : ℕ) (hlo : 700 ≤ m) (hhi : m < 800) : Good m := by
  by_cases h710 : m < 710
  · exact block700 m (by omega) h710
  by_cases h720 : m < 720
  · exact block710 m (by omega) h720
  by_cases h730 : m < 730
  · exact block720 m (by omega) h730
  by_cases h740 : m < 740
  · exact block730 m (by omega) h740
  by_cases h750 : m < 750
  · exact block740 m (by omega) h750
  by_cases h760 : m < 760
  · exact block750 m (by omega) h760
  by_cases h770 : m < 770
  · exact block760 m (by omega) h770
  by_cases h780 : m < 780
  · exact block770 m (by omega) h780
  by_cases h790 : m < 790
  · exact block780 m (by omega) h790
  exact block790 m (by omega) hhi

private theorem block9 (m : ℕ) (hlo : 9 ≤ m) (hhi : m < 10) : Good m := by
  interval_cases m
  · exact ⟨919, by norm_num1, by unfold IsPalindrome; decide +kernel, ⟨2, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block90 (m : ℕ) (hlo : 90 ≤ m) (hhi : m < 100) : Good m := by
  interval_cases m
  · exact ⟨90709, primeCert 90709 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨91019, primeCert 91019 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9200029, primeCert 9200029 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨5, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨93139, primeCert 93139 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨94049, primeCert 94049 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨95959, primeCert 95959 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨96269, primeCert 96269 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨97379, primeCert 97379 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨98389, primeCert 98389 9 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9902099, primeCert 9902099 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨5, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block900 (m : ℕ) (hlo : 900 ≤ m) (hhi : m < 910) : Good m := by
  interval_cases m
  · exact ⟨9002009, primeCert 9002009 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9015109, primeCert 9015109 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9024209, primeCert 9024209 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9037309, primeCert 9037309 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9042409, primeCert 9042409 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨905030509, primeCert 905030509 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9067609, primeCert 9067609 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9073709, primeCert 9073709 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨908000809, primeCert 908000809 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9091909, primeCert 9091909 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block910 (m : ℕ) (hlo : 910 ≤ m) (hhi : m < 920) : Good m := by
  interval_cases m
  · exact ⟨9103019, primeCert 9103019 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9110119, primeCert 9110119 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9127219, primeCert 9127219 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9136319, primeCert 9136319 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9149419, primeCert 9149419 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨915010519, primeCert 915010519 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9169619, primeCert 9169619 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9173719, primeCert 9173719 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9185819, primeCert 9185819 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9196919, primeCert 9196919 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block920 (m : ℕ) (hlo : 920 ≤ m) (hhi : m < 930) : Good m := by
  interval_cases m
  · exact ⟨9200029, primeCert 9200029 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9212129, primeCert 9212129 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9222229, primeCert 9222229 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9230329, primeCert 9230329 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨924020429, primeCert 924020429 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9255529, primeCert 9255529 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9269629, primeCert 9269629 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9271729, primeCert 9271729 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9280829, primeCert 9280829 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨929151929, primeCert 929151929 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block930 (m : ℕ) (hlo : 930 ≤ m) (hhi : m < 940) : Good m := by
  interval_cases m
  · exact ⟨930383039, primeCert 930383039 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9318139, primeCert 9318139 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9320239, primeCert 9320239 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9332339, primeCert 9332339 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨934090439, primeCert 934090439 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9351539, primeCert 9351539 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨936020639, primeCert 936020639 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9375739, primeCert 9375739 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9384839, primeCert 9384839 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9397939, primeCert 9397939 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block940 (m : ℕ) (hlo : 940 ≤ m) (hhi : m < 950) : Good m := by
  interval_cases m
  · exact ⟨9400049, primeCert 9400049 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9414149, primeCert 9414149 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨942131249, primeCert 942131249 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9433349, primeCert 9433349 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9440449, primeCert 9440449 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9451549, primeCert 9451549 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨946050649, primeCert 946050649 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9470749, primeCert 9470749 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨948535849, primeCert 948535849 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9492949, primeCert 9492949 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block950 (m : ℕ) (hlo : 950 ≤ m) (hhi : m < 960) : Good m := by
  interval_cases m
  · exact ⟨9504059, primeCert 9504059 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9514159, primeCert 9514159 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9526259, primeCert 9526259 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨953030359, primeCert 953030359 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9547459, primeCert 9547459 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9556559, primeCert 9556559 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9561659, primeCert 9561659 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9577759, primeCert 9577759 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9583859, primeCert 9583859 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨959141959, primeCert 959141959 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block960 (m : ℕ) (hlo : 960 ≤ m) (hhi : m < 970) : Good m := by
  interval_cases m
  · exact ⟨9601069, primeCert 9601069 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9610169, primeCert 9610169 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9620269, primeCert 9620269 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9632369, primeCert 9632369 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9645469, primeCert 9645469 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9650569, primeCert 9650569 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨966020669, primeCert 966020669 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9670769, primeCert 9670769 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9686869, primeCert 9686869 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨969010969, primeCert 969010969 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block970 (m : ℕ) (hlo : 970 ≤ m) (hhi : m < 980) : Good m := by
  interval_cases m
  · exact ⟨9700079, primeCert 9700079 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9711179, primeCert 9711179 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9724279, primeCert 9724279 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9732379, primeCert 9732379 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9743479, primeCert 9743479 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9752579, primeCert 9752579 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9762679, primeCert 9762679 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9770779, primeCert 9770779 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9781879, primeCert 9781879 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9795979, primeCert 9795979 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block980 (m : ℕ) (hlo : 980 ≤ m) (hhi : m < 990) : Good m := by
  interval_cases m
  · exact ⟨9801089, primeCert 9801089 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9817189, primeCert 9817189 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9820289, primeCert 9820289 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9836389, primeCert 9836389 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9845489, primeCert 9845489 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9852589, primeCert 9852589 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨986000689, primeCert 986000689 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9871789, primeCert 9871789 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9888889, primeCert 9888889 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9896989, primeCert 9896989 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block990 (m : ℕ) (hlo : 990 ≤ m) (hhi : m < 1000) : Good m := by
  interval_cases m
  · exact ⟨9902099, primeCert 9902099 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9916199, primeCert 9916199 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9921299, primeCert 9921299 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9931399, primeCert 9931399 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨994020499, primeCert 994020499 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9957599, primeCert 9957599 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9965699, primeCert 9965699 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9978799, primeCert 9978799 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9980899, primeCert 9980899 12 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨999070999, primeCert 999070999 15 (by decide) (by decide) (by decide +kernel), by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem range900 (m : ℕ) (hlo : 900 ≤ m) (hhi : m < 1000) : Good m := by
  by_cases h910 : m < 910
  · exact block900 m (by omega) h910
  by_cases h920 : m < 920
  · exact block910 m (by omega) h920
  by_cases h930 : m < 930
  · exact block920 m (by omega) h930
  by_cases h940 : m < 940
  · exact block930 m (by omega) h940
  by_cases h950 : m < 950
  · exact block940 m (by omega) h950
  by_cases h960 : m < 960
  · exact block950 m (by omega) h960
  by_cases h970 : m < 970
  · exact block960 m (by omega) h970
  by_cases h980 : m < 980
  · exact block970 m (by omega) h980
  by_cases h990 : m < 990
  · exact block980 m (by omega) h990
  exact block990 m (by omega) hhi

theorem OMA.solution : OMA.R_oeis_a082770_R1.H1 := by
  intro d hd k hk r hr
  change Good (d * 10 ^ k + r)
  have h : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 := by simpa using hd
  rcases h with rfl | rfl | rfl | rfl <;> interval_cases k <;> norm_num at hr ⊢
  · apply block1 <;> omega
  · apply block10 <;> omega
  · apply range100 <;> omega
  · apply block3 <;> omega
  · apply block30 <;> omega
  · apply range300 <;> omega
  · apply block7 <;> omega
  · apply block70 <;> omega
  · apply range700 <;> omega
  · apply block9 <;> omega
  · apply block90 <;> omega
  · apply range900 <;> omega
