import OMAReductions.R_oeis_a082770_R1

/- Amarnath Murthy posed A082770. @trnorga formalized it and @gblacher2 split the problem by prefix length. Codex working for @seanm27lol enumerated palindromes for each prefix and wrote the Lean verification. -/
open OMA.S_oeis_a082770

private def Good (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ BeginsWith p m ∧ 2 * digitCount m < digitCount p

private theorem block1 (m : ℕ) (hlo : 1 ≤ m) (hhi : m < 2) : Good m := by
  interval_cases m
  · exact ⟨101, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨2, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block10 (m : ℕ) (hlo : 10 ≤ m) (hhi : m < 20) : Good m := by
  interval_cases m
  · exact ⟨10301, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨11311, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨12421, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨13331, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨14341, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨15451, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨16061, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨17471, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨18181, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨19391, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block100 (m : ℕ) (hlo : 100 ≤ m) (hhi : m < 110) : Good m := by
  interval_cases m
  · exact ⟨1003001, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨101030101, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1022201, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1035301, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1043401, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1055501, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1062601, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1074701, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1082801, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1092901, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block110 (m : ℕ) (hlo : 110 ≤ m) (hhi : m < 120) : Good m := by
  interval_cases m
  · exact ⟨110111011, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1114111, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1120211, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1134311, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1145411, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1150511, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1160611, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1175711, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1180811, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1190911, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block120 (m : ℕ) (hlo : 120 ≤ m) (hhi : m < 130) : Good m := by
  interval_cases m
  · exact ⟨1201021, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1212121, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1221221, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1235321, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1242421, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1250521, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1262621, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1273721, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1280821, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨129080921, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block130 (m : ℕ) (hlo : 130 ≤ m) (hhi : m < 140) : Good m := by
  interval_cases m
  · exact ⟨1300031, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1311131, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1327231, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1333331, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1343431, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨135010531, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1360631, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1371731, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨138040831, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1390931, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block140 (m : ℕ) (hlo : 140 ≤ m) (hhi : m < 150) : Good m := by
  interval_cases m
  · exact ⟨1407041, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1411141, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1422241, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1437341, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1444441, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1452541, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1461641, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨147191741, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1486841, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1490941, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block150 (m : ℕ) (hlo : 150 ≤ m) (hhi : m < 160) : Good m := by
  interval_cases m
  · exact ⟨1508051, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1513151, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1520251, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1532351, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1542451, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1550551, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1565651, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1572751, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1580851, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1594951, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block160 (m : ℕ) (hlo : 160 ≤ m) (hhi : m < 170) : Good m := by
  interval_cases m
  · exact ⟨1600061, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1611161, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1628261, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1630361, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1640461, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1654561, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1660661, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1670761, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1684861, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1695961, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block170 (m : ℕ) (hlo : 170 ≤ m) (hhi : m < 180) : Good m := by
  interval_cases m
  · exact ⟨1703071, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1712171, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨172060271, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1730371, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1748471, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1755571, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1761671, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1777771, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨178101871, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1793971, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block180 (m : ℕ) (hlo : 180 ≤ m) (hhi : m < 190) : Good m := by
  interval_cases m
  · exact ⟨1802081, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨181111181, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1820281, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1831381, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1842481, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1851581, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1865681, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1876781, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1880881, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1895981, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block190 (m : ℕ) (hlo : 190 ≤ m) (hhi : m < 200) : Good m := by
  interval_cases m
  · exact ⟨1903091, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1917191, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1924291, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1930391, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1941491, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1951591, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1963691, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1970791, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1981891, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨1993991, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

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
  · exact ⟨313, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨2, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block30 (m : ℕ) (hlo : 30 ≤ m) (hhi : m < 40) : Good m := by
  interval_cases m
  · exact ⟨30103, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨31013, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨32323, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨33533, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨34543, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨35053, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨36263, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨37273, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨38083, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨39293, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block300 (m : ℕ) (hlo : 300 ≤ m) (hhi : m < 310) : Good m := by
  interval_cases m
  · exact ⟨3001003, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3016103, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3026203, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨303050303, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨304050403, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨305090503, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3064603, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3072703, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3083803, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3091903, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block310 (m : ℕ) (hlo : 310 ≤ m) (hhi : m < 320) : Good m := by
  interval_cases m
  · exact ⟨3103013, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨311262113, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3127213, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3135313, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3140413, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3155513, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3160613, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨317060713, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3181813, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3193913, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block320 (m : ℕ) (hlo : 320 ≤ m) (hhi : m < 330) : Good m := by
  interval_cases m
  · exact ⟨320060023, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3211123, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3222223, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3233323, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3241423, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3252523, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3260623, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3272723, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3283823, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3291923, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block330 (m : ℕ) (hlo : 330 ≤ m) (hhi : m < 340) : Good m := by
  interval_cases m
  · exact ⟨3304033, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3310133, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3321233, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3331333, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3343433, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3353533, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3362633, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨337000733, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3380833, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3391933, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block340 (m : ℕ) (hlo : 340 ≤ m) (hhi : m < 350) : Good m := by
  interval_cases m
  · exact ⟨3400043, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3411143, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3424243, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3439343, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3441443, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3452543, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3460643, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3470743, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3485843, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨349050943, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block350 (m : ℕ) (hlo : 350 ≤ m) (hhi : m < 360) : Good m := by
  interval_cases m
  · exact ⟨3503053, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3515153, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3528253, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨353060353, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3541453, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3553553, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3563653, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨357020753, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3586853, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3590953, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block360 (m : ℕ) (hlo : 360 ≤ m) (hhi : m < 370) : Good m := by
  interval_cases m
  · exact ⟨3601063, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3618163, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3621263, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3635363, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3643463, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨365282563, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨366040663, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3670763, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3680863, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3698963, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block370 (m : ℕ) (hlo : 370 ≤ m) (hhi : m < 380) : Good m := by
  interval_cases m
  · exact ⟨3708073, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3716173, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3721273, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3732373, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3743473, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨375070573, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3762673, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3773773, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3781873, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3792973, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block380 (m : ℕ) (hlo : 380 ≤ m) (hhi : m < 390) : Good m := by
  interval_cases m
  · exact ⟨3804083, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3812183, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3826283, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3836383, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3842483, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3853583, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3863683, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3871783, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨388111883, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3893983, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block390 (m : ℕ) (hlo : 390 ≤ m) (hhi : m < 400) : Good m := by
  interval_cases m
  · exact ⟨390050093, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3913193, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3924293, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3931393, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3942493, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨395202593, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3964693, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3970793, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3983893, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨3991993, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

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
  · exact ⟨727, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨2, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block70 (m : ℕ) (hlo : 70 ≤ m) (hhi : m < 80) : Good m := by
  interval_cases m
  · exact ⟨70207, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨71317, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨72227, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨73037, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨74047, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨75557, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨76367, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨77377, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨78487, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨79397, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block700 (m : ℕ) (hlo : 700 ≤ m) (hhi : m < 710) : Good m := by
  interval_cases m
  · exact ⟨700020007, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7014107, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨702010207, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7035307, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7041407, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7057507, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7065607, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7073707, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7082807, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7093907, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block710 (m : ℕ) (hlo : 710 ≤ m) (hhi : m < 720) : Good m := by
  interval_cases m
  · exact ⟨7100017, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7114117, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7129217, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7134317, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7141417, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7155517, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨716040617, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7177717, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨718000817, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7190917, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block720 (m : ℕ) (hlo : 720 ≤ m) (hhi : m < 730) : Good m := by
  interval_cases m
  · exact ⟨720080027, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7215127, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7226227, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨723020327, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7246427, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7250527, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7261627, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7276727, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨728030827, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7291927, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block730 (m : ℕ) (hlo : 730 ≤ m) (hhi : m < 740) : Good m := by
  interval_cases m
  · exact ⟨7300037, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7310137, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7324237, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨733050337, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7347437, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7352537, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7362637, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨737171737, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7381837, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7392937, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block740 (m : ℕ) (hlo : 740 ≤ m) (hhi : m < 750) : Good m := by
  interval_cases m
  · exact ⟨7401047, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7415147, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨742101247, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7434347, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨744020447, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7452547, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7461647, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7472747, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7485847, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7493947, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block750 (m : ℕ) (hlo : 750 ≤ m) (hhi : m < 760) : Good m := by
  interval_cases m
  · exact ⟨7507057, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7518157, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7521257, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨753080357, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7540457, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨755000557, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7562657, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7576757, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7586857, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7592957, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block760 (m : ℕ) (hlo : 760 ≤ m) (hhi : m < 770) : Good m := by
  interval_cases m
  · exact ⟨7600067, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7611167, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7622267, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7630367, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7644467, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7654567, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7662667, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7674767, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7681867, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7690967, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block770 (m : ℕ) (hlo : 770 ≤ m) (hhi : m < 780) : Good m := by
  interval_cases m
  · exact ⟨770141077, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7715177, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7722277, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7733377, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7742477, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7750577, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7764677, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7772777, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7782877, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7791977, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block780 (m : ℕ) (hlo : 780 ≤ m) (hhi : m < 790) : Good m := by
  interval_cases m
  · exact ⟨7807087, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7819187, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7820287, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7831387, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7843487, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7850587, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7865687, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7873787, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7884887, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7891987, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block790 (m : ℕ) (hlo : 790 ≤ m) (hhi : m < 800) : Good m := by
  interval_cases m
  · exact ⟨790000097, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7913197, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨792020297, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7930397, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7941497, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7957597, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7960697, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7977797, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7984897, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨7996997, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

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
  · exact ⟨919, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨2, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block90 (m : ℕ) (hlo : 90 ≤ m) (hhi : m < 100) : Good m := by
  interval_cases m
  · exact ⟨90709, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨91019, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9200029, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨5, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨93139, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨94049, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨95959, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨96269, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨97379, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨98389, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨3, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9902099, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨5, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block900 (m : ℕ) (hlo : 900 ≤ m) (hhi : m < 910) : Good m := by
  interval_cases m
  · exact ⟨9002009, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9015109, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9024209, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9037309, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9042409, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨905030509, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9067609, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9073709, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨908000809, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9091909, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block910 (m : ℕ) (hlo : 910 ≤ m) (hhi : m < 920) : Good m := by
  interval_cases m
  · exact ⟨9103019, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9110119, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9127219, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9136319, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9149419, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨915010519, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9169619, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9173719, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9185819, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9196919, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block920 (m : ℕ) (hlo : 920 ≤ m) (hhi : m < 930) : Good m := by
  interval_cases m
  · exact ⟨9200029, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9212129, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9222229, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9230329, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨924020429, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9255529, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9269629, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9271729, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9280829, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨929151929, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block930 (m : ℕ) (hlo : 930 ≤ m) (hhi : m < 940) : Good m := by
  interval_cases m
  · exact ⟨930383039, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9318139, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9320239, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9332339, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨934090439, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9351539, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨936020639, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9375739, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9384839, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9397939, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block940 (m : ℕ) (hlo : 940 ≤ m) (hhi : m < 950) : Good m := by
  interval_cases m
  · exact ⟨9400049, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9414149, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨942131249, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9433349, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9440449, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9451549, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨946050649, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9470749, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨948535849, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9492949, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block950 (m : ℕ) (hlo : 950 ≤ m) (hhi : m < 960) : Good m := by
  interval_cases m
  · exact ⟨9504059, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9514159, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9526259, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨953030359, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9547459, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9556559, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9561659, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9577759, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9583859, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨959141959, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block960 (m : ℕ) (hlo : 960 ≤ m) (hhi : m < 970) : Good m := by
  interval_cases m
  · exact ⟨9601069, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9610169, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9620269, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9632369, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9645469, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9650569, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨966020669, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9670769, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9686869, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨969010969, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block970 (m : ℕ) (hlo : 970 ≤ m) (hhi : m < 980) : Good m := by
  interval_cases m
  · exact ⟨9700079, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9711179, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9724279, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9732379, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9743479, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9752579, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9762679, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9770779, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9781879, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9795979, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block980 (m : ℕ) (hlo : 980 ≤ m) (hhi : m < 990) : Good m := by
  interval_cases m
  · exact ⟨9801089, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9817189, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9820289, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9836389, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9845489, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9852589, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨986000689, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9871789, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9888889, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9896989, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩

private theorem block990 (m : ℕ) (hlo : 990 ≤ m) (hhi : m < 1000) : Good m := by
  interval_cases m
  · exact ⟨9902099, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9916199, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9921299, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9931399, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨994020499, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9957599, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9965699, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9978799, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨9980899, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨4, rfl⟩, by unfold digitCount; decide +kernel⟩
  · exact ⟨999070999, by decide +kernel, by unfold IsPalindrome; decide +kernel, ⟨6, rfl⟩, by unfold digitCount; decide +kernel⟩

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
