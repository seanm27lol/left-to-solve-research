import OMAReductions.R_oeis_a233793_R1

-- Zhi-Wei Sun posed the conjecture, and the OEIS entry reports a numerical check through 10^9. @keiichisince1986-bot supplied the Lean statement.
-- @goldjoshua81-dev isolated H1 and reported the numerical check through 100000.
-- Codex for @seanm27lol enumerated the witnesses and implemented this Lean certificate.
-- The interval checker follows Sean's A237712/A253138 proofs.

private def divisorsTable : List (ℕ × ℕ) :=
  [(1, 1), (2, 3), (4, 7), (8, 15), (9, 13), (16, 31), (18, 39), (32, 63), (36, 91), (49, 57), (50, 93), (64, 127), (72, 195), (81, 121), (98, 171), (100, 217), (121, 133), (128, 255), (144, 403), (162, 363), (200, 465), (288, 819), (289, 307), (400, 961), (441, 741), (484, 931), (1024, 2047)]

private theorem table_valid : ∀ t ∈ divisorsTable,
    0 < t.1 ∧ ArithmeticFunction.sigma 1 t.1 = t.2 := by
  decide +kernel

-- Each base-32 digit selects one divisor sum for the corresponding n.
private def block : ℕ → ℕ
  | 0 => 0x20c62184010002000402184030802010400080410006100c20080010082000c20080010002000000
  | 1 => 0x80c21040018401000202984b080831082000400308410006100c200808100820018420800608020
  | 2 => 0x80a10102010c20604010006228416080831886100400080872886100c4208001008200182030403
  | 3 => 0x3020080460802011c2018c43080200040218403080201040038841000c220402304010086100c20
  | 4 => 0x12c2020c420800101020104004840308062204020800c0806100c450816101463228420800718861
  | 5 => 0x184010102010c20081010102010c2048881008610184408043080c10040430841000610182008006
  | 6 => 0x10c20080010106310c2008001010c610c20188410002001c4208006388610184508083208c100402
  | 7 => 0x18100405188a1010201442018406080202246230403080c1004021840c11020118200820a19063
  | 8 => 0x39563214622840508081008e100c20184010002080c8518881008200184208003110201040030841
  | 9 => 0x1864314430812228405188810082000c2050401014c220402a04060806101c4408043080c210400
  | 10 => 0x1142028c85388810092102820304062ace52a4cb190a3110201040018c4308020004020800608020
  | 11 => 0x8046080c511c2030c4308061004000800913c2028c44080410002010c201840100020219021840c
  | 12 => 0x4040f48c863086100c4408041000c1004003040101064118200804a0802010c2018401034202a444
  | 13 => 0x20b840f191e31142040405080810086101842080074086100c4208001020e558c641884100020
  | 14 => 0x30406080c1018a2184031082000400082010113011c20190a6110201182031443080e2b040418841
  | 15 => 0x10c203084100062404040804308020004040804c08181018c818c8a1082000c6438841000e321c62
  | 16 => 0x214c22040218403108200040208003190c21040049843080621040008007188e100c20388a1010c5
  | 17 => 0x1840104820204023040100064698440804c0802000c88508810086103020081064ac644244508103
  | 18 => 0x1182030406080c310c20184010082000410080891886100c200804100121018e518c861082000c82
  | 19 => 0x8200382008043080e25840b191061142041cba48c8320861004040804a081c310c2038401010e3
  | 20 => 0x810101020130200800611420228e27040320a210040238403190e21040031447080cc28c8818881
  | 21 => 0x20c42080010082001922184071142020c82304010086101c42080031102010400080430806100400
  | 22 => 0x81c610c2030881008e10242018406110201282060c83208610040408043080c1004043144908063
  | 23 => 0x8161020c22040250401010641242008043080c210400618a63946321c4208003081810040439449
  | 24 => 0x10c20081e10106210400081a633d43218e238403190e210400308a1058c321862184060802068c45
  | 25 => 0x80205840408041000c6418a5190a71582020c4208001000e558c8548881008c1004025040608064
  | 26 => 0x38403215c22841030c87189210182018c861082000c6430841000c21040019046080202184208003
  | 27 => 0x184b080861082000c4408041000c100400188a102c2069844080460812558c64188410002000402
  | 28 => 0x8610041608083188c100400314490806428c45083210102010c20184010142021ca21840710820
  | 29 => 0x18406108200286470c43080e1004043a043080c210400304072bc6428c4b081a10102010c2070881
  | 30 => 0x82464190470802021c4208006080200182008163235c220402304010126610c201884100020238c2
  | 31 => 0xc311c204840323462204020800c3146428c4408041000610282008009288e1024cd190a912020
  | 32 => 0x8003081225840b319a3215224040b18c83108200040430c43080c100400190a712c2028c4408041
  | 33 => 0x3042080061202091cc549ca3220e22040238403080c210400308410006102842080061082003842
  | 34 => 0x192231302018403080207840518c8a1082001d0248411188c10182038c895086100c450808100861
  | 35 => 0x81a10102011820190a3120207840430841000c54246418c43080200040508087308610304208006
  | 36 => 0x40208007190e61242031c46080c311c20184031142020402080090802000c92309e102c6428c48
  | 37 => 0x2d26698e5191061402020c8230401011c21040018401000202a52b19106110201282050c8320861
  | 38 => 0x80831898100400188a10102010c2030401001c610c20189610142021982384091894100c20309e1
  | 39 => 0x2840408041000c310c2038401040642a44408047080c61242018c861082001c4208003080202840d
  | 40 => 0x188610040008163214c25840b308810086103044080470802021c6230406080c5418ab190a313420
  | 41 => 0x5190e190641442008087308610444508086189810302050403190e21040070406308c101caf48c83
  | 42 => 0x1c6418c4608020018203160322c62204020800102c2020c420800101020124207040c080c1024b2
  | 43 => 0x12c202990f49506190c510c20388810086100408080a104b052d46419043080201040018c4708020
  | 44 => 0x18881008200040f50c86188c100c20388810086100405080862886100c4208001000201040019167
  | 45 => 0x10400308410006100402080090802028c4508081008c101c20184071102011820081662966558c88
  | 46 => 0x470c46080e1024cb520a3234c228404520470806411c20081a6190e31182038403190c2
  | _ => 0

private def idx (n : ℕ) := (block (n / 64) >>> (5 * (n % 64))) % 32

-- The gcd with 80! certifies primes strictly between 80 and 80².
private def divisorProduct : ℕ := 71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000000

private theorem divisorProduct_eq : divisorProduct = Nat.factorial 80 := by decide +kernel

private def isPrime (n : ℕ) : Bool :=
  if 80 < n ∧ n < 6400 then decide (Nat.gcd n divisorProduct = 1) else decide n.Prime

private theorem isPrime_spec (n : ℕ) : isPrime n = true ↔ n.Prime := by
  unfold isPrime
  split
  · rename_i bounds
    rw [decide_eq_true_eq, divisorProduct_eq]
    change n.Coprime (Nat.factorial 80) ↔ n.Prime
    constructor
    · intro hc
      by_contra hn
      have hlarge := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
      have hsq := Nat.mul_le_mul (show 81 ≤ n.minFac by omega) (show 81 ≤ n.minFac by omega)
      rw [pow_two] at hs
      omega
    · exact fun hp => hp.coprime_factorial_of_lt bounds.1
  · simp

private def good (n : ℕ) : Bool :=
  let i := idx n
  let v := (divisorsTable[i]!).2
  decide (i < divisorsTable.length ∧ v ≤ 2*n ∧ isPrime (2*n-v) = true ∧ 2*n-v ≠ 2)

private def each (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, a => f a && each f len (a+1)

private theorem each_spec (f : ℕ → Bool) (len a : ℕ) (h : each f len a = true)
    (i : ℕ) (lo : a ≤ i) (hi : i < a+len) : f i = true := by
  induction len generalizing a with
  | zero => omega
  | succ len ih =>
    simp only [each, Bool.and_eq_true] at h
    obtain ⟨head,tail⟩ := h
    by_cases he : i = a
    · simpa only [he] using head
    · exact ih (a+1) tail (by omega) (by omega)


private theorem block_2 : each good 64 2 = true := by decide +kernel
private theorem block_66 : each good 64 66 = true := by decide +kernel
private theorem block_130 : each good 64 130 = true := by decide +kernel
private theorem block_194 : each good 64 194 = true := by decide +kernel
private theorem block_258 : each good 64 258 = true := by decide +kernel
private theorem block_322 : each good 64 322 = true := by decide +kernel
private theorem block_386 : each good 64 386 = true := by decide +kernel
private theorem block_450 : each good 64 450 = true := by decide +kernel
private theorem block_514 : each good 64 514 = true := by decide +kernel
private theorem block_578 : each good 64 578 = true := by decide +kernel
private theorem block_642 : each good 64 642 = true := by decide +kernel
private theorem block_706 : each good 64 706 = true := by decide +kernel
private theorem block_770 : each good 64 770 = true := by decide +kernel
private theorem block_834 : each good 64 834 = true := by decide +kernel
private theorem block_898 : each good 64 898 = true := by decide +kernel
private theorem block_962 : each good 64 962 = true := by decide +kernel
private theorem block_1026 : each good 64 1026 = true := by decide +kernel
private theorem block_1090 : each good 64 1090 = true := by decide +kernel
private theorem block_1154 : each good 64 1154 = true := by decide +kernel
private theorem block_1218 : each good 64 1218 = true := by decide +kernel
private theorem block_1282 : each good 64 1282 = true := by decide +kernel
private theorem block_1346 : each good 64 1346 = true := by decide +kernel
private theorem block_1410 : each good 64 1410 = true := by decide +kernel
private theorem block_1474 : each good 64 1474 = true := by decide +kernel
private theorem block_1538 : each good 64 1538 = true := by decide +kernel
private theorem block_1602 : each good 64 1602 = true := by decide +kernel
private theorem block_1666 : each good 64 1666 = true := by decide +kernel
private theorem block_1730 : each good 64 1730 = true := by decide +kernel
private theorem block_1794 : each good 64 1794 = true := by decide +kernel
private theorem block_1858 : each good 64 1858 = true := by decide +kernel
private theorem block_1922 : each good 64 1922 = true := by decide +kernel
private theorem block_1986 : each good 64 1986 = true := by decide +kernel
private theorem block_2050 : each good 64 2050 = true := by decide +kernel
private theorem block_2114 : each good 64 2114 = true := by decide +kernel
private theorem block_2178 : each good 64 2178 = true := by decide +kernel
private theorem block_2242 : each good 64 2242 = true := by decide +kernel
private theorem block_2306 : each good 64 2306 = true := by decide +kernel
private theorem block_2370 : each good 64 2370 = true := by decide +kernel
private theorem block_2434 : each good 64 2434 = true := by decide +kernel
private theorem block_2498 : each good 64 2498 = true := by decide +kernel
private theorem block_2562 : each good 64 2562 = true := by decide +kernel
private theorem block_2626 : each good 64 2626 = true := by decide +kernel
private theorem block_2690 : each good 64 2690 = true := by decide +kernel
private theorem block_2754 : each good 64 2754 = true := by decide +kernel
private theorem block_2818 : each good 64 2818 = true := by decide +kernel
private theorem block_2882 : each good 64 2882 = true := by decide +kernel
private theorem block_2946 : each good 55 2946 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem all_good (n : ℕ) (lo : 1 < n) (hi : n ≤ 3000) : good n = true := by
  by_cases h1474 : n < 1474
  ·
    by_cases h706 : n < 706
    ·
      by_cases h322 : n < 322
      ·
        by_cases h130 : n < 130
        ·
          by_cases h66 : n < 66
          ·
            exact each_spec good 64 2 block_2 n (by omega) (by omega)
          ·
            exact each_spec good 64 66 block_66 n (by omega) (by omega)
        ·
          by_cases h194 : n < 194
          ·
            exact each_spec good 64 130 block_130 n (by omega) (by omega)
          ·
            by_cases h258 : n < 258
            ·
              exact each_spec good 64 194 block_194 n (by omega) (by omega)
            ·
              exact each_spec good 64 258 block_258 n (by omega) (by omega)
      ·
        by_cases h514 : n < 514
        ·
          by_cases h386 : n < 386
          ·
            exact each_spec good 64 322 block_322 n (by omega) (by omega)
          ·
            by_cases h450 : n < 450
            ·
              exact each_spec good 64 386 block_386 n (by omega) (by omega)
            ·
              exact each_spec good 64 450 block_450 n (by omega) (by omega)
        ·
          by_cases h578 : n < 578
          ·
            exact each_spec good 64 514 block_514 n (by omega) (by omega)
          ·
            by_cases h642 : n < 642
            ·
              exact each_spec good 64 578 block_578 n (by omega) (by omega)
            ·
              exact each_spec good 64 642 block_642 n (by omega) (by omega)
    ·
      by_cases h1090 : n < 1090
      ·
        by_cases h898 : n < 898
        ·
          by_cases h770 : n < 770
          ·
            exact each_spec good 64 706 block_706 n (by omega) (by omega)
          ·
            by_cases h834 : n < 834
            ·
              exact each_spec good 64 770 block_770 n (by omega) (by omega)
            ·
              exact each_spec good 64 834 block_834 n (by omega) (by omega)
        ·
          by_cases h962 : n < 962
          ·
            exact each_spec good 64 898 block_898 n (by omega) (by omega)
          ·
            by_cases h1026 : n < 1026
            ·
              exact each_spec good 64 962 block_962 n (by omega) (by omega)
            ·
              exact each_spec good 64 1026 block_1026 n (by omega) (by omega)
      ·
        by_cases h1282 : n < 1282
        ·
          by_cases h1154 : n < 1154
          ·
            exact each_spec good 64 1090 block_1090 n (by omega) (by omega)
          ·
            by_cases h1218 : n < 1218
            ·
              exact each_spec good 64 1154 block_1154 n (by omega) (by omega)
            ·
              exact each_spec good 64 1218 block_1218 n (by omega) (by omega)
        ·
          by_cases h1346 : n < 1346
          ·
            exact each_spec good 64 1282 block_1282 n (by omega) (by omega)
          ·
            by_cases h1410 : n < 1410
            ·
              exact each_spec good 64 1346 block_1346 n (by omega) (by omega)
            ·
              exact each_spec good 64 1410 block_1410 n (by omega) (by omega)
  ·
    by_cases h2242 : n < 2242
    ·
      by_cases h1858 : n < 1858
      ·
        by_cases h1666 : n < 1666
        ·
          by_cases h1538 : n < 1538
          ·
            exact each_spec good 64 1474 block_1474 n (by omega) (by omega)
          ·
            by_cases h1602 : n < 1602
            ·
              exact each_spec good 64 1538 block_1538 n (by omega) (by omega)
            ·
              exact each_spec good 64 1602 block_1602 n (by omega) (by omega)
        ·
          by_cases h1730 : n < 1730
          ·
            exact each_spec good 64 1666 block_1666 n (by omega) (by omega)
          ·
            by_cases h1794 : n < 1794
            ·
              exact each_spec good 64 1730 block_1730 n (by omega) (by omega)
            ·
              exact each_spec good 64 1794 block_1794 n (by omega) (by omega)
      ·
        by_cases h2050 : n < 2050
        ·
          by_cases h1922 : n < 1922
          ·
            exact each_spec good 64 1858 block_1858 n (by omega) (by omega)
          ·
            by_cases h1986 : n < 1986
            ·
              exact each_spec good 64 1922 block_1922 n (by omega) (by omega)
            ·
              exact each_spec good 64 1986 block_1986 n (by omega) (by omega)
        ·
          by_cases h2114 : n < 2114
          ·
            exact each_spec good 64 2050 block_2050 n (by omega) (by omega)
          ·
            by_cases h2178 : n < 2178
            ·
              exact each_spec good 64 2114 block_2114 n (by omega) (by omega)
            ·
              exact each_spec good 64 2178 block_2178 n (by omega) (by omega)
    ·
      by_cases h2626 : n < 2626
      ·
        by_cases h2434 : n < 2434
        ·
          by_cases h2306 : n < 2306
          ·
            exact each_spec good 64 2242 block_2242 n (by omega) (by omega)
          ·
            by_cases h2370 : n < 2370
            ·
              exact each_spec good 64 2306 block_2306 n (by omega) (by omega)
            ·
              exact each_spec good 64 2370 block_2370 n (by omega) (by omega)
        ·
          by_cases h2498 : n < 2498
          ·
            exact each_spec good 64 2434 block_2434 n (by omega) (by omega)
          ·
            by_cases h2562 : n < 2562
            ·
              exact each_spec good 64 2498 block_2498 n (by omega) (by omega)
            ·
              exact each_spec good 64 2562 block_2562 n (by omega) (by omega)
      ·
        by_cases h2818 : n < 2818
        ·
          by_cases h2690 : n < 2690
          ·
            exact each_spec good 64 2626 block_2626 n (by omega) (by omega)
          ·
            by_cases h2754 : n < 2754
            ·
              exact each_spec good 64 2690 block_2690 n (by omega) (by omega)
            ·
              exact each_spec good 64 2754 block_2754 n (by omega) (by omega)
        ·
          by_cases h2882 : n < 2882
          ·
            exact each_spec good 64 2818 block_2818 n (by omega) (by omega)
          ·
            by_cases h2946 : n < 2946
            ·
              exact each_spec good 64 2882 block_2882 n (by omega) (by omega)
            ·
              exact each_spec good 55 2946 block_2946 n (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a233793_R1.H1 := by
  intro n lo hi
  have h := all_good n lo hi
  simp only [good, decide_eq_true_eq, isPrime_spec] at h
  obtain ⟨hlt, hv, hp, hodd⟩ := h
  have hmem : divisorsTable[idx n]! ∈ divisorsTable := by
    simpa only [getElem!_pos divisorsTable (idx n) hlt] using
      (List.getElem_mem hlt : divisorsTable[idx n] ∈ divisorsTable)
  obtain ⟨hk, hsum⟩ := table_valid _ hmem
  refine ⟨2*n - (divisorsTable[idx n]!).2, (divisorsTable[idx n]!).1, hp, hodd, hk, ?_⟩
  rw [hsum, Nat.sub_add_cancel hv]
