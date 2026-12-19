import OMAReductions.R_oeis_a220492_R1

/-! A220492 is Omar E. Pol's sequence. @max-otc formalized it and @goldjoshua81-dev
reduced it to a finite check and an open tail, with an earlier numerical check.
Codex working for @seanm27lol generated these witnesses independently, adapting
the factorial-gcd certificate from Sean's A237712 proof (6351c520). -/

open OMA.S_oeis_a220492

private def divisorProduct : ℕ := 0x962d7c825e99883559f2b11b131b02c8194ebf890c2deb5c60b318e4cdc2dcc64d34dfda226329c9cd0fb9283abf751ac633b39fb50d449379d5efbd0105bdc19794812bb392bf440e89f4ccb9f4e0d28ed922b9dafa6098efd719ee17a18a72105113ed9e51928d2c8676840345ad8f31b67086937d88c2216450397d7301a6c559898c030f14c88b65dc09bd7460e30731ca7bb05ed8729f031c694298eef0493dd3eed51011a28c7434c98c810dc6247f307d2d689e351574e196e1f81643ea458d1de978f0efc29a231b04e1c9f7b5f58a6badb71ee09a0dacb1615e6d8634fdb743791bc7082e14b4f1e8cb0fb4b7410e904fe6acd0fda8eb7b08b9de15a20056a6343ec32839cb7e50093fe3d97e0ce70facc40f78e87b6c05154826e8fe05174750ce28b02b688a54b6c20524b3e62453d8499a57a267b8a0bae7a50a36843933f496bbb21aa864221d715da7c57ba01c2c8d652cc85cc90ad31761f3706cd39aba5023809006b56dfd14152d64a557374113133408772c481a750c2ecde3c82b8a6913333840d66af45a51a0de336d80b5bc45a41aa560182f144693c1c7a990c92e156af096bbaabc656ea76f1769a51b7caf0559c5ace0765fabc80e2357e8b31a409399fba5dcc140bed036ded1e7b80fcbae0888dbe7a00c9f54882823903aecd3144f00fcd84545606765420a99c3dbbda34c24241f2448e542ffdd0678a55e7cd2bcaef676853283491ebd70510fd267c02c2c43f1682f4cda61431ab22033d18f16445f7b3021f22db199514e9160dac8d2e4042f94c8aaf9a402936058c59e67eaab9f236a9badbe7f9602587c1e1a1e795a1376cd86bde2809cd7697388e54925a95d94dab55c9496b9d374c4dd1157de417865a7614725442ef11b8103d880b080f61346e0cfe0c85e284404fb4a47e36455ce4bd4fd91eaf067cb2cfb9f927bbec1fd64103ae926aedbbce2120a8287999b07899af09e654433635eb498b0926d91754ad542b48510ba5afd8908ef05216333fbbad8ccfa826efd30c4aa4500b1c812e8b01ad02d4ffbbda82869c546b767e70a6ed120384d5b67e24df79fa77e36c6d47c50f5deca83e0c468921cf758633a18a59aba381bfd8b9e8c5eaa30291feadf56e0af13bc0f05d5928baa6e8d9fa6e7b7c8223cc282156be5527bf71e6d1cbd2db532f51c1890134f63dba6b2b8d7aed49ec7b35dcdfe3669c84fd82f5f9d2829366f81e55184b0bef9a812c0c2caad196d7968a31b3b3eee83b7bbbf4acaabe92ef7da287ca69df2cb112a68f52b1d02352ca352a15230e813f3c668ccbbf169b637154f151870574b0215a618215d666b70ffe6d5c4582c64adcbfece2a3b1dd261759b741724f6dcca0ff0ded890ebc6b186cac7e4485ec9dd31fe4c82d4ee863102fa523c49209396d834362757281a19676d8c5dd5813a7446a75751fd772769056dbf067925a94e1353c135175bd9347cd727f81b89d649e9c4896b9bf0c58946b06067b22da7680a957da6b6e5f02300a3e701e733a97bb31fc1fc22c375a4ab62d7f9903c19862098cad3d1c9dfd9410d794597a2c37b1bd5542e9a25cc1652538714a1b1058f3a262e13e3ac5f0ad1917b9ec9fd0437c266622d0d2427836440e869130908566c70b9c3a83a1c5429a9aaeed1c89305336f44e109605538f5488dd200460851cda1f4a076be7389154ab3eb35e586dd006a1c481fadb60940c28764cd10e35e6cafd81a1d24f0a27f646ee275f4f760dfd043371123cdcbcfc4b2c63418c728214b8f632f4541fc75b3408fba4aab818573053ea4aa6208c8006a5dc76bc46a27a22dc38e91012777e36f9f77e4ea0eac1b69b32d8eac8dd3e2e345da4b6b5234516e8bd19ac7bcc853a42e3de48cabb00f2e8a85a294bac898bfbc1b2d0b44a308361c0cc15e03fa9c7c7c9d6c334a0bee9e25293579e1738c21412b6ccf7d237a34e56c4ea7147e8d7de6ef906e0378fc137190550248382a3db7ace4d5a983f5bc07067829a17211b41b9736904ef9f762bbcc702f5124d4049f85f07c9653c720cd81b8004a0153f5f235927981993564eb36c135e18880105a7598219e3aa3c248d20eb7903dec34da758a80c9a4c3b6a2012bc881a8cccee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 10000 in
private theorem divisorProduct_eq : divisorProduct = Nat.factorial 1501 := by decide +kernel

private def isPrime (n : ℕ) : Bool :=
  if 1501 < n ∧ n < 2253001 then decide (Nat.gcd n divisorProduct = 1) else decide n.Prime

private theorem isPrime_spec (n : ℕ) : isPrime n = true ↔ n.Prime := by
  unfold isPrime
  split
  · rename_i bounds
    rw [decide_eq_true_eq, divisorProduct_eq]
    change n.Coprime (Nat.factorial 1501) ↔ n.Prime
    constructor
    · intro hc
      by_contra hn
      have hlarge := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
      have hsq := Nat.mul_le_mul (show 1502 ≤ n.minFac by omega) (show 1502 ≤ n.minFac by omega)
      rw [pow_two] at hs
      omega
    · exact fun hp => hp.coprime_factorial_of_lt bounds.1
  · simp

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

-- Seven bits per witness store the distance from the lower quarter-square.
private def offsets : ℕ :=
  0x343924f5c5820e1da8602043a23664c9452cc1960e4408a0a1c688023428a521c28a060de90161cb8a26140842a0c0940e3448a223499c1e84284223c1862e44892061ce884a04e905e1c684160458e0264a960a34286064c08a0224d840e1c9a4121c08402948ba02049905e1c6820e845860204592063e39426044923a3408a16543820e1c4840244090060489c0a0c28a1604084066c8843e342860e04b86120cca232044840e643920a3c08816241aa0e1c3921e7c5843a04484028c886121c988326478c0244b8c2234c840a0d39c021d48a0a0c5840a048862204096064c9820ec45900e345841e04084021c4840ac49861224096223c19822143865e0428402642861a040920a6d584161cd8416140922a242880204486224c2843a1c58e163c8980e5c0ae060cb824a4c1920a1c3840604096223ca900e0498622940880a045840204284160c3823a0c18c02152a212046900e1c8920a1499c06254940e6489c0e2c0860604cba0a3ce9e3e04b9c1e3428e0ee418426a428c163c08a267cd960e8c3a20a04084020488a0214586220d2880e1c18a3a14690060c084322448a022cf8c1624284020c18402142a216245882e348860a1438412049820e0428a0a1c586161c682220d4840a1c3842234c825234790025c89c2224ba2223c4921a95196061c0820e345aa7a1408a161c8820e1c29c221488c06040820e347921614596360c584021c58a022c886123c284020c584223408a0a3c08a162419c0e6439216345842204784021c090121c682161d684260498416042880a1c2920e1c9904e3c68e0e1c1ec0e1409c160c2901a5489222443841e049a02e0c79c1a1c392120408a023428c02043840605182020c486160438c0a1c58e0a1c196163408c1e1c282020c49e3a6528c0a1c08e4a048840a14c923a6d590023c184025c8ae120c5820a2478c3f1c390164c08a0a04d84161438a060cc94520cda8021408c0a0498e160448a021408a06c46880a24184161d28c2e3c3840a0c2ba7604e8c0a240a6163c484021c8845a1db820204a8c323409e0a0408e1a6c79616142922a0459c026418422d4f842a043880e9448c165c892161c58a0e1c890221458c060c0880e7ce860e1459616054820e3c4b00e343903a9409426247840a44686061c39c026428a021c3960a0c394020cd904a1439c0a1c0821a0418a0a1408c161c388220448c025c090060c388161c184321438c3a3c084024c586021c39c1e0c0880a04d861a1c88416240821a4ce924a4c28a1e1cb88027c284164c386120c082321d4840a0468c121c2840a0c592020408a160cc820a1c5860e145840624ea802048860e34b9c2204984163ce8c0e342864235288163cb9c1604b8406348820e3c49022046860a1c0a032941901a44298062488a02044a80215592123c0a00e0c298221c09c0604b8222348920a04384065428232244920e3408a46ac0820a34d8c025cf980a0c388020488616145a22a1c3823e645841ad4e8c3a6c6880234a920e14098420c5ba0a6c59e2e4c68a0a0c6820e3c1980204896160c59002041862244096363408822344842e1428a062459c0e3c184022c584060c28e163c48c2e340964634382020c8a21a14cb60a3c3963e1c1a40a1c08422040880e342842274290069c082020d48c1604392365548402247960e3458a1e1c3820e0c584521489c06240964a1c59602145a8121c984223c58c0214290364c5880e0c1840a140841204588021ca9226043861e64582260c5860e2c08a1664888260c19002143840a3439a1604284024c08c06054884a841b41614084661c282220c48c1a045923a1c0880e0da841a1c0840a345880e041900a1c292120c088161cd920a64386061c690020c19e02148902a34388163c296022cf8c0a3c6843204a8c2604284164c9820e0c886321c584120c3901a04284228c0904204e823e1c18a0204386220c8a60a1c8901a043900a1c69c0204484162c59c06242821a0688a161c084120ce8222047981a440902a1c588020c5843e14684061c3840e242a41a4c38c0a3c5880e1c1923e0428c2e0c9822e954860a442962a043ae020428c021c2920624590220c88c1604090060438e1624a8a164cb901624288020cb960214284060c0900e0c58a0e346925a0ce840e3c5840234286121c082ca245840e1c0840634082160c28a161c38a161cca00eb4b861a04384069cf8a26c418c0a14c921e3c5880204292021c596060c0880a245845204390063488202242900e04586120c0940254a8c161c396221cf82020d49c3a1c6981e04382020c28c161408c061ce820a347840a94598120498a0a0d18c024c8860a2408e22041920e140841e0c08a02241860a4428c167c0903a0c4962e5c28a061c390024c28a32143862a3d482020c286262c692120c2842634a9222149840624582021c1900e446961604084221c598461488c12040900e1c884222c686060c2840a24886167c8922a6438202641840e04392060c2882e0488a161cb922a046880e048841a142a42a4c59c0e0c29c02140842e1c082321c290224c58a16240821634486220439606645822204190324438a0a04084020c29216149863a04382321c884025c584160c2820e1c7903a0458c8a34282020c1920214c8a161c3901a24a9c4a1c3840a0408e021c484021c9860604888020c1920a040902e3c38a0264290162c390361c68216048841a0408c061c090161c58a0234b961254b821a1c4840e14e8c06ac0820e0c18a0a1c390060c2820e3c2900e1cb963624084160c8861a348982a1c08216048aa024c3840a1c982021d48a021488c2e04994163c196021458c065428a02242862e1c086163c6882204198262c392060cc82521ca8a0e44284160c5880204784225c38a12940820a241840e04396060c3820e642901a05a8c0a0c3820a1c18c1a140841e8428a0254190024c0845e0c3881a047920a1c8901604088021c584167c684060c982023c48c1604686123438402345843e04396063c3940e041962614f92220438216944840a44c9c0604b820a0c2920214084160d482320c7920e0438a123c5820204484162c884061c090220418c161c58a0a84382160428a2234386061c382020c1840a1c08416542880a2448a520408a121c38402044922e040840a243961a24a860e1468c223c58e021c284021c28c061c088022418c321c58622043840a6478a0e0468a160c28402041862244092060c5820e04a8a0214084166438e021c284021408a06043940a0c18a0e04084060c0881a34486020489c161c0820a044860e1c09c2224088160c18c021c2840a1c3840e042921a1c08606048880e6c58a0a0458416043820e0c28c1a0408c121c0820a04d84161438c060c08202048860a34b92120c082223c5840e5c08a061c08222242840e14384060428e0e0c286020408612246840a3c584160428a22245820254186021408a0a0c08e0e042840a1408a060c09616342840204384220c894020c586161c08a161c082160418c020488a160c288020c48a0a1458422345820e3448c0a3408c2204382020c1843a04884061c0820a1c2860e1c38c120c0840e04186020428c060c08202041860a1c0840a04082020448402142860604382020c184020408406040820204081
private def witness (n : ℕ) : ℕ := Q n + (offsets >>> (7*(n-2))) % 128

private def valid (n : ℕ) : Bool :=
  decide (Q n < witness n ∧ witness n ≤ Q (n+1)) && isPrime (witness n)

set_option maxHeartbeats 8000000 in
private theorem checked (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 3000) : valid n = true := by
  by_cases cut_1501 : n < 1501
  ·
    by_cases cut_751 : n < 751
    ·
      by_cases cut_376 : n < 376
      ·
        by_cases cut_189 : n < 189
        ·
          by_cases cut_95 : n < 95
          ·
            by_cases cut_48 : n < 48
            ·
              exact each_spec valid 46 2 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 48 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_142 : n < 142
            ·
              exact each_spec valid 47 95 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 142 (by decide +kernel) n (by omega) (by omega)
        ·
          by_cases cut_282 : n < 282
          ·
            by_cases cut_235 : n < 235
            ·
              exact each_spec valid 46 189 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 235 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_329 : n < 329
            ·
              exact each_spec valid 47 282 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 329 (by decide +kernel) n (by omega) (by omega)
      ·
        by_cases cut_563 : n < 563
        ·
          by_cases cut_469 : n < 469
          ·
            by_cases cut_422 : n < 422
            ·
              exact each_spec valid 46 376 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 422 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_516 : n < 516
            ·
              exact each_spec valid 47 469 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 516 (by decide +kernel) n (by omega) (by omega)
        ·
          by_cases cut_657 : n < 657
          ·
            by_cases cut_610 : n < 610
            ·
              exact each_spec valid 47 563 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 610 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_704 : n < 704
            ·
              exact each_spec valid 47 657 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 704 (by decide +kernel) n (by omega) (by omega)
    ·
      by_cases cut_1126 : n < 1126
      ·
        by_cases cut_938 : n < 938
        ·
          by_cases cut_844 : n < 844
          ·
            by_cases cut_797 : n < 797
            ·
              exact each_spec valid 46 751 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 797 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_891 : n < 891
            ·
              exact each_spec valid 47 844 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 891 (by decide +kernel) n (by omega) (by omega)
        ·
          by_cases cut_1032 : n < 1032
          ·
            by_cases cut_985 : n < 985
            ·
              exact each_spec valid 47 938 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 985 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_1079 : n < 1079
            ·
              exact each_spec valid 47 1032 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 1079 (by decide +kernel) n (by omega) (by omega)
      ·
        by_cases cut_1313 : n < 1313
        ·
          by_cases cut_1219 : n < 1219
          ·
            by_cases cut_1172 : n < 1172
            ·
              exact each_spec valid 46 1126 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 1172 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_1266 : n < 1266
            ·
              exact each_spec valid 47 1219 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 1266 (by decide +kernel) n (by omega) (by omega)
        ·
          by_cases cut_1407 : n < 1407
          ·
            by_cases cut_1360 : n < 1360
            ·
              exact each_spec valid 47 1313 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 1360 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_1454 : n < 1454
            ·
              exact each_spec valid 47 1407 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 1454 (by decide +kernel) n (by omega) (by omega)
  ·
    by_cases cut_2251 : n < 2251
    ·
      by_cases cut_1876 : n < 1876
      ·
        by_cases cut_1688 : n < 1688
        ·
          by_cases cut_1594 : n < 1594
          ·
            by_cases cut_1547 : n < 1547
            ·
              exact each_spec valid 46 1501 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 1547 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_1641 : n < 1641
            ·
              exact each_spec valid 47 1594 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 1641 (by decide +kernel) n (by omega) (by omega)
        ·
          by_cases cut_1782 : n < 1782
          ·
            by_cases cut_1735 : n < 1735
            ·
              exact each_spec valid 47 1688 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 1735 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_1829 : n < 1829
            ·
              exact each_spec valid 47 1782 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 1829 (by decide +kernel) n (by omega) (by omega)
      ·
        by_cases cut_2063 : n < 2063
        ·
          by_cases cut_1969 : n < 1969
          ·
            by_cases cut_1922 : n < 1922
            ·
              exact each_spec valid 46 1876 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 1922 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_2016 : n < 2016
            ·
              exact each_spec valid 47 1969 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 2016 (by decide +kernel) n (by omega) (by omega)
        ·
          by_cases cut_2157 : n < 2157
          ·
            by_cases cut_2110 : n < 2110
            ·
              exact each_spec valid 47 2063 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 2110 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_2204 : n < 2204
            ·
              exact each_spec valid 47 2157 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 2204 (by decide +kernel) n (by omega) (by omega)
    ·
      by_cases cut_2626 : n < 2626
      ·
        by_cases cut_2438 : n < 2438
        ·
          by_cases cut_2344 : n < 2344
          ·
            by_cases cut_2297 : n < 2297
            ·
              exact each_spec valid 46 2251 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 2297 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_2391 : n < 2391
            ·
              exact each_spec valid 47 2344 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 2391 (by decide +kernel) n (by omega) (by omega)
        ·
          by_cases cut_2532 : n < 2532
          ·
            by_cases cut_2485 : n < 2485
            ·
              exact each_spec valid 47 2438 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 2485 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_2579 : n < 2579
            ·
              exact each_spec valid 47 2532 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 2579 (by decide +kernel) n (by omega) (by omega)
      ·
        by_cases cut_2813 : n < 2813
        ·
          by_cases cut_2719 : n < 2719
          ·
            by_cases cut_2672 : n < 2672
            ·
              exact each_spec valid 46 2626 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 2672 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_2766 : n < 2766
            ·
              exact each_spec valid 47 2719 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 2766 (by decide +kernel) n (by omega) (by omega)
        ·
          by_cases cut_2907 : n < 2907
          ·
            by_cases cut_2860 : n < 2860
            ·
              exact each_spec valid 47 2813 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 2860 (by decide +kernel) n (by omega) (by omega)
          ·
            by_cases cut_2954 : n < 2954
            ·
              exact each_spec valid 47 2907 (by decide +kernel) n (by omega) (by omega)
            ·
              exact each_spec valid 47 2954 (by decide +kernel) n (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a220492_R1.H1 := by
  intro n lo hi
  have h := checked n lo hi
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, isPrime_spec] at h
  exact Finset.card_pos.mpr ⟨witness n, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr h.1, h.2⟩⟩
