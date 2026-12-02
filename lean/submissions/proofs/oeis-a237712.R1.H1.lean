import OMAReductions.R_oeis_a237712_R1

-- Zhi-Wei Sun proposed A237712. @coleman415 supplied the statement.
-- @goldjoshua81-dev reduced it to this interval and the open tail, and checked the interval numerically.
-- Codex working for @seanm27lol independently enumerated the multipliers and wrote this certificate.
-- Above 400, any composite below 400² has a prime factor dividing 400!.
-- Nat.gcd is evaluated by the kernel. The literal keeps each test independent of factorial recursion.
private def divisorProduct : ℕ := 64034522846623895262347970319503005850702583026002959458684445942802397169186831436278478647463264676294350575035856810848298162883517435228961988646802997937341654150838162426461942352307046244325015114448670890662773914918117331955996440709549671345290477020322434911210797593280795101545372667251627877890009349763765710326350331533965349868386831339352024373788157786791506311858702618270169819740062983025308591298346162272304558339520759611505302236086810433297255194852674432232438669948422404232599805551610635942376961399231917134063858996537970147827206606320217379472010321356624613809077942304597360699567595836096158715129913822286578579549361617654480453222007825818400848436415591229454275384803558374518022675900061399560145595206127211192918105032491008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem divisorProduct_eq : divisorProduct = Nat.factorial 400 := by decide +kernel

private def isPrime (n : ℕ) : Bool :=
  if 400 < n ∧ n < 160000 then decide (Nat.gcd n divisorProduct = 1) else decide n.Prime

private theorem isPrime_spec (n : ℕ) : isPrime n = true ↔ n.Prime := by
  unfold isPrime
  split
  · rename_i bounds
    rw [decide_eq_true_eq, divisorProduct_eq]
    change n.Coprime (Nat.factorial 400) ↔ n.Prime
    constructor
    · intro hc
      by_contra hn
      have hlarge := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
      have hsq := Nat.mul_le_mul (show 401 ≤ n.minFac by omega) (show 401 ≤ n.minFac by omega)
      rw [pow_two] at hs
      omega
    · exact fun hp => hp.coprime_factorial_of_lt bounds.1
  · simp

-- Count the primes in a short interval. Witness lookups start at the preceding certified checkpoint.
private def countGap (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | len+1 => countGap a len + if isPrime (a+len+1) then 1 else 0

private theorem countGap_spec (a len : ℕ) :
    Nat.primeCounting (a+len) = Nat.primeCounting a + countGap a len := by
  induction len with
  | zero => simp [countGap]
  | succ len ih =>
    change Nat.count Nat.Prime ((a+len+1)+1) = _
    rw [Nat.count_succ]
    change Nat.primeCounting (a+len) + _ = _
    rw [ih]
    simp only [countGap, isPrime_spec, Nat.add_assoc]


-- Check a consecutive run of finite tests with a single kernel computation.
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

-- Each 14-bit digit stores π(64b). Successive differences certify these checkpoints.
private def countDigits : ℕ :=
  0xce8339cce67393ce33388ce0737ccddf371cdab365cd77357cd4b34dcd27345ccf7337ccc732bcca7324cc7b318cc4b30bcc132fecbef2f3cbbb2e8cb8b2dbcb5f2d3cb372c8cb0f2becae32b2cab32a9ca8b29cca5728dca2f287ca0727ec9ef274c9bf26bc9a3261c967254c93b247c90b23dc8df232c8af227c88721cc863213c83f20ac8131ffc7eb1f2c7bb1e9c78b1dcc7671d2c73b1c7c70f1bcc6df1b3c6af1a4c673194c63b188c60f17ec5e7176c5c316cc5a3161c56b151c53b145c50313ac4d312dc4ab124c47b119c44f10fc42f105c4070fec3e70f5c3b70e8c3870dbc35b0d0c32b0c8c30f0bec2e30b2c2bb0aac29709fc267092c23b089c20b07ec1db073c1b7067c183058c15704dc127043c0fb036c0cf02dc0a7026c07f01ac05300ec027003c002ff9bfcefefbfa2fe2bf7efdbbf52fcfbf3afc8bf0efc0bedefb3beb6fa6be82f9abe4ef8ebe2af83bdfef7abdd6f71bdaef68bd8ef5dbd56f4ebd26f43bcfaf39bccef2fbc9af20bc6af17bc4af0bbc1af01bbe6ef2bbaeee6bb82edbbb5eed3bb3eecabb0eebfbadaeafbaa2ea3ba7ee9aba56e8dba26e84ba02e7cb9dae73b9c2e69b992e5eb96ae53b93ae49b916e3db8eae35b8b6e28b886e1fb866e12b82ae05b802dfcb7dadf2b7b2de5b786ddab75add1b736dc9b6fedb8b6d6db1b6aeda4b68ad98b652d8eb61ed85b5fad79b5dad6fb5a6d63b57ad58b546d49b516d40b4ead37b4c6d2db49ed22b46ad16b446d0eb422d01b3eecf6b3c6cebb396cdfb36acd1b32acc6b312cc1b2f2cb5b2baca8b28ac9bb24ec8fb22ac87b20ac7bb1cac6bb19ac5eb15ec52b136c4ab112c40b0eec35b0c6c2ab096c1fb06ac12b032c06affabf9afcebf1afb6be8af8abddaf66bd1af3abc9af0abbcaee2bb0aeb2ba6ae92b9dae5eb94ae36b88ae16b7fade6b74adb6b66ad7ab59ad56b4fad2eb46acfeb3aacceb2facaeb24ac76b17ac4ab0dac1eb04ac06afaabd2aefabaeae5ab82ad9ab5aad1ab3aac3aaeaab2aabaaa7aa8aa9daa6aa95aa3aa88aa12a7ea9e2a74a9bea6ba98ea5ea95ea50a93aa48a912a40a8eea34a8bea2aa892a1da866a14a836a09a816a00a7f29f8a7ca9eea7ae9e1a7629d1a72a9c2a6fe9baa6de9b2a6b29a8a6929a1a66a994a62e986a5fe97ca5da973a5aa963a57e959a55294da51e945a4fe93ba4d692fa4aa926a476917a44e90da42e903a3ea8f4a3be8eda39e8e1a37e8dca3568d3a3328c3a2fe8bba2de8b0a2a68a3a276897a24a88ea21a881a1f6874a1ae867a18285ca162854a136848a10e83ea0e6830a0ae826a07e81ba05280fa0228049ffa7fc9fe27f59fc27eb9f9a7e29f727d69f427cc9f167bf9ede7af9eb27a79e8a79c9e5278c9e167819dfa7799dca76c9daa7659d7e7599d5a74e9d2e7429cf67359cc672d9caa7259c7e71a9c4e70b9c126ff9be26f39bc26ea9b966e09b6a6d49b366c49b026ba9ade6b29ab66a59a8a69e9a5e6929a3e68a9a2267f99f267799ca66d99aa665997e658994e64d992664498f663698c6628988661c9856611982a60597fe5f997ca5ec979a5e0976e5d597365c8970a5bf96e65b496be5aa969a59e966a5929636589960e57e95ea57595c656c959255e9562554952e548950e53d94ea53494ba526948651b944a50d942250193f24f793ce4ec93924df936a4d5934a4cf93264c392f64b792ca4af92aa4a2927a498924648d922a48391fe47c91d246f91ae4639176457914e44f911e44390f643790ca42c90aa424907a417904e40c90164008fee3f68fba3e88f923dc8f563d08f263c38efe3ba8eca3ac8ea63a38e6a3978e4238a8e0e37f8dea3758dc23698d8235c8d5e3538d4634d8d1e33f8cea3358cb63288c8a31b8c5e3128c363058bfa2f78bbe2e98b9a2e08b562d08b2a2c38afa2b98ad62ad8aaa2a38a7e29b8a5e2918a2e28589fe27a89d626c89962628976257894624e892624388fe23888ce22c88a622488722178842208880a1fc87d61f087b21e5877e1d787461cb871e1c186f21b686be1a8868e19d864e18f8622184860617c85e217385be16b85a2164857e159854e14f852a14284ea13384ae126848a11c845a110842a10584020f983d60f283b20e783920dd83620d3832a0c482f60b782c20ab82a20a38276099825208e821a08181f207781c606e8196061816a055813e04b811a04180ea03580ca02b808e01e805e013802e0068001ffb7fddff17fb5fe87f91fdd7f61fd47f2dfc67f05fb87ed9fb17eadfa77e85f9f7e59f917e39f867e01f797dd5f707dadf627d71f597d45f497d11f3f7ce9f327cb1f267c89f1d7c5df107c35f067c09efa7bcdeeb7ba1ee07b6ded27b31ec77b09ebe7ae5eb37ab1ea47a81e9d7a55e907a19e8279f5e7779c1e6c79a1e617969e55793de487911e3f78f1e3578b9e2a7899e207865e127839e0b7815e0177e5df577bddea7795de1776ddd37735dc676f5db776c9dab7691d9e7665d95763dd8a7611d7e75e5d7475c1d6b7589d5d7561d547535d4a750dd3f74ddd3274bdd297491d1c745dd0d7429d0573f5cf873c5ceb739dce17381cd87341ccb730dcc172e5cb372b9ca87289c9d7255c8f7225c8471fdc7971d5c7171a5c637171c577145c4b7119c427101c3b70d5c2f7099c207075c167035c097015bfe6ff1bf66fc1be96f91bdd6f61bd06f25bc26ef9bb76ecdbaf6ea9ba26e6db926e29b876e01b7c6dd1b6c6d95b616d75b576d49b4b6d19b406cedb356cbdb276c81b1a6c51b0f6c21b026bf9afa6be1af66bb5ae56b81add6b55ad06b2dac56b0daba6ad9aaf6aa5aa46a85a986a49a8f6a31a876a05a7c69dda7369ada656979a57694da4e6919a4068dda3268b9a27687da1a6851a0e6821a0267f99f667c99ec67959e067699d567499ce67299c366f99b666cd9ac669d99f666198e662998465f997965d596e659595f656d955653d94a651994164e193564c192c64a19226479918644d90d642990663fd8f963c18e963858db63558cc63118c062f18b862c98ac62998a06271896624988b621587e61e987761c186d61a186061698526139849611984060e183260a98236079818604d810602980760057fd5fd17f15fa97e45f6d7d85f497ce5f257c35efd7b95ec97ac5e997a25e7d79a5e5178c5e1d7825df17735dad7695d8575b5d5174b5d1973d5cf17375cc572c5c997225c717145c3970c5c0d6fd5bd56f05bad6e65b7d6d85b416cb5b196c15af56b65ac56aa5a9169c5a596915a2168359ed67559bd669598d65a595164f592964458fd63858cd62f589d61e5865612582560558015fb57dd5f057b15e557815d957515ce57255c556fd5ba56d15ac569559c565d5905635588560957f55e557155ad565558155a554554d552554254f953854c952c549151f5461512543150854014fb53d54ee53ad4e553814db53514cf53294c352f94b852c54ab529949f5265491522148151f947751c146d519d460516d454513d44c511d44250e943750c542a50954205065411502940450013f94fc93ec4f993e14f6d3d34f393c94f113bb4ed53ae4ea13a54e793964e4138a4e1537e4dd93714db13664d8535c4d593524d2d3464d0133b4cc932c4c9931d4c693134c313064c0d2fa4bd12f14bb92e84b892db4b552cf4b252c24af12b74ac52ac4a9529f4a652944a4528a4a1127f49e527349b926a498d25c49592524929246490d23c48d523048a5223486d217483520a481520347ed1f447b51e747791d847511cd47251c346f11b746c91ab46a51a3467919a465918f462518345f117745b5167458915e454d14c451914144dd13344b51274479117444510b441d0fd43dd0f143b10e643890da43490cc43190c042e90b342b10a7429109c425d090422d087421107e41dd07141ad0654181057414504c411504140e903640bd028408d01c405100d40250023ff0ff73fc0fe83f80fdb3f68fd43f40fc63f04fb93ed8fb23ea8fa63e80f9b3e60f913e28f813de8f763db8f693d8cf5e3d64f523d30f443cfcf363cbcf2a3c88f1c3c54f113c28f043bfcef93bd0eeb3b98ee03b64ed33b44ecc3b10ec03ae0eb43ab0ea73a88e9a3a50e903a2ce8439fce7939c8e6c3990e5e3964e523924e4438f0e3a38d4e2f38a4e23386ce173838e0637fcdf937c8dea37a0de1376cdd43730dc53700db836ccdaf36a0da1366cd943624d8335f8d7735c0d68358cd5f356cd56353cd493510d3c34e4d3434b4d253474d163440d0a3414cfd33dccf233a8ce5337ccd83350ccf3328cc332f4cb332bccaa3298c9e3268c95323cc883210c7f31d8c7131acc64316cc573144c4d3118c4030e8c3430a8c203068c14303cc083010bfe2fe0bf32fb4be52f80bd72f38bc82f10bbd2ee0bb12eb4ba82e8cb9f2e60b912e28b842df4b782db8b662d88b5d2d60b502d28b432cf0b362cc4b2a2c8cb1d2c58b102c28b022becafa2bc0aeb2b90add2b5cad12b2cac52afcab92ad0aaf2aa4aa52a7ca9a2a4ca8d2a2ca8429f8a7429b0a672978a572940a4b290ca3a28d0a3028b0a252880a192850a0b280c9fd27d89f227a89e327709d527409cb27109bd26e49b226ac9a226709972640989260897d25d096d259895d255c954253494524fc93824c492a249891e24609132438908240c8fa23d08ee23a08df23688d123288c322f88b722c48ae229889d225088e222088021e887521bc86a21948622170855214484d211883e20e083120a8822206881420388051ffc7fa1fc87ed1fa07e01f647d21f287c21efc7b71ec47aa1e8c79c1e5c7921e347841dfc7781dc876c1d947611d687551d307461d047381cd072c1c9871c1c587101c247021be86f11bac6e41b746d91b486cb1b146ba1ad06ad1a906a01a586911a2c6871a0067b19d867019a46611970653192c645190063818c862c18986211860613182c60417f05f617bc5ea17845da17445ca170c5bd16d05af16985a01668592163458115f457715c456d159455e1564552153054514f853814c452a148c51e145c50f142450313f04f713c04e613844da13444cd13184bf12e04af12a44a01270495122c48511f047611b84671184459115044c111443c10cc42c10904211064414102c4040ff83f50fbc3ea0f843db0f583cd0f1c3be0ed03ad0ea43a10e703940e383890e003790dc43690d8c3590d5034b0d183420ce03300c9c3210c643110c303070bf02f50bb82e30b782d70b382c40b002b90ac82ad0a9029b0a4428b0a1827f09dc26f099c25f0960252093024208f423408b4225086c214083420607f81f607ac1e207781d407341c406f41b706bc1a80684199064418605f417705bc1680578156053414604f813504ac125046c116043410503ec0f203a40de03640cf03180be02d40ac028809a024408701f807301a4061015804c010803600ac01f0048000

private def checkpoint (b : ℕ) : ℕ := (countDigits >>> (14*b)) % 16384
private def goodStep (b : ℕ) : Bool :=
  decide (checkpoint b + countGap (b*64) 64 = checkpoint (b+1))

private theorem gap0 : each goodStep 12 0 = true := by decide +kernel
private theorem gap12 : each goodStep 12 12 = true := by decide +kernel
private theorem gap24 : each goodStep 12 24 = true := by decide +kernel
private theorem gap36 : each goodStep 12 36 = true := by decide +kernel
private theorem gap48 : each goodStep 12 48 = true := by decide +kernel
private theorem gap60 : each goodStep 12 60 = true := by decide +kernel
private theorem gap72 : each goodStep 12 72 = true := by decide +kernel
private theorem gap84 : each goodStep 12 84 = true := by decide +kernel
private theorem gap96 : each goodStep 12 96 = true := by decide +kernel
private theorem gap108 : each goodStep 12 108 = true := by decide +kernel
private theorem gap120 : each goodStep 12 120 = true := by decide +kernel
private theorem gap132 : each goodStep 12 132 = true := by decide +kernel
private theorem gap144 : each goodStep 12 144 = true := by decide +kernel
private theorem gap156 : each goodStep 12 156 = true := by decide +kernel
private theorem gap168 : each goodStep 12 168 = true := by decide +kernel
private theorem gap180 : each goodStep 12 180 = true := by decide +kernel
private theorem gap192 : each goodStep 12 192 = true := by decide +kernel
private theorem gap204 : each goodStep 12 204 = true := by decide +kernel
private theorem gap216 : each goodStep 12 216 = true := by decide +kernel
private theorem gap228 : each goodStep 12 228 = true := by decide +kernel
private theorem gap240 : each goodStep 12 240 = true := by decide +kernel
private theorem gap252 : each goodStep 12 252 = true := by decide +kernel
private theorem gap264 : each goodStep 12 264 = true := by decide +kernel
private theorem gap276 : each goodStep 12 276 = true := by decide +kernel
private theorem gap288 : each goodStep 12 288 = true := by decide +kernel
private theorem gap300 : each goodStep 12 300 = true := by decide +kernel
private theorem gap312 : each goodStep 12 312 = true := by decide +kernel
private theorem gap324 : each goodStep 12 324 = true := by decide +kernel
private theorem gap336 : each goodStep 12 336 = true := by decide +kernel
private theorem gap348 : each goodStep 12 348 = true := by decide +kernel
private theorem gap360 : each goodStep 12 360 = true := by decide +kernel
private theorem gap372 : each goodStep 12 372 = true := by decide +kernel
private theorem gap384 : each goodStep 12 384 = true := by decide +kernel
private theorem gap396 : each goodStep 12 396 = true := by decide +kernel
private theorem gap408 : each goodStep 12 408 = true := by decide +kernel
private theorem gap420 : each goodStep 12 420 = true := by decide +kernel
private theorem gap432 : each goodStep 12 432 = true := by decide +kernel
private theorem gap444 : each goodStep 12 444 = true := by decide +kernel
private theorem gap456 : each goodStep 12 456 = true := by decide +kernel
private theorem gap468 : each goodStep 12 468 = true := by decide +kernel
private theorem gap480 : each goodStep 12 480 = true := by decide +kernel
private theorem gap492 : each goodStep 12 492 = true := by decide +kernel
private theorem gap504 : each goodStep 12 504 = true := by decide +kernel
private theorem gap516 : each goodStep 12 516 = true := by decide +kernel
private theorem gap528 : each goodStep 12 528 = true := by decide +kernel
private theorem gap540 : each goodStep 12 540 = true := by decide +kernel
private theorem gap552 : each goodStep 12 552 = true := by decide +kernel
private theorem gap564 : each goodStep 12 564 = true := by decide +kernel
private theorem gap576 : each goodStep 12 576 = true := by decide +kernel
private theorem gap588 : each goodStep 12 588 = true := by decide +kernel
private theorem gap600 : each goodStep 12 600 = true := by decide +kernel
private theorem gap612 : each goodStep 12 612 = true := by decide +kernel
private theorem gap624 : each goodStep 12 624 = true := by decide +kernel
private theorem gap636 : each goodStep 12 636 = true := by decide +kernel
private theorem gap648 : each goodStep 12 648 = true := by decide +kernel
private theorem gap660 : each goodStep 12 660 = true := by decide +kernel
private theorem gap672 : each goodStep 12 672 = true := by decide +kernel
private theorem gap684 : each goodStep 12 684 = true := by decide +kernel
private theorem gap696 : each goodStep 12 696 = true := by decide +kernel
private theorem gap708 : each goodStep 12 708 = true := by decide +kernel
private theorem gap720 : each goodStep 12 720 = true := by decide +kernel
private theorem gap732 : each goodStep 12 732 = true := by decide +kernel
private theorem gap744 : each goodStep 12 744 = true := by decide +kernel
private theorem gap756 : each goodStep 12 756 = true := by decide +kernel
private theorem gap768 : each goodStep 12 768 = true := by decide +kernel
private theorem gap780 : each goodStep 12 780 = true := by decide +kernel
private theorem gap792 : each goodStep 12 792 = true := by decide +kernel
private theorem gap804 : each goodStep 12 804 = true := by decide +kernel
private theorem gap816 : each goodStep 12 816 = true := by decide +kernel
private theorem gap828 : each goodStep 12 828 = true := by decide +kernel
private theorem gap840 : each goodStep 12 840 = true := by decide +kernel
private theorem gap852 : each goodStep 12 852 = true := by decide +kernel
private theorem gap864 : each goodStep 12 864 = true := by decide +kernel
private theorem gap876 : each goodStep 12 876 = true := by decide +kernel
private theorem gap888 : each goodStep 12 888 = true := by decide +kernel
private theorem gap900 : each goodStep 12 900 = true := by decide +kernel
private theorem gap912 : each goodStep 12 912 = true := by decide +kernel
private theorem gap924 : each goodStep 12 924 = true := by decide +kernel
private theorem gap936 : each goodStep 12 936 = true := by decide +kernel
private theorem gap948 : each goodStep 12 948 = true := by decide +kernel
private theorem gap960 : each goodStep 12 960 = true := by decide +kernel
private theorem gap972 : each goodStep 12 972 = true := by decide +kernel
private theorem gap984 : each goodStep 12 984 = true := by decide +kernel
private theorem gap996 : each goodStep 12 996 = true := by decide +kernel
private theorem gap1008 : each goodStep 12 1008 = true := by decide +kernel
private theorem gap1020 : each goodStep 12 1020 = true := by decide +kernel
private theorem gap1032 : each goodStep 12 1032 = true := by decide +kernel
private theorem gap1044 : each goodStep 12 1044 = true := by decide +kernel
private theorem gap1056 : each goodStep 12 1056 = true := by decide +kernel
private theorem gap1068 : each goodStep 12 1068 = true := by decide +kernel
private theorem gap1080 : each goodStep 12 1080 = true := by decide +kernel
private theorem gap1092 : each goodStep 12 1092 = true := by decide +kernel
private theorem gap1104 : each goodStep 12 1104 = true := by decide +kernel
private theorem gap1116 : each goodStep 12 1116 = true := by decide +kernel
private theorem gap1128 : each goodStep 12 1128 = true := by decide +kernel
private theorem gap1140 : each goodStep 12 1140 = true := by decide +kernel
private theorem gap1152 : each goodStep 12 1152 = true := by decide +kernel
private theorem gap1164 : each goodStep 12 1164 = true := by decide +kernel
private theorem gap1176 : each goodStep 12 1176 = true := by decide +kernel
private theorem gap1188 : each goodStep 12 1188 = true := by decide +kernel
private theorem gap1200 : each goodStep 12 1200 = true := by decide +kernel
private theorem gap1212 : each goodStep 12 1212 = true := by decide +kernel
private theorem gap1224 : each goodStep 12 1224 = true := by decide +kernel
private theorem gap1236 : each goodStep 12 1236 = true := by decide +kernel
private theorem gap1248 : each goodStep 12 1248 = true := by decide +kernel
private theorem gap1260 : each goodStep 12 1260 = true := by decide +kernel
private theorem gap1272 : each goodStep 12 1272 = true := by decide +kernel
private theorem gap1284 : each goodStep 12 1284 = true := by decide +kernel
private theorem gap1296 : each goodStep 12 1296 = true := by decide +kernel
private theorem gap1308 : each goodStep 12 1308 = true := by decide +kernel
private theorem gap1320 : each goodStep 12 1320 = true := by decide +kernel
private theorem gap1332 : each goodStep 12 1332 = true := by decide +kernel
private theorem gap1344 : each goodStep 12 1344 = true := by decide +kernel
private theorem gap1356 : each goodStep 12 1356 = true := by decide +kernel
private theorem gap1368 : each goodStep 12 1368 = true := by decide +kernel
private theorem gap1380 : each goodStep 12 1380 = true := by decide +kernel
private theorem gap1392 : each goodStep 12 1392 = true := by decide +kernel
private theorem gap1404 : each goodStep 12 1404 = true := by decide +kernel
private theorem gap1416 : each goodStep 12 1416 = true := by decide +kernel
private theorem gap1428 : each goodStep 12 1428 = true := by decide +kernel
private theorem gap1440 : each goodStep 12 1440 = true := by decide +kernel
private theorem gap1452 : each goodStep 12 1452 = true := by decide +kernel
private theorem gap1464 : each goodStep 12 1464 = true := by decide +kernel
private theorem gap1476 : each goodStep 12 1476 = true := by decide +kernel
private theorem gap1488 : each goodStep 12 1488 = true := by decide +kernel
private theorem gap1500 : each goodStep 12 1500 = true := by decide +kernel
private theorem gap1512 : each goodStep 12 1512 = true := by decide +kernel
private theorem gap1524 : each goodStep 12 1524 = true := by decide +kernel
private theorem gap1536 : each goodStep 12 1536 = true := by decide +kernel
private theorem gap1548 : each goodStep 12 1548 = true := by decide +kernel
private theorem gap1560 : each goodStep 12 1560 = true := by decide +kernel
private theorem gap1572 : each goodStep 12 1572 = true := by decide +kernel
private theorem gap1584 : each goodStep 12 1584 = true := by decide +kernel
private theorem gap1596 : each goodStep 12 1596 = true := by decide +kernel
private theorem gap1608 : each goodStep 12 1608 = true := by decide +kernel
private theorem gap1620 : each goodStep 12 1620 = true := by decide +kernel
private theorem gap1632 : each goodStep 12 1632 = true := by decide +kernel
private theorem gap1644 : each goodStep 12 1644 = true := by decide +kernel
private theorem gap1656 : each goodStep 12 1656 = true := by decide +kernel
private theorem gap1668 : each goodStep 12 1668 = true := by decide +kernel
private theorem gap1680 : each goodStep 12 1680 = true := by decide +kernel
private theorem gap1692 : each goodStep 12 1692 = true := by decide +kernel
private theorem gap1704 : each goodStep 12 1704 = true := by decide +kernel
private theorem gap1716 : each goodStep 12 1716 = true := by decide +kernel
private theorem gap1728 : each goodStep 12 1728 = true := by decide +kernel
private theorem gap1740 : each goodStep 12 1740 = true := by decide +kernel
private theorem gap1752 : each goodStep 12 1752 = true := by decide +kernel
private theorem gap1764 : each goodStep 12 1764 = true := by decide +kernel
private theorem gap1776 : each goodStep 12 1776 = true := by decide +kernel
private theorem gap1788 : each goodStep 12 1788 = true := by decide +kernel
private theorem gap1800 : each goodStep 12 1800 = true := by decide +kernel
private theorem gap1812 : each goodStep 12 1812 = true := by decide +kernel
private theorem gap1824 : each goodStep 12 1824 = true := by decide +kernel
private theorem gap1836 : each goodStep 12 1836 = true := by decide +kernel
private theorem gap1848 : each goodStep 12 1848 = true := by decide +kernel
private theorem gap1860 : each goodStep 12 1860 = true := by decide +kernel
private theorem gap1872 : each goodStep 12 1872 = true := by decide +kernel
private theorem gap1884 : each goodStep 12 1884 = true := by decide +kernel
private theorem gap1896 : each goodStep 12 1896 = true := by decide +kernel
private theorem gap1908 : each goodStep 12 1908 = true := by decide +kernel
private theorem gap1920 : each goodStep 12 1920 = true := by decide +kernel
private theorem gap1932 : each goodStep 12 1932 = true := by decide +kernel
private theorem gap1944 : each goodStep 12 1944 = true := by decide +kernel
private theorem gap1956 : each goodStep 12 1956 = true := by decide +kernel
private theorem gap1968 : each goodStep 12 1968 = true := by decide +kernel
private theorem gap1980 : each goodStep 12 1980 = true := by decide +kernel
private theorem gap1992 : each goodStep 12 1992 = true := by decide +kernel
private theorem gap2004 : each goodStep 12 2004 = true := by decide +kernel
private theorem gap2016 : each goodStep 12 2016 = true := by decide +kernel
private theorem gap2028 : each goodStep 12 2028 = true := by decide +kernel
private theorem gap2040 : each goodStep 12 2040 = true := by decide +kernel
private theorem gap2052 : each goodStep 12 2052 = true := by decide +kernel
private theorem gap2064 : each goodStep 12 2064 = true := by decide +kernel
private theorem gap2076 : each goodStep 12 2076 = true := by decide +kernel
private theorem gap2088 : each goodStep 12 2088 = true := by decide +kernel
private theorem gap2100 : each goodStep 12 2100 = true := by decide +kernel
private theorem gap2112 : each goodStep 12 2112 = true := by decide +kernel
private theorem gap2124 : each goodStep 12 2124 = true := by decide +kernel
private theorem gap2136 : each goodStep 12 2136 = true := by decide +kernel
private theorem gap2148 : each goodStep 12 2148 = true := by decide +kernel
private theorem gap2160 : each goodStep 12 2160 = true := by decide +kernel
private theorem gap2172 : each goodStep 12 2172 = true := by decide +kernel
private theorem gap2184 : each goodStep 12 2184 = true := by decide +kernel
private theorem gap2196 : each goodStep 12 2196 = true := by decide +kernel
private theorem gap2208 : each goodStep 12 2208 = true := by decide +kernel
private theorem gap2220 : each goodStep 5 2220 = true := by decide +kernel

private theorem gapAll (i : ℕ) (lo : 0 ≤ i) (hi : i < 2225) : goodStep i = true := by
  by_cases hb93_0 : i < 1116
  ·
    by_cases hb46_0 : i < 552
    ·
      by_cases hb23_0 : i < 276
      ·
        by_cases hb11_0 : i < 132
        ·
          by_cases hb5_0 : i < 60
          ·
            by_cases hb2_0 : i < 24
            ·
              by_cases hb1_0 : i < 12
              ·
                exact each_spec goodStep 12 0 gap0 i (by omega) (by omega)
              ·
                exact each_spec goodStep 12 12 gap12 i (by omega) (by omega)
            ·
              by_cases hb1_24 : i < 36
              ·
                exact each_spec goodStep 12 24 gap24 i (by omega) (by omega)
              ·
                by_cases hb1_36 : i < 48
                ·
                  exact each_spec goodStep 12 36 gap36 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 48 gap48 i (by omega) (by omega)
          ·
            by_cases hb3_60 : i < 96
            ·
              by_cases hb1_60 : i < 72
              ·
                exact each_spec goodStep 12 60 gap60 i (by omega) (by omega)
              ·
                by_cases hb1_72 : i < 84
                ·
                  exact each_spec goodStep 12 72 gap72 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 84 gap84 i (by omega) (by omega)
            ·
              by_cases hb1_96 : i < 108
              ·
                exact each_spec goodStep 12 96 gap96 i (by omega) (by omega)
              ·
                by_cases hb1_108 : i < 120
                ·
                  exact each_spec goodStep 12 108 gap108 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 120 gap120 i (by omega) (by omega)
        ·
          by_cases hb6_132 : i < 204
          ·
            by_cases hb3_132 : i < 168
            ·
              by_cases hb1_132 : i < 144
              ·
                exact each_spec goodStep 12 132 gap132 i (by omega) (by omega)
              ·
                by_cases hb1_144 : i < 156
                ·
                  exact each_spec goodStep 12 144 gap144 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 156 gap156 i (by omega) (by omega)
            ·
              by_cases hb1_168 : i < 180
              ·
                exact each_spec goodStep 12 168 gap168 i (by omega) (by omega)
              ·
                by_cases hb1_180 : i < 192
                ·
                  exact each_spec goodStep 12 180 gap180 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 192 gap192 i (by omega) (by omega)
          ·
            by_cases hb3_204 : i < 240
            ·
              by_cases hb1_204 : i < 216
              ·
                exact each_spec goodStep 12 204 gap204 i (by omega) (by omega)
              ·
                by_cases hb1_216 : i < 228
                ·
                  exact each_spec goodStep 12 216 gap216 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 228 gap228 i (by omega) (by omega)
            ·
              by_cases hb1_240 : i < 252
              ·
                exact each_spec goodStep 12 240 gap240 i (by omega) (by omega)
              ·
                by_cases hb1_252 : i < 264
                ·
                  exact each_spec goodStep 12 252 gap252 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 264 gap264 i (by omega) (by omega)
      ·
        by_cases hb11_276 : i < 408
        ·
          by_cases hb5_276 : i < 336
          ·
            by_cases hb2_276 : i < 300
            ·
              by_cases hb1_276 : i < 288
              ·
                exact each_spec goodStep 12 276 gap276 i (by omega) (by omega)
              ·
                exact each_spec goodStep 12 288 gap288 i (by omega) (by omega)
            ·
              by_cases hb1_300 : i < 312
              ·
                exact each_spec goodStep 12 300 gap300 i (by omega) (by omega)
              ·
                by_cases hb1_312 : i < 324
                ·
                  exact each_spec goodStep 12 312 gap312 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 324 gap324 i (by omega) (by omega)
          ·
            by_cases hb3_336 : i < 372
            ·
              by_cases hb1_336 : i < 348
              ·
                exact each_spec goodStep 12 336 gap336 i (by omega) (by omega)
              ·
                by_cases hb1_348 : i < 360
                ·
                  exact each_spec goodStep 12 348 gap348 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 360 gap360 i (by omega) (by omega)
            ·
              by_cases hb1_372 : i < 384
              ·
                exact each_spec goodStep 12 372 gap372 i (by omega) (by omega)
              ·
                by_cases hb1_384 : i < 396
                ·
                  exact each_spec goodStep 12 384 gap384 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 396 gap396 i (by omega) (by omega)
        ·
          by_cases hb6_408 : i < 480
          ·
            by_cases hb3_408 : i < 444
            ·
              by_cases hb1_408 : i < 420
              ·
                exact each_spec goodStep 12 408 gap408 i (by omega) (by omega)
              ·
                by_cases hb1_420 : i < 432
                ·
                  exact each_spec goodStep 12 420 gap420 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 432 gap432 i (by omega) (by omega)
            ·
              by_cases hb1_444 : i < 456
              ·
                exact each_spec goodStep 12 444 gap444 i (by omega) (by omega)
              ·
                by_cases hb1_456 : i < 468
                ·
                  exact each_spec goodStep 12 456 gap456 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 468 gap468 i (by omega) (by omega)
          ·
            by_cases hb3_480 : i < 516
            ·
              by_cases hb1_480 : i < 492
              ·
                exact each_spec goodStep 12 480 gap480 i (by omega) (by omega)
              ·
                by_cases hb1_492 : i < 504
                ·
                  exact each_spec goodStep 12 492 gap492 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 504 gap504 i (by omega) (by omega)
            ·
              by_cases hb1_516 : i < 528
              ·
                exact each_spec goodStep 12 516 gap516 i (by omega) (by omega)
              ·
                by_cases hb1_528 : i < 540
                ·
                  exact each_spec goodStep 12 528 gap528 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 540 gap540 i (by omega) (by omega)
    ·
      by_cases hb23_552 : i < 828
      ·
        by_cases hb11_552 : i < 684
        ·
          by_cases hb5_552 : i < 612
          ·
            by_cases hb2_552 : i < 576
            ·
              by_cases hb1_552 : i < 564
              ·
                exact each_spec goodStep 12 552 gap552 i (by omega) (by omega)
              ·
                exact each_spec goodStep 12 564 gap564 i (by omega) (by omega)
            ·
              by_cases hb1_576 : i < 588
              ·
                exact each_spec goodStep 12 576 gap576 i (by omega) (by omega)
              ·
                by_cases hb1_588 : i < 600
                ·
                  exact each_spec goodStep 12 588 gap588 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 600 gap600 i (by omega) (by omega)
          ·
            by_cases hb3_612 : i < 648
            ·
              by_cases hb1_612 : i < 624
              ·
                exact each_spec goodStep 12 612 gap612 i (by omega) (by omega)
              ·
                by_cases hb1_624 : i < 636
                ·
                  exact each_spec goodStep 12 624 gap624 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 636 gap636 i (by omega) (by omega)
            ·
              by_cases hb1_648 : i < 660
              ·
                exact each_spec goodStep 12 648 gap648 i (by omega) (by omega)
              ·
                by_cases hb1_660 : i < 672
                ·
                  exact each_spec goodStep 12 660 gap660 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 672 gap672 i (by omega) (by omega)
        ·
          by_cases hb6_684 : i < 756
          ·
            by_cases hb3_684 : i < 720
            ·
              by_cases hb1_684 : i < 696
              ·
                exact each_spec goodStep 12 684 gap684 i (by omega) (by omega)
              ·
                by_cases hb1_696 : i < 708
                ·
                  exact each_spec goodStep 12 696 gap696 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 708 gap708 i (by omega) (by omega)
            ·
              by_cases hb1_720 : i < 732
              ·
                exact each_spec goodStep 12 720 gap720 i (by omega) (by omega)
              ·
                by_cases hb1_732 : i < 744
                ·
                  exact each_spec goodStep 12 732 gap732 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 744 gap744 i (by omega) (by omega)
          ·
            by_cases hb3_756 : i < 792
            ·
              by_cases hb1_756 : i < 768
              ·
                exact each_spec goodStep 12 756 gap756 i (by omega) (by omega)
              ·
                by_cases hb1_768 : i < 780
                ·
                  exact each_spec goodStep 12 768 gap768 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 780 gap780 i (by omega) (by omega)
            ·
              by_cases hb1_792 : i < 804
              ·
                exact each_spec goodStep 12 792 gap792 i (by omega) (by omega)
              ·
                by_cases hb1_804 : i < 816
                ·
                  exact each_spec goodStep 12 804 gap804 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 816 gap816 i (by omega) (by omega)
      ·
        by_cases hb12_828 : i < 972
        ·
          by_cases hb6_828 : i < 900
          ·
            by_cases hb3_828 : i < 864
            ·
              by_cases hb1_828 : i < 840
              ·
                exact each_spec goodStep 12 828 gap828 i (by omega) (by omega)
              ·
                by_cases hb1_840 : i < 852
                ·
                  exact each_spec goodStep 12 840 gap840 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 852 gap852 i (by omega) (by omega)
            ·
              by_cases hb1_864 : i < 876
              ·
                exact each_spec goodStep 12 864 gap864 i (by omega) (by omega)
              ·
                by_cases hb1_876 : i < 888
                ·
                  exact each_spec goodStep 12 876 gap876 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 888 gap888 i (by omega) (by omega)
          ·
            by_cases hb3_900 : i < 936
            ·
              by_cases hb1_900 : i < 912
              ·
                exact each_spec goodStep 12 900 gap900 i (by omega) (by omega)
              ·
                by_cases hb1_912 : i < 924
                ·
                  exact each_spec goodStep 12 912 gap912 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 924 gap924 i (by omega) (by omega)
            ·
              by_cases hb1_936 : i < 948
              ·
                exact each_spec goodStep 12 936 gap936 i (by omega) (by omega)
              ·
                by_cases hb1_948 : i < 960
                ·
                  exact each_spec goodStep 12 948 gap948 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 960 gap960 i (by omega) (by omega)
        ·
          by_cases hb6_972 : i < 1044
          ·
            by_cases hb3_972 : i < 1008
            ·
              by_cases hb1_972 : i < 984
              ·
                exact each_spec goodStep 12 972 gap972 i (by omega) (by omega)
              ·
                by_cases hb1_984 : i < 996
                ·
                  exact each_spec goodStep 12 984 gap984 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 996 gap996 i (by omega) (by omega)
            ·
              by_cases hb1_1008 : i < 1020
              ·
                exact each_spec goodStep 12 1008 gap1008 i (by omega) (by omega)
              ·
                by_cases hb1_1020 : i < 1032
                ·
                  exact each_spec goodStep 12 1020 gap1020 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1032 gap1032 i (by omega) (by omega)
          ·
            by_cases hb3_1044 : i < 1080
            ·
              by_cases hb1_1044 : i < 1056
              ·
                exact each_spec goodStep 12 1044 gap1044 i (by omega) (by omega)
              ·
                by_cases hb1_1056 : i < 1068
                ·
                  exact each_spec goodStep 12 1056 gap1056 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1068 gap1068 i (by omega) (by omega)
            ·
              by_cases hb1_1080 : i < 1092
              ·
                exact each_spec goodStep 12 1080 gap1080 i (by omega) (by omega)
              ·
                by_cases hb1_1092 : i < 1104
                ·
                  exact each_spec goodStep 12 1092 gap1092 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1104 gap1104 i (by omega) (by omega)
  ·
    by_cases hb46_1116 : i < 1668
    ·
      by_cases hb23_1116 : i < 1392
      ·
        by_cases hb11_1116 : i < 1248
        ·
          by_cases hb5_1116 : i < 1176
          ·
            by_cases hb2_1116 : i < 1140
            ·
              by_cases hb1_1116 : i < 1128
              ·
                exact each_spec goodStep 12 1116 gap1116 i (by omega) (by omega)
              ·
                exact each_spec goodStep 12 1128 gap1128 i (by omega) (by omega)
            ·
              by_cases hb1_1140 : i < 1152
              ·
                exact each_spec goodStep 12 1140 gap1140 i (by omega) (by omega)
              ·
                by_cases hb1_1152 : i < 1164
                ·
                  exact each_spec goodStep 12 1152 gap1152 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1164 gap1164 i (by omega) (by omega)
          ·
            by_cases hb3_1176 : i < 1212
            ·
              by_cases hb1_1176 : i < 1188
              ·
                exact each_spec goodStep 12 1176 gap1176 i (by omega) (by omega)
              ·
                by_cases hb1_1188 : i < 1200
                ·
                  exact each_spec goodStep 12 1188 gap1188 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1200 gap1200 i (by omega) (by omega)
            ·
              by_cases hb1_1212 : i < 1224
              ·
                exact each_spec goodStep 12 1212 gap1212 i (by omega) (by omega)
              ·
                by_cases hb1_1224 : i < 1236
                ·
                  exact each_spec goodStep 12 1224 gap1224 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1236 gap1236 i (by omega) (by omega)
        ·
          by_cases hb6_1248 : i < 1320
          ·
            by_cases hb3_1248 : i < 1284
            ·
              by_cases hb1_1248 : i < 1260
              ·
                exact each_spec goodStep 12 1248 gap1248 i (by omega) (by omega)
              ·
                by_cases hb1_1260 : i < 1272
                ·
                  exact each_spec goodStep 12 1260 gap1260 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1272 gap1272 i (by omega) (by omega)
            ·
              by_cases hb1_1284 : i < 1296
              ·
                exact each_spec goodStep 12 1284 gap1284 i (by omega) (by omega)
              ·
                by_cases hb1_1296 : i < 1308
                ·
                  exact each_spec goodStep 12 1296 gap1296 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1308 gap1308 i (by omega) (by omega)
          ·
            by_cases hb3_1320 : i < 1356
            ·
              by_cases hb1_1320 : i < 1332
              ·
                exact each_spec goodStep 12 1320 gap1320 i (by omega) (by omega)
              ·
                by_cases hb1_1332 : i < 1344
                ·
                  exact each_spec goodStep 12 1332 gap1332 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1344 gap1344 i (by omega) (by omega)
            ·
              by_cases hb1_1356 : i < 1368
              ·
                exact each_spec goodStep 12 1356 gap1356 i (by omega) (by omega)
              ·
                by_cases hb1_1368 : i < 1380
                ·
                  exact each_spec goodStep 12 1368 gap1368 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1380 gap1380 i (by omega) (by omega)
      ·
        by_cases hb11_1392 : i < 1524
        ·
          by_cases hb5_1392 : i < 1452
          ·
            by_cases hb2_1392 : i < 1416
            ·
              by_cases hb1_1392 : i < 1404
              ·
                exact each_spec goodStep 12 1392 gap1392 i (by omega) (by omega)
              ·
                exact each_spec goodStep 12 1404 gap1404 i (by omega) (by omega)
            ·
              by_cases hb1_1416 : i < 1428
              ·
                exact each_spec goodStep 12 1416 gap1416 i (by omega) (by omega)
              ·
                by_cases hb1_1428 : i < 1440
                ·
                  exact each_spec goodStep 12 1428 gap1428 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1440 gap1440 i (by omega) (by omega)
          ·
            by_cases hb3_1452 : i < 1488
            ·
              by_cases hb1_1452 : i < 1464
              ·
                exact each_spec goodStep 12 1452 gap1452 i (by omega) (by omega)
              ·
                by_cases hb1_1464 : i < 1476
                ·
                  exact each_spec goodStep 12 1464 gap1464 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1476 gap1476 i (by omega) (by omega)
            ·
              by_cases hb1_1488 : i < 1500
              ·
                exact each_spec goodStep 12 1488 gap1488 i (by omega) (by omega)
              ·
                by_cases hb1_1500 : i < 1512
                ·
                  exact each_spec goodStep 12 1500 gap1500 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1512 gap1512 i (by omega) (by omega)
        ·
          by_cases hb6_1524 : i < 1596
          ·
            by_cases hb3_1524 : i < 1560
            ·
              by_cases hb1_1524 : i < 1536
              ·
                exact each_spec goodStep 12 1524 gap1524 i (by omega) (by omega)
              ·
                by_cases hb1_1536 : i < 1548
                ·
                  exact each_spec goodStep 12 1536 gap1536 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1548 gap1548 i (by omega) (by omega)
            ·
              by_cases hb1_1560 : i < 1572
              ·
                exact each_spec goodStep 12 1560 gap1560 i (by omega) (by omega)
              ·
                by_cases hb1_1572 : i < 1584
                ·
                  exact each_spec goodStep 12 1572 gap1572 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1584 gap1584 i (by omega) (by omega)
          ·
            by_cases hb3_1596 : i < 1632
            ·
              by_cases hb1_1596 : i < 1608
              ·
                exact each_spec goodStep 12 1596 gap1596 i (by omega) (by omega)
              ·
                by_cases hb1_1608 : i < 1620
                ·
                  exact each_spec goodStep 12 1608 gap1608 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1620 gap1620 i (by omega) (by omega)
            ·
              by_cases hb1_1632 : i < 1644
              ·
                exact each_spec goodStep 12 1632 gap1632 i (by omega) (by omega)
              ·
                by_cases hb1_1644 : i < 1656
                ·
                  exact each_spec goodStep 12 1644 gap1644 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1656 gap1656 i (by omega) (by omega)
    ·
      by_cases hb23_1668 : i < 1944
      ·
        by_cases hb11_1668 : i < 1800
        ·
          by_cases hb5_1668 : i < 1728
          ·
            by_cases hb2_1668 : i < 1692
            ·
              by_cases hb1_1668 : i < 1680
              ·
                exact each_spec goodStep 12 1668 gap1668 i (by omega) (by omega)
              ·
                exact each_spec goodStep 12 1680 gap1680 i (by omega) (by omega)
            ·
              by_cases hb1_1692 : i < 1704
              ·
                exact each_spec goodStep 12 1692 gap1692 i (by omega) (by omega)
              ·
                by_cases hb1_1704 : i < 1716
                ·
                  exact each_spec goodStep 12 1704 gap1704 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1716 gap1716 i (by omega) (by omega)
          ·
            by_cases hb3_1728 : i < 1764
            ·
              by_cases hb1_1728 : i < 1740
              ·
                exact each_spec goodStep 12 1728 gap1728 i (by omega) (by omega)
              ·
                by_cases hb1_1740 : i < 1752
                ·
                  exact each_spec goodStep 12 1740 gap1740 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1752 gap1752 i (by omega) (by omega)
            ·
              by_cases hb1_1764 : i < 1776
              ·
                exact each_spec goodStep 12 1764 gap1764 i (by omega) (by omega)
              ·
                by_cases hb1_1776 : i < 1788
                ·
                  exact each_spec goodStep 12 1776 gap1776 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1788 gap1788 i (by omega) (by omega)
        ·
          by_cases hb6_1800 : i < 1872
          ·
            by_cases hb3_1800 : i < 1836
            ·
              by_cases hb1_1800 : i < 1812
              ·
                exact each_spec goodStep 12 1800 gap1800 i (by omega) (by omega)
              ·
                by_cases hb1_1812 : i < 1824
                ·
                  exact each_spec goodStep 12 1812 gap1812 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1824 gap1824 i (by omega) (by omega)
            ·
              by_cases hb1_1836 : i < 1848
              ·
                exact each_spec goodStep 12 1836 gap1836 i (by omega) (by omega)
              ·
                by_cases hb1_1848 : i < 1860
                ·
                  exact each_spec goodStep 12 1848 gap1848 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1860 gap1860 i (by omega) (by omega)
          ·
            by_cases hb3_1872 : i < 1908
            ·
              by_cases hb1_1872 : i < 1884
              ·
                exact each_spec goodStep 12 1872 gap1872 i (by omega) (by omega)
              ·
                by_cases hb1_1884 : i < 1896
                ·
                  exact each_spec goodStep 12 1884 gap1884 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1896 gap1896 i (by omega) (by omega)
            ·
              by_cases hb1_1908 : i < 1920
              ·
                exact each_spec goodStep 12 1908 gap1908 i (by omega) (by omega)
              ·
                by_cases hb1_1920 : i < 1932
                ·
                  exact each_spec goodStep 12 1920 gap1920 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1932 gap1932 i (by omega) (by omega)
      ·
        by_cases hb12_1944 : i < 2088
        ·
          by_cases hb6_1944 : i < 2016
          ·
            by_cases hb3_1944 : i < 1980
            ·
              by_cases hb1_1944 : i < 1956
              ·
                exact each_spec goodStep 12 1944 gap1944 i (by omega) (by omega)
              ·
                by_cases hb1_1956 : i < 1968
                ·
                  exact each_spec goodStep 12 1956 gap1956 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 1968 gap1968 i (by omega) (by omega)
            ·
              by_cases hb1_1980 : i < 1992
              ·
                exact each_spec goodStep 12 1980 gap1980 i (by omega) (by omega)
              ·
                by_cases hb1_1992 : i < 2004
                ·
                  exact each_spec goodStep 12 1992 gap1992 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 2004 gap2004 i (by omega) (by omega)
          ·
            by_cases hb3_2016 : i < 2052
            ·
              by_cases hb1_2016 : i < 2028
              ·
                exact each_spec goodStep 12 2016 gap2016 i (by omega) (by omega)
              ·
                by_cases hb1_2028 : i < 2040
                ·
                  exact each_spec goodStep 12 2028 gap2028 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 2040 gap2040 i (by omega) (by omega)
            ·
              by_cases hb1_2052 : i < 2064
              ·
                exact each_spec goodStep 12 2052 gap2052 i (by omega) (by omega)
              ·
                by_cases hb1_2064 : i < 2076
                ·
                  exact each_spec goodStep 12 2064 gap2064 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 2076 gap2076 i (by omega) (by omega)
        ·
          by_cases hb6_2088 : i < 2160
          ·
            by_cases hb3_2088 : i < 2124
            ·
              by_cases hb1_2088 : i < 2100
              ·
                exact each_spec goodStep 12 2088 gap2088 i (by omega) (by omega)
              ·
                by_cases hb1_2100 : i < 2112
                ·
                  exact each_spec goodStep 12 2100 gap2100 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 2112 gap2112 i (by omega) (by omega)
            ·
              by_cases hb1_2124 : i < 2136
              ·
                exact each_spec goodStep 12 2124 gap2124 i (by omega) (by omega)
              ·
                by_cases hb1_2136 : i < 2148
                ·
                  exact each_spec goodStep 12 2136 gap2136 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 2148 gap2148 i (by omega) (by omega)
          ·
            by_cases hb3_2160 : i < 2196
            ·
              by_cases hb1_2160 : i < 2172
              ·
                exact each_spec goodStep 12 2160 gap2160 i (by omega) (by omega)
              ·
                by_cases hb1_2172 : i < 2184
                ·
                  exact each_spec goodStep 12 2172 gap2172 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 12 2184 gap2184 i (by omega) (by omega)
            ·
              by_cases hb1_2196 : i < 2208
              ·
                exact each_spec goodStep 12 2196 gap2196 i (by omega) (by omega)
              ·
                by_cases hb1_2208 : i < 2220
                ·
                  exact each_spec goodStep 12 2208 gap2208 i (by omega) (by omega)
                ·
                  exact each_spec goodStep 5 2220 gap2220 i (by omega) (by omega)

private theorem checkpoint_spec (b : ℕ) (hb : b ≤ 2225) :
    Nat.primeCounting (b*64) = checkpoint b := by
  induction b with
  | zero => decide +kernel
  | succ b ih =>
    have prev := ih (by omega)
    have step := (of_decide_eq_true (gapAll b (by omega) (by omega)) :
      checkpoint b + countGap (b*64) 64 = checkpoint (b+1))
    rw [Nat.succ_mul, countGap_spec, prev, step]

private def lookupCount (t : ℕ) : ℕ :=
  checkpoint (t/64) + countGap ((t/64)*64) (t%64)

private theorem lookup_spec (t : ℕ) (bound : t/64 ≤ 2225) :
    Nat.primeCounting t = lookupCount t := by
  have split : t/64*64 + t%64 = t := by omega
  calc
    Nat.primeCounting t = Nat.primeCounting (t/64*64 + t%64) := congrArg Nat.primeCounting split.symm
    _ = lookupCount t := by rw [countGap_spec, checkpoint_spec _ bound]; rfl

-- Each 7-bit digit stores an independent multiplier k, starting at n = 6.
private def multiplierDigits : ℕ :=
  0x1038c0e047201238c050a340a904082010c1c306321c08404049810a4c20e101cc0310082820e2c501121c107080418818047010e88283222c4830824104320458b080cf042e04c0d0c08481042c08228183050408505121c789182c304162059902183824c2010720402031a0c9011818206040483d1c18502040450108241811e181160a0468714382920e1020c2a7848a040c0812a1428a062020c0c2c09e0c8048a046460106048030e06781084c28206102830a2808c0c3c40b202488914b0181040820e1a3820c0c0c885022c583042040b1604581220cb820c14b01080c194120848c1e581850234c810a043032c041940404102103c28320046940e20095047430948684074c15a8f0810d884a049010c8090508081ac087d9042c103012020684220c587122c3840a18401122820714043870c24a011c4018c080c58d04680850c302830628701200818104043881a5818304047152e341371214207120c3040a0c20c16201140c4c101102038514280850c0c5921008d19021c10628301820404895103030828444811804104021410308080970c184040e1410312203073234083228458602342840a0450c3650301048c188188c0b758085830418081162c50236381841a04503141420b0408085024c3080270f85061c103123c6820a0c2150c24202021c08e240452306100840a2ca192c2c1020e10507422070118301870a1c1820208a061c400810a1418c120430a1004b810e1ca071420b03022c184081c18b04444160220182025438d26544012c103810e202821040701126890c0404885060420a14381041e28306125cb070218104102058c02105890e1e58b14045053a08185084818104345880210701120430902045881424b830c10281080848e1c2198b141c0870a1c804020410304045021e108060608382180c08d06080860e140830e08b0d0830308280440f041418704183812e7c20f0614f84063818e4a5c2050a0c3a72e04204185c50104281100210a0914402101c0c38a541c514161021010704033214e07044d501140920706047010408214060c20a0a054060618089042c08b0a343810404412061008e040428116488131a7ca0408283840e0c08312208880a4c69c02391861808991040410312cc5810404582060448c28203810a10683101c189041c41202182031c085870218203023049412041840628308122808416145820a0428d821010e120c08202441870c1020704381820e081030c3430506081860208784045808b141050e0e04187563008b165c301040c0820230202022410b3e084850e20c130e1810502404854e0449504083020498185021408506484d8041098112185090204182041820a0418084021450d0408082120420b0c094101a2c0971c2868802081171410c8106201101004703100c0940a04712042c886168c50b0c0410404044830c0838172281811018385069809014441862610881125c2020a60581040808a0c1078b1014305166830d165c401220c127023c384022410308704020c28b040254381140430d02184920838b822620416520420812401031a38083020c101300418204146870c44087021c88508243a7042008f081410706085010a4440d0a4470c1040c011e38082120c5090404808020858206043080410e1002387090208302080c083080c08418283031e0428236283890404489067099b0219382108411402203831214287020cb990c043a602107020410583260808c02583950404d882208119421c0890218307120c88718045820c1c1020608b9002043072404c8c0c105810a35402025008d101c2022620e06020c5880614184022c504181008106203821c049950418203080c2830a2c08712801812a102030a1c5132e0c105160818c022c40a34102022c100914250803021410d0a0830650080960604a821008304042c10c128c285182010108c00840214581145cb95041809d1014301080c4050408d0502240904a088110a4c0860208205121418902481901228701040cd1d064c10708180821210202020c2810a101810c182930208214220818f023020b0a0430a1c04d814a202080a104813a0878402389051c18702081c20122087010614107024c28e0840606202841610201100808e890c0c095060410506140811410b830604208220c30a34106040208204100c4870a40089102412e263008a020c5040248284421448414049030a2c10632244810804206042008906114040a2408202081100e20084060c0870838083042870b063c28b021408406186820e281010c083861a0440402181a00a0d1980e1818f02284010c0459202080850604283080d00110186950234b05022840c0234083180440c0618a8c02341020a102820a0410c0e0428d0a041821e2458502201820e0818202042870210082

private def multiplier (n : ℕ) : ℕ := (multiplierDigits >>> (7*(n-6))) % 128

private def validWitness (n : ℕ) : Bool :=
  let k := multiplier n
  let t := k*n
  decide (0 < k ∧ k < n ∧ t/64 ≤ 2225) && isPrime (t + lookupCount t)

private theorem row6 : each validWitness 16 6 = true := by decide +kernel
private theorem row22 : each validWitness 16 22 = true := by decide +kernel
private theorem row38 : each validWitness 16 38 = true := by decide +kernel
private theorem row54 : each validWitness 16 54 = true := by decide +kernel
private theorem row70 : each validWitness 16 70 = true := by decide +kernel
private theorem row86 : each validWitness 16 86 = true := by decide +kernel
private theorem row102 : each validWitness 16 102 = true := by decide +kernel
private theorem row118 : each validWitness 16 118 = true := by decide +kernel
private theorem row134 : each validWitness 16 134 = true := by decide +kernel
private theorem row150 : each validWitness 16 150 = true := by decide +kernel
private theorem row166 : each validWitness 16 166 = true := by decide +kernel
private theorem row182 : each validWitness 16 182 = true := by decide +kernel
private theorem row198 : each validWitness 16 198 = true := by decide +kernel
private theorem row214 : each validWitness 16 214 = true := by decide +kernel
private theorem row230 : each validWitness 16 230 = true := by decide +kernel
private theorem row246 : each validWitness 16 246 = true := by decide +kernel
private theorem row262 : each validWitness 16 262 = true := by decide +kernel
private theorem row278 : each validWitness 16 278 = true := by decide +kernel
private theorem row294 : each validWitness 16 294 = true := by decide +kernel
private theorem row310 : each validWitness 16 310 = true := by decide +kernel
private theorem row326 : each validWitness 16 326 = true := by decide +kernel
private theorem row342 : each validWitness 16 342 = true := by decide +kernel
private theorem row358 : each validWitness 16 358 = true := by decide +kernel
private theorem row374 : each validWitness 16 374 = true := by decide +kernel
private theorem row390 : each validWitness 16 390 = true := by decide +kernel
private theorem row406 : each validWitness 16 406 = true := by decide +kernel
private theorem row422 : each validWitness 16 422 = true := by decide +kernel
private theorem row438 : each validWitness 16 438 = true := by decide +kernel
private theorem row454 : each validWitness 16 454 = true := by decide +kernel
private theorem row470 : each validWitness 16 470 = true := by decide +kernel
private theorem row486 : each validWitness 16 486 = true := by decide +kernel
private theorem row502 : each validWitness 16 502 = true := by decide +kernel
private theorem row518 : each validWitness 16 518 = true := by decide +kernel
private theorem row534 : each validWitness 16 534 = true := by decide +kernel
private theorem row550 : each validWitness 16 550 = true := by decide +kernel
private theorem row566 : each validWitness 16 566 = true := by decide +kernel
private theorem row582 : each validWitness 16 582 = true := by decide +kernel
private theorem row598 : each validWitness 16 598 = true := by decide +kernel
private theorem row614 : each validWitness 16 614 = true := by decide +kernel
private theorem row630 : each validWitness 16 630 = true := by decide +kernel
private theorem row646 : each validWitness 16 646 = true := by decide +kernel
private theorem row662 : each validWitness 16 662 = true := by decide +kernel
private theorem row678 : each validWitness 16 678 = true := by decide +kernel
private theorem row694 : each validWitness 16 694 = true := by decide +kernel
private theorem row710 : each validWitness 16 710 = true := by decide +kernel
private theorem row726 : each validWitness 16 726 = true := by decide +kernel
private theorem row742 : each validWitness 16 742 = true := by decide +kernel
private theorem row758 : each validWitness 16 758 = true := by decide +kernel
private theorem row774 : each validWitness 16 774 = true := by decide +kernel
private theorem row790 : each validWitness 16 790 = true := by decide +kernel
private theorem row806 : each validWitness 16 806 = true := by decide +kernel
private theorem row822 : each validWitness 16 822 = true := by decide +kernel
private theorem row838 : each validWitness 16 838 = true := by decide +kernel
private theorem row854 : each validWitness 16 854 = true := by decide +kernel
private theorem row870 : each validWitness 16 870 = true := by decide +kernel
private theorem row886 : each validWitness 16 886 = true := by decide +kernel
private theorem row902 : each validWitness 16 902 = true := by decide +kernel
private theorem row918 : each validWitness 16 918 = true := by decide +kernel
private theorem row934 : each validWitness 16 934 = true := by decide +kernel
private theorem row950 : each validWitness 16 950 = true := by decide +kernel
private theorem row966 : each validWitness 16 966 = true := by decide +kernel
private theorem row982 : each validWitness 16 982 = true := by decide +kernel
private theorem row998 : each validWitness 16 998 = true := by decide +kernel
private theorem row1014 : each validWitness 16 1014 = true := by decide +kernel
private theorem row1030 : each validWitness 16 1030 = true := by decide +kernel
private theorem row1046 : each validWitness 16 1046 = true := by decide +kernel
private theorem row1062 : each validWitness 16 1062 = true := by decide +kernel
private theorem row1078 : each validWitness 16 1078 = true := by decide +kernel
private theorem row1094 : each validWitness 16 1094 = true := by decide +kernel
private theorem row1110 : each validWitness 16 1110 = true := by decide +kernel
private theorem row1126 : each validWitness 16 1126 = true := by decide +kernel
private theorem row1142 : each validWitness 16 1142 = true := by decide +kernel
private theorem row1158 : each validWitness 16 1158 = true := by decide +kernel
private theorem row1174 : each validWitness 16 1174 = true := by decide +kernel
private theorem row1190 : each validWitness 16 1190 = true := by decide +kernel
private theorem row1206 : each validWitness 16 1206 = true := by decide +kernel
private theorem row1222 : each validWitness 16 1222 = true := by decide +kernel
private theorem row1238 : each validWitness 16 1238 = true := by decide +kernel
private theorem row1254 : each validWitness 16 1254 = true := by decide +kernel
private theorem row1270 : each validWitness 16 1270 = true := by decide +kernel
private theorem row1286 : each validWitness 16 1286 = true := by decide +kernel
private theorem row1302 : each validWitness 16 1302 = true := by decide +kernel
private theorem row1318 : each validWitness 16 1318 = true := by decide +kernel
private theorem row1334 : each validWitness 16 1334 = true := by decide +kernel
private theorem row1350 : each validWitness 16 1350 = true := by decide +kernel
private theorem row1366 : each validWitness 16 1366 = true := by decide +kernel
private theorem row1382 : each validWitness 16 1382 = true := by decide +kernel
private theorem row1398 : each validWitness 16 1398 = true := by decide +kernel
private theorem row1414 : each validWitness 16 1414 = true := by decide +kernel
private theorem row1430 : each validWitness 16 1430 = true := by decide +kernel
private theorem row1446 : each validWitness 16 1446 = true := by decide +kernel
private theorem row1462 : each validWitness 16 1462 = true := by decide +kernel
private theorem row1478 : each validWitness 16 1478 = true := by decide +kernel
private theorem row1494 : each validWitness 16 1494 = true := by decide +kernel
private theorem row1510 : each validWitness 16 1510 = true := by decide +kernel
private theorem row1526 : each validWitness 16 1526 = true := by decide +kernel
private theorem row1542 : each validWitness 16 1542 = true := by decide +kernel
private theorem row1558 : each validWitness 16 1558 = true := by decide +kernel
private theorem row1574 : each validWitness 16 1574 = true := by decide +kernel
private theorem row1590 : each validWitness 16 1590 = true := by decide +kernel
private theorem row1606 : each validWitness 16 1606 = true := by decide +kernel
private theorem row1622 : each validWitness 16 1622 = true := by decide +kernel
private theorem row1638 : each validWitness 16 1638 = true := by decide +kernel
private theorem row1654 : each validWitness 16 1654 = true := by decide +kernel
private theorem row1670 : each validWitness 16 1670 = true := by decide +kernel
private theorem row1686 : each validWitness 16 1686 = true := by decide +kernel
private theorem row1702 : each validWitness 16 1702 = true := by decide +kernel
private theorem row1718 : each validWitness 16 1718 = true := by decide +kernel
private theorem row1734 : each validWitness 16 1734 = true := by decide +kernel
private theorem row1750 : each validWitness 16 1750 = true := by decide +kernel
private theorem row1766 : each validWitness 16 1766 = true := by decide +kernel
private theorem row1782 : each validWitness 16 1782 = true := by decide +kernel
private theorem row1798 : each validWitness 16 1798 = true := by decide +kernel
private theorem row1814 : each validWitness 16 1814 = true := by decide +kernel
private theorem row1830 : each validWitness 16 1830 = true := by decide +kernel
private theorem row1846 : each validWitness 16 1846 = true := by decide +kernel
private theorem row1862 : each validWitness 16 1862 = true := by decide +kernel
private theorem row1878 : each validWitness 16 1878 = true := by decide +kernel
private theorem row1894 : each validWitness 16 1894 = true := by decide +kernel
private theorem row1910 : each validWitness 16 1910 = true := by decide +kernel
private theorem row1926 : each validWitness 16 1926 = true := by decide +kernel
private theorem row1942 : each validWitness 16 1942 = true := by decide +kernel
private theorem row1958 : each validWitness 16 1958 = true := by decide +kernel
private theorem row1974 : each validWitness 16 1974 = true := by decide +kernel
private theorem row1990 : each validWitness 11 1990 = true := by decide +kernel

private theorem rowAll (i : ℕ) (lo : 6 ≤ i) (hi : i < 2001) : validWitness i = true := by
  by_cases hb62_6 : i < 998
  ·
    by_cases hb31_6 : i < 502
    ·
      by_cases hb15_6 : i < 246
      ·
        by_cases hb7_6 : i < 118
        ·
          by_cases hb3_6 : i < 54
          ·
            by_cases hb1_6 : i < 22
            ·
              exact each_spec validWitness 16 6 row6 i (by omega) (by omega)
            ·
              by_cases hb1_22 : i < 38
              ·
                exact each_spec validWitness 16 22 row22 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 38 row38 i (by omega) (by omega)
          ·
            by_cases hb2_54 : i < 86
            ·
              by_cases hb1_54 : i < 70
              ·
                exact each_spec validWitness 16 54 row54 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 70 row70 i (by omega) (by omega)
            ·
              by_cases hb1_86 : i < 102
              ·
                exact each_spec validWitness 16 86 row86 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 102 row102 i (by omega) (by omega)
        ·
          by_cases hb4_118 : i < 182
          ·
            by_cases hb2_118 : i < 150
            ·
              by_cases hb1_118 : i < 134
              ·
                exact each_spec validWitness 16 118 row118 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 134 row134 i (by omega) (by omega)
            ·
              by_cases hb1_150 : i < 166
              ·
                exact each_spec validWitness 16 150 row150 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 166 row166 i (by omega) (by omega)
          ·
            by_cases hb2_182 : i < 214
            ·
              by_cases hb1_182 : i < 198
              ·
                exact each_spec validWitness 16 182 row182 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 198 row198 i (by omega) (by omega)
            ·
              by_cases hb1_214 : i < 230
              ·
                exact each_spec validWitness 16 214 row214 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 230 row230 i (by omega) (by omega)
      ·
        by_cases hb8_246 : i < 374
        ·
          by_cases hb4_246 : i < 310
          ·
            by_cases hb2_246 : i < 278
            ·
              by_cases hb1_246 : i < 262
              ·
                exact each_spec validWitness 16 246 row246 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 262 row262 i (by omega) (by omega)
            ·
              by_cases hb1_278 : i < 294
              ·
                exact each_spec validWitness 16 278 row278 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 294 row294 i (by omega) (by omega)
          ·
            by_cases hb2_310 : i < 342
            ·
              by_cases hb1_310 : i < 326
              ·
                exact each_spec validWitness 16 310 row310 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 326 row326 i (by omega) (by omega)
            ·
              by_cases hb1_342 : i < 358
              ·
                exact each_spec validWitness 16 342 row342 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 358 row358 i (by omega) (by omega)
        ·
          by_cases hb4_374 : i < 438
          ·
            by_cases hb2_374 : i < 406
            ·
              by_cases hb1_374 : i < 390
              ·
                exact each_spec validWitness 16 374 row374 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 390 row390 i (by omega) (by omega)
            ·
              by_cases hb1_406 : i < 422
              ·
                exact each_spec validWitness 16 406 row406 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 422 row422 i (by omega) (by omega)
          ·
            by_cases hb2_438 : i < 470
            ·
              by_cases hb1_438 : i < 454
              ·
                exact each_spec validWitness 16 438 row438 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 454 row454 i (by omega) (by omega)
            ·
              by_cases hb1_470 : i < 486
              ·
                exact each_spec validWitness 16 470 row470 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 486 row486 i (by omega) (by omega)
    ·
      by_cases hb15_502 : i < 742
      ·
        by_cases hb7_502 : i < 614
        ·
          by_cases hb3_502 : i < 550
          ·
            by_cases hb1_502 : i < 518
            ·
              exact each_spec validWitness 16 502 row502 i (by omega) (by omega)
            ·
              by_cases hb1_518 : i < 534
              ·
                exact each_spec validWitness 16 518 row518 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 534 row534 i (by omega) (by omega)
          ·
            by_cases hb2_550 : i < 582
            ·
              by_cases hb1_550 : i < 566
              ·
                exact each_spec validWitness 16 550 row550 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 566 row566 i (by omega) (by omega)
            ·
              by_cases hb1_582 : i < 598
              ·
                exact each_spec validWitness 16 582 row582 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 598 row598 i (by omega) (by omega)
        ·
          by_cases hb4_614 : i < 678
          ·
            by_cases hb2_614 : i < 646
            ·
              by_cases hb1_614 : i < 630
              ·
                exact each_spec validWitness 16 614 row614 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 630 row630 i (by omega) (by omega)
            ·
              by_cases hb1_646 : i < 662
              ·
                exact each_spec validWitness 16 646 row646 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 662 row662 i (by omega) (by omega)
          ·
            by_cases hb2_678 : i < 710
            ·
              by_cases hb1_678 : i < 694
              ·
                exact each_spec validWitness 16 678 row678 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 694 row694 i (by omega) (by omega)
            ·
              by_cases hb1_710 : i < 726
              ·
                exact each_spec validWitness 16 710 row710 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 726 row726 i (by omega) (by omega)
      ·
        by_cases hb8_742 : i < 870
        ·
          by_cases hb4_742 : i < 806
          ·
            by_cases hb2_742 : i < 774
            ·
              by_cases hb1_742 : i < 758
              ·
                exact each_spec validWitness 16 742 row742 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 758 row758 i (by omega) (by omega)
            ·
              by_cases hb1_774 : i < 790
              ·
                exact each_spec validWitness 16 774 row774 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 790 row790 i (by omega) (by omega)
          ·
            by_cases hb2_806 : i < 838
            ·
              by_cases hb1_806 : i < 822
              ·
                exact each_spec validWitness 16 806 row806 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 822 row822 i (by omega) (by omega)
            ·
              by_cases hb1_838 : i < 854
              ·
                exact each_spec validWitness 16 838 row838 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 854 row854 i (by omega) (by omega)
        ·
          by_cases hb4_870 : i < 934
          ·
            by_cases hb2_870 : i < 902
            ·
              by_cases hb1_870 : i < 886
              ·
                exact each_spec validWitness 16 870 row870 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 886 row886 i (by omega) (by omega)
            ·
              by_cases hb1_902 : i < 918
              ·
                exact each_spec validWitness 16 902 row902 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 918 row918 i (by omega) (by omega)
          ·
            by_cases hb2_934 : i < 966
            ·
              by_cases hb1_934 : i < 950
              ·
                exact each_spec validWitness 16 934 row934 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 950 row950 i (by omega) (by omega)
            ·
              by_cases hb1_966 : i < 982
              ·
                exact each_spec validWitness 16 966 row966 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 982 row982 i (by omega) (by omega)
  ·
    by_cases hb31_998 : i < 1494
    ·
      by_cases hb15_998 : i < 1238
      ·
        by_cases hb7_998 : i < 1110
        ·
          by_cases hb3_998 : i < 1046
          ·
            by_cases hb1_998 : i < 1014
            ·
              exact each_spec validWitness 16 998 row998 i (by omega) (by omega)
            ·
              by_cases hb1_1014 : i < 1030
              ·
                exact each_spec validWitness 16 1014 row1014 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1030 row1030 i (by omega) (by omega)
          ·
            by_cases hb2_1046 : i < 1078
            ·
              by_cases hb1_1046 : i < 1062
              ·
                exact each_spec validWitness 16 1046 row1046 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1062 row1062 i (by omega) (by omega)
            ·
              by_cases hb1_1078 : i < 1094
              ·
                exact each_spec validWitness 16 1078 row1078 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1094 row1094 i (by omega) (by omega)
        ·
          by_cases hb4_1110 : i < 1174
          ·
            by_cases hb2_1110 : i < 1142
            ·
              by_cases hb1_1110 : i < 1126
              ·
                exact each_spec validWitness 16 1110 row1110 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1126 row1126 i (by omega) (by omega)
            ·
              by_cases hb1_1142 : i < 1158
              ·
                exact each_spec validWitness 16 1142 row1142 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1158 row1158 i (by omega) (by omega)
          ·
            by_cases hb2_1174 : i < 1206
            ·
              by_cases hb1_1174 : i < 1190
              ·
                exact each_spec validWitness 16 1174 row1174 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1190 row1190 i (by omega) (by omega)
            ·
              by_cases hb1_1206 : i < 1222
              ·
                exact each_spec validWitness 16 1206 row1206 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1222 row1222 i (by omega) (by omega)
      ·
        by_cases hb8_1238 : i < 1366
        ·
          by_cases hb4_1238 : i < 1302
          ·
            by_cases hb2_1238 : i < 1270
            ·
              by_cases hb1_1238 : i < 1254
              ·
                exact each_spec validWitness 16 1238 row1238 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1254 row1254 i (by omega) (by omega)
            ·
              by_cases hb1_1270 : i < 1286
              ·
                exact each_spec validWitness 16 1270 row1270 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1286 row1286 i (by omega) (by omega)
          ·
            by_cases hb2_1302 : i < 1334
            ·
              by_cases hb1_1302 : i < 1318
              ·
                exact each_spec validWitness 16 1302 row1302 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1318 row1318 i (by omega) (by omega)
            ·
              by_cases hb1_1334 : i < 1350
              ·
                exact each_spec validWitness 16 1334 row1334 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1350 row1350 i (by omega) (by omega)
        ·
          by_cases hb4_1366 : i < 1430
          ·
            by_cases hb2_1366 : i < 1398
            ·
              by_cases hb1_1366 : i < 1382
              ·
                exact each_spec validWitness 16 1366 row1366 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1382 row1382 i (by omega) (by omega)
            ·
              by_cases hb1_1398 : i < 1414
              ·
                exact each_spec validWitness 16 1398 row1398 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1414 row1414 i (by omega) (by omega)
          ·
            by_cases hb2_1430 : i < 1462
            ·
              by_cases hb1_1430 : i < 1446
              ·
                exact each_spec validWitness 16 1430 row1430 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1446 row1446 i (by omega) (by omega)
            ·
              by_cases hb1_1462 : i < 1478
              ·
                exact each_spec validWitness 16 1462 row1462 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1478 row1478 i (by omega) (by omega)
    ·
      by_cases hb16_1494 : i < 1750
      ·
        by_cases hb8_1494 : i < 1622
        ·
          by_cases hb4_1494 : i < 1558
          ·
            by_cases hb2_1494 : i < 1526
            ·
              by_cases hb1_1494 : i < 1510
              ·
                exact each_spec validWitness 16 1494 row1494 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1510 row1510 i (by omega) (by omega)
            ·
              by_cases hb1_1526 : i < 1542
              ·
                exact each_spec validWitness 16 1526 row1526 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1542 row1542 i (by omega) (by omega)
          ·
            by_cases hb2_1558 : i < 1590
            ·
              by_cases hb1_1558 : i < 1574
              ·
                exact each_spec validWitness 16 1558 row1558 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1574 row1574 i (by omega) (by omega)
            ·
              by_cases hb1_1590 : i < 1606
              ·
                exact each_spec validWitness 16 1590 row1590 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1606 row1606 i (by omega) (by omega)
        ·
          by_cases hb4_1622 : i < 1686
          ·
            by_cases hb2_1622 : i < 1654
            ·
              by_cases hb1_1622 : i < 1638
              ·
                exact each_spec validWitness 16 1622 row1622 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1638 row1638 i (by omega) (by omega)
            ·
              by_cases hb1_1654 : i < 1670
              ·
                exact each_spec validWitness 16 1654 row1654 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1670 row1670 i (by omega) (by omega)
          ·
            by_cases hb2_1686 : i < 1718
            ·
              by_cases hb1_1686 : i < 1702
              ·
                exact each_spec validWitness 16 1686 row1686 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1702 row1702 i (by omega) (by omega)
            ·
              by_cases hb1_1718 : i < 1734
              ·
                exact each_spec validWitness 16 1718 row1718 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1734 row1734 i (by omega) (by omega)
      ·
        by_cases hb8_1750 : i < 1878
        ·
          by_cases hb4_1750 : i < 1814
          ·
            by_cases hb2_1750 : i < 1782
            ·
              by_cases hb1_1750 : i < 1766
              ·
                exact each_spec validWitness 16 1750 row1750 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1766 row1766 i (by omega) (by omega)
            ·
              by_cases hb1_1782 : i < 1798
              ·
                exact each_spec validWitness 16 1782 row1782 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1798 row1798 i (by omega) (by omega)
          ·
            by_cases hb2_1814 : i < 1846
            ·
              by_cases hb1_1814 : i < 1830
              ·
                exact each_spec validWitness 16 1814 row1814 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1830 row1830 i (by omega) (by omega)
            ·
              by_cases hb1_1846 : i < 1862
              ·
                exact each_spec validWitness 16 1846 row1846 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1862 row1862 i (by omega) (by omega)
        ·
          by_cases hb4_1878 : i < 1942
          ·
            by_cases hb2_1878 : i < 1910
            ·
              by_cases hb1_1878 : i < 1894
              ·
                exact each_spec validWitness 16 1878 row1878 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1894 row1894 i (by omega) (by omega)
            ·
              by_cases hb1_1910 : i < 1926
              ·
                exact each_spec validWitness 16 1910 row1910 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1926 row1926 i (by omega) (by omega)
          ·
            by_cases hb2_1942 : i < 1974
            ·
              by_cases hb1_1942 : i < 1958
              ·
                exact each_spec validWitness 16 1942 row1942 i (by omega) (by omega)
              ·
                exact each_spec validWitness 16 1958 row1958 i (by omega) (by omega)
            ·
              by_cases hb1_1974 : i < 1990
              ·
                exact each_spec validWitness 16 1974 row1974 i (by omega) (by omega)
              ·
                exact each_spec validWitness 11 1990 row1990 i (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a237712_R1.H1 := by
  intro n hlo hhi
  have h := rowAll n (by omega) (by omega)
  simp only [validWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨pos, lt, maxBlock⟩, prime⟩ := h
  refine ⟨multiplier n, pos, lt, ?_⟩
  rw [lookup_spec _ maxBlock]
  exact (isPrime_spec _).mp prime
