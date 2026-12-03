import OMAReductions.R_oeis_a244290_R1

-- Thomas Ordowski posed the conjecture. @JeremyDevs formalized it.
-- Robert Israel tabulated the sequence, and @goldjoshua81-dev supplied the reduction
-- and an earlier numerical check. Codex working for Sean independently enumerated
-- the Bézout witnesses and wrote the Lean proof using Sean's finite certificate method.
namespace A244290Certificate
private def qualifies (p : ℕ) : Prop := p.Prime ∧ (p = 2 ∨ p % 4 = 1)
private instance (p : ℕ) : Decidable (qualifies p) := by unfold qualifies; infer_instance
private def tally (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally start k + if qualifies (start+k) then 1 else 0
private theorem tally_count (start len : ℕ) :
    Nat.count qualifies start + tally start len = Nat.count qualifies (start+len) := by
  induction len with
  | zero => simp [tally]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ]
    simpa only [tally, ← Nat.add_assoc, ih]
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


private def pointBlock : Nat → Nat
  | 0 => 0x27a04e40928119022a043408080f101d2039406280c1016a02b404e8095011201c4036806500c20164024803d006a00a4012801d002200340028002
  | 1 => 0x5ea0b7416282bd054a0a8414a828d050209a4132825904a2090411c822d043a08240fe81cd039207040d881a5033206440c6818502ea05840ae8151
  | 2 => 0x9521274240846908ba11542248445085a109420c840907fa0fd41f883e507a20ee41d683a907420dc41b6835906aa0cf419a8329063a0c1418082f9
  | 3 => 0xd3a1a1433c86650caa193432486410c7a184430685d50ba217242d685990b2a16042b2855d0aa214a428a85110a1213f427084d5099a130425e84b1
  | 4 => 0x10e221a442e885910a221044148821102a20143f687e10f9a1f243da879d0f1a1de43b687610eaa1d443a287090dfa1bc436c86cd0d8a1ae435686a1
  | 5 => 0x150229d45308a49147a28e45188a2113fa27d44ec89ad135226244c2897112b225544a68949126a249448e890511f223d447488e111ba22f445688a5
  | 6 => 0x191231b46308c41186230946088bf517d22f845ee8bb917322e345c48b6516ba2d445968b29162a2c445788aed15ca2b645608abd156a2aa454c8a85
  | 7 => 0x1cfa39d47388e5d1cb238d47108e1d1c1237f46f28dd51b9a37246de8d8d1b0a36046bc8d691aaa34f46968d211a0233c46728cb9196a327464a8c91
  | 8 => 0x214a4274848908520f241a4828903d207240948108ffd1fd23f647e88fb51f5a3e847ca8f591e9a3cc47948f251e1a3be47768ed51da23ae47588e95
  | 9 => 0x25a24b3496092b9256a49f493c9271248248c4914921d241a47d48e891c5234a46848c6918122d245648a29139225a445488290fd21e2432486090b1
  | 10 => 0x2a525494a88950529aa52f4a5894a129325234a3a947128b25134a22942127f24fb49ec93d5273a4e449c0936d26d24d749a49345265a4c6498692fd
  | 11 => 0x2eba5d04b8496f92dda5b94b7096d92d7a5ad4b5496752cda59a4b2a96452c7a58e4b1296192c2a5824ae695c52b8256d4ac8957d2aca5524aa0953d
  | 12 => 0x32f26544ca4994532626454c7e98f531ca6364c6898c1317262b4c4e988530fa61c4c2a984d309260d4c0e97f52fd25f84bea97c92f725e94bca978d
  | 13 => 0x378a6e74dc89b6536b26d54da09b31364a6c14d6a9ac935726ac4d569a8934fa69a4d289a4d346a68b4d109a11340a67f4cf699b5336266a4ccc9981
  | 14 => 0x3bc27714ed29d993b2a7624ebe9d753ae275a4eae9d413a7274d4e909d0939f27384e649cb5394a7264e469c8138aa7114e1e9c2d38327024dec9bd1
  | 15 => 0x403a8044ff09fb53f4a7e74fcc9f913f0a7dd4fa89f493e727c34f809efd3dba7b14f609ead3d427a54f449e713cda7934f249e3d3c4a7804efc9df5
  | 16 => 0x444a8885104a1f543e287a50f2a1dd438286d50d0a195430a85f50aca149428284d5086a0ed418a82e5058a0a1411281f5034a06540a28135016a029
  | 17 => 0x48fa91e5226a441487a90a520ca40547f28f751eaa3c9478a8ec51d6a39546b28d451a2a33546528c25176a2e545c28af514ea291450a89d511ca231
  | 18 => 0x4daa9b25356a6814cd2999532ca6354c529855302a5f94bc297652e6a5bd4b6296752c6a5814a7a94c528ca50149ea937526ca4cd498a92d5250a485
  | 19 => 0x52baa485488a90551daa36546aa8c1517aa20543aa86150baa145424a83d5062a085406a7d14f8a9f053dca79d4f2a9db53aaa74d4e6a9c6537aa6dd
  | 20 => 0x57f2af355deaba9574aae655c6ab6d56d2ad5559eab3155e2ab75566aac55572aa75544aa6d54caa955512aa1d5402a7b54f4a9d55342a5d54b4a965
  | 21 => 0x5d3aba1573cae395c5ab89570cae0d5c02b7156daada95b42b6756c4ad715acab5856a6ad495a3ab3a5670acad5902b1a562cac415872b0d5604abfd
  | 22 => 0x612ac245842b07d60f2c1c582cb0556052c035800aff95feabfb57eeafd15f4abe057beaf755ea2bd357a2af415e52bc45784af055d9abb05758aea5
  | 23 => 0x6592cab594cb28d64eac97592cb2356452c87590ab20963dac7558d8b1a96332c6458b6b16162bac51589cb12d6242c465884b0fd61cac34585cb0a9
  | 24 => 0x6aa2d505a96b51d6a12d3c5a70b4c9694ad275a48b48168dad1a5a2ab4456832d0059feb3f16782cee59d6b3a166f2cd0599ab32565f2cbb5974b2d1
  | 25 => 0x6f92dea5bc6b7756ec2dd75ba4b7456e02dba5b68b6cd6d72dab5b36b6616cb2d935b1ab6316c22d815aeeb5d56b7ad685accb58d6b02d5f5ab8b565
  | 26 => 0x7462e855cf2b9dd739ae685ccab99172fae5e5ca6b941727ae4a5c92b91d7202e385c6eb8d57192e315c4cb87d70e2e195c20b8357042e015bf8b7d5
  | 27 => 0x78e2f195e1abc297822f035e00bbf577c2ef45ddcbbad774aee25dc0bb7176b2ed15d9cbb2d7642ec45d7ebae575c2eb55d66baa9754ae9e5d36ba51
  | 28 => 0x7dc2fb25f62bebd7d72fa85f40be657c82f8a5f0ebe117c12f815ee4bdc17b6af675ec8bd857af2f5d5e96bd217a32f435e78bcdd79a2f2d5e44bc85
  | 29 => 0x82b304d6090c1158223042607cc0bd816302a6048c06d80c30176022c031804b0085ffebff17fd2ff75fe6bfad7f22fdf5fbcbf657eb2fd05f9ebf0d
  | 30 => 0x888b10a6204c3f987e30fb61f0c3bd876b0ea61d2c38d86d30ce6192c2f185bb0b1615ac29d85230a26142c27d84c30956114c219840b07e60dec165
  | 31 => 0x899312f6256c4a58943119622cc451
  | _ => 0
private def point (i : Nat) := (pointBlock (i/32) >>> (15*(i%32))) % 32768
private def qvBlock : Nat → Nat
  | 0 => 0x6aa0000080037e8008ad0006e2001654002228000110000b2002b040016e8001850000040006640000280000d0000920000080001a8006a100000a0003a4000448000290000220000080005680004900006a00001400001000002
  | 1 => 0x75a000314000068001c900bbfa0000140045e80018500004a0000f40000100036d0005ea00229400006801f3900000a000274005c480000500057a0009440004a80000200015a0066c40008c8000c100003a0013840001a800335
  | 2 => 0x3a009014000088096fd0000520001c40010480010100574a008bb400056802d1d000112000008028888002bd008a6201c8640017a8000290000e20004540012c80197900027a000124000a880082900429200043400588800002
  | 3 => 0xa000074000e680003d000022001d540016e84ce250001d2022ad400002831fcd000f6a0027f40051c800eb900021a0076940081e80a30900022a000d64002588014d50003fa001094005428000f1001532000014031f4800002
  | 4 => 0xeaa04e6f4005fa800029004eaa0000080019480000500001a000074030da804c61004bf2000574002e880a80501187203b2b40380c803ae10010e20038d40036682809d00024a00b684001348000020000c2002bb40002c801471
  | 5 => 0x7b820001c4004928002390043d20016b4003b0803821000b920145c4004a68116f51a975200c5740100e8237d10024f20379340000100021d001da2013b0400002801a2100b312000274052ce800025002b8a000a540008c800241
  | 6 => 0x9200d8d400c7281b6850000040049f41327880085d001fd2000314032248018ad0002720383e400e7c846f3d00786a0075d406d2c80011900007a0060d400d2880102500cc020000340007280009500013a06d4a4002668004e1
  | 7 => 0x4938520068b403468801a6900021a005d74000d2800002000cf200009400b1e91fa3106a2aa00acf4000328006d900368207161405af6801d690139e200882408fd28000f10006020027d41779e8132cd03033a02182400008800281
  | 8 => 0x14e5a0055240008080258d02a91a0004f400678800565003f32002bb400bf08078250017d20012a40191a807ced128c3201e184009c880000d02bd320000d4041ee8044ad028e0a023d640001280477d00126a00166400030814c11
  | 9 => 0x17d46a01ace400fa88001c9010ee2003094004ac80809500f1ca01a6d40016e802c09008bb205c6740026080015d0062da0000080138c80001100cc3a0572b401b80803fcd0333ca000cf408930804dc900016a0195f4025c2800151
  | 10 => 0x6163a108eb40fa8080969d005e9a00e4a41bdaa8023c500c39a1aed140f88e8029d504faf2039f140024083cdf1034eb20000080171680427d003f6a003e540000283c4190001d200591400d3e87e55d00114a0001b400c8a801709
  | 11 => 0x1c6a0273040097e814e0d0af5b20001840009280060d00deca0001b40103e80007101056a01b064001fe80135d00411200eb3400060851fcd000022008a74073aa802861001da200d1b4539d881ee8900a8da006a240d280800049
  | 12 => 0x6b2034c54041ae80a3010093c2004c34744b48ed09d0018c22166a40275a80000505879200a9940017a802141001c120006443a7188b1cd9027bf200a9b40178280c3d10060b200408406e288240fd000832075ff40e85e8027b9
  | 13 => 0x1a0000140367a80036d00b6f2000734006c280001100f74203e58402e2684047d0051da009784000ba8015490026920039740182a802e7902c5a20039d400482800a8100bc1a0172240fdf280abdd0003221cb67401d54802ec1
  | 14 => 0xa7362026434002c080013910b86200e32401c6a800b51004c6a0035a401f0480e35108be1a06847495d1280eec9006c9a04f8c42b0bc802f110184420000080a24a815a9186fca2026e340ad8a800eb900485209c8e400efc806371
  | 15 => 0x8812004ad40000280139d03fa421cb2140081c85309500ae02000044009608112f900045a39cc140da52800449111bd201d8840033280127900000a00c2440cddc8b39a101686a072f142a1c4803c6500734200f904010168056b1
  | 16 => 0x51dfa0020840069e82a52d01b36a0028f4023f68006c5005e82065ec4000c280648d00000479c9241824680031d00310a001db4034e28002390016ba0000340001a841c05002c7a005aa44d7ec833ebd03876a5446e40113a800059
  | 17 => 0x3f0920788242822a8000250106d20070641a03480049d00001a0527a424b6680405d0029420002d40e6128001b10146f2000904027668200b102403a00007400212807fed00b64a0be2a400b048003f56bc2420080b42730683be15
  | 18 => 0x4b7a1762240003280000500003a02178401e14801d7100123a000034211a08007cd00356202efb4143ac800002079f2a180ea4008428000110d6c52084844000148082450001e2021b1400036801505102e4202c4c4034b2804681
  | 19 => 0x58a931c840000100009d00357220fa34f00a881674101d61203af045cb8e8040b104539206e1d40c9848000650011c200b384046bc8100150bbdc200109400bc68146690175fa08b9940042880ed550023a20046340654e8124b5
  | 20 => 0x86c927149141231482961d00085a0143b40d6ac8074b903ed3a0b94f4006e481d755007a4200322407382812b8105d6da00061402d7e80183500315a01e0f49283e80020909a18a1734942983480147103670a138f74016ce80003d
  | 21 => 0x107d214ba7400d268162490027b2000c04035968006d90ef602024f74000089071a9000de200a5a4003e481e9550018da019e1409cea81aebd01050a1a71640141081fc1910854a000cf460fc6800005e8b51a0da344028a483f649
  | 22 => 0x3422011ac40e900827c490080da01b9d400bf4804cfd020e520000140e9b2880a6d143b3a0004941a36483193100f7fa017a14000148060ad0007e2005354178708021c100837a0072d40cf9c804d8109837200660400fda83a121
  | 23 => 0x41f7a0923d4071a6854895056b2205c7d43f4b6800fd1022cba04f7240009eb99ebd000d720631f4a99708238a90001d20006c4008d28000020013120b8b741f4968071f512784a001fb4c4b7e8001c90d6c5a1590d40588c800a3d
  | 24 => 0x7aea06c014000010585e9060afa000044020b280c97900dac20788a406a0a85cfa5002b6a6c1e74061b883ea41205172000014059d286d1d501bb8a164b244451c800161006cb2d99d1422c08829ac100009202bb94a992e820dc1
  | 25 => 0x4000574062ca80019101526203f3140c57e86735d00228a0000f40004a87e85900bf3201b4940c1ec8051a10066f20073e4006368cd615043a2a03460425322815a510623d2000014035468012b900e44a195224001e88b8681
  | 26 => 0x55fa2000a341f9d08338e900000a0177c43ea7e803e8100875201132401b2c832605000a120052f45a37e8037c900c68200009405654801d7d00b9ba1902040000680002914bda20059b558f728096d10014420aff040005a806dcd
  | 27 => 0x125420078f4005ae8026591e18021934540990287c171033c620000080032680e52502d1fa016f24388c8c2c7210139d2052004056048125f51173c21ad1540259282742d000ec200004400b1c8019990a80fa0c4f24e99b2829ed5
  | 28 => 0x140962083bf4481ee81e3a903cc9a6de814021d2814b01003c020007f4347428043f1003aba03e834006fe800a810173ba000224119b8a1481d00015a00d544132fc802af1039d7202286405b9a80a129010e6a000044afb0e817281
  | 29 => 0x366d5aa3cdb40007284f78d0291aa2d04e4007ac853de90050c20264a4017588052a527454a008f24a0b2080833500bf42050084000010373510388fa0e15d40089c8002590a6dea2701240cfb68005ad00f0f2000404303aa81a1b9
  | 30 => 0xab5ba0dca740100e800089007c22011ce4143528067e516842200e5f401f4080888500007a0bd8b410b908acd21000e8a014704360f68105e901400209a3243d5c68013d50ecd4a051f441933e8e6a4d083882023a34017948034e1
  | 31 => 0x72f20b77540506c80006d00074203ae040a5148394b1
  | _ => 0
private def qv (i : Nat) := (qvBlock (i/32) >>> (23*(i%32))) % 8388608
private def cvBlock : Nat → Nat
  | 0 => 0x1630105122808410080871208307081c181081418504100820208081
  | 1 => 0x1208785023030d0840885100468e142c28a081c60e060430a0e20289
  | 2 => 0x1a144142a588021a2828316587860834513284030424287051644613
  | 3 => 0x243c99a14341812a5c90728401882e647822814c81102c7890440b18
  | 4 => 0x1e7029d2e8041432441093a30b8a1a20d111c70f180a40d9d222cb04
  | 5 => 0x428881c1610a112a1d1931a743044065115343cb0a265c8083c2c702
  | 6 => 0x28886014e7840640105944a74601147c990445ca0e227439e3214196
  | 7 => 0x3c6920e4a9d4aa38291191a8c3263e9d41b0e1418f3220f0b046c709
  | 8 => 0xc9820216a049a5644b9b4a610271aa0ca31c44a1f06805294234c96
  | 9 => 0x5248c0d54956990e9c2a23ca4f925cbc1102674728345c0ab5860420
  | 10 => 0x589842204c8829384c7070a7489760c940616710164a38ea1065110a
  | 11 => 0x64d05905a7c4a31c582b23accd0f562132c24111af502520502aca1a
  | 12 => 0x16255b20e9db3722a10242874d064a10f322a89a875a70ca818bd48a
  | 13 => 0x5e98091469d6141e69bb82abcf30444cf83328c8b414d5b2908352b0
  | 14 => 0x6e3dd3b04b093248a05a120254b526bc61974f11a72e68112682cdb7
  | 15 => 0x16dd40e0295e297c58f9c6a8c22b34c5cba50c9e873c4c1ae4464e0a
  | 16 => 0x64a443a1e51726785d79a82ac8240edc9b222ccc9c681822f2e34eb0
  | 17 => 0x5c2dd102aec28e6a79f2c6d00b372810126668ceaf78d42c10279c11
  | 18 => 0x8cd052c4a3c2295adc940708cec572141986aa1e883288e2d0509c12
  | 19 => 0x745e43134403a00afd3c0369158a22d1d1c447c6b62e999235c0dcab
  | 20 => 0x2b0db13551593d9059f38729514116d61ad4cd953218f8d8a8008a42
  | 21 => 0x2cc820d7abd4463f28d055254ea082c498c1491bb33895a308025a85
  | 22 => 0x8efc53590c602a9ac8c9484355b73ee2287680c0c790811ca15048b6
  | 23 => 0x993a19d52991b95a6e3353c9ca0d77066cf84bd9c320141951ca5018
  | 24 => 0x888694516704ab44940c11cce54270d274f7210131490191250892bc
  | 25 => 0xa8811860859a0f333224d38b81a84a6a3af6f0452994d1e96980879e
  | 26 => 0x20f993a6cbc5187681304374e0d590521197aaa1cb0eb80ba513e852
  | 27 => 0x6904b850348fb9935d44a64762181045623530234f60786b84355e97
  | 28 => 0x5911fd5675cca148702c12004ad044ad452272434408087bb6e785ce
  | 29 => 0x51388b20882426a234a536eec907ad02d3c711a69a189558a3a21936
  | 30 => 0x9e1482d88aa895a500d53a8d48d9b6bdb3a290cf0b9225da4034ea8a
  | 31 => 0x475a126af6addc
  | _ => 0
private def cv (i : Nat) := (cvBlock (i/32) >>> (7*(i%32))) % 128
private def dvBlock : Nat → Nat
  | 0 => 0xe0d11100e0d100f0d0f0e0c0a0d0b0a0b080a0a090808060705060504030201
  | 1 => 0x1a1b161a1a1719161913121817181413151416131514110f1414131112111210
  | 2 => 0x2022211b1a191d211e1f20201e171c1f1f1c1d1817191d1d171b191c1a161914
  | 3 => 0x2526241f2726282822202326212326251e1c22251f241a2423222022231f1b19
  | 4 => 0x2c252e2428212d29262a2d2c222b262b2a2b232829211f232a27201e26282329
  | 5 => 0x2827312b32332f302e32242e30283131252a232c292e2b2f2c2a2d2f252e2d2f
  | 6 => 0x352d3738282f37372d373633282e3536352c323329303133322c342b2e34342f
  | 7 => 0x3537313b302e2c2b353b31363a303b2d322c2b343a3a3a383439313839323738
  | 8 => 0x413541414033403b303e3c3a343b37323e313a343d3c3b363e353d2e343c3839
  | 9 => 0x38434144373a34404438443b3d363c4131304341403c41353d3e4232313d4139
  | 10 => 0x3b3f49414935473c434647484842464435333b4746413f433c45403e46433d45
  | 11 => 0x3b394c4b3e464c444b494c394638474a3e4b413d494b423a3f4a414a4a3c4745
  | 12 => 0x5050443f50463b3a4e4549474d4a4b4f464f493d4c473a4e40494a434d3e424d
  | 13 => 0x464b54524c4a4751524f3e3d50444d434b504c524e4a503f513e3d4651504841
  | 14 => 0x44564140574b55474f4d565055564c44544855523f3d4e4c5251555343545040
  | 15 => 0x5a4851595a524350415754554852594e554a44434f4940585356584b51545357
  | 16 => 0x4f545d495c5b5155475a505942525b555c4a5a4d5a4c58574b5b5b4e585a564d
  | 17 => 0x55604d5f5e4c605f505b49554f475d4e5d5f5f5750585a52494e5e445e594b5c
  | 18 => 0x475563595c62635a5852614b515c5e465062625f52594c615e5b5d5661474f5f
  | 19 => 0x5564495a6365666166505e4f625f5c65645753615f606455625d575e5964525a
  | 20 => 0x68525b6861505d564d67555958626352685a505e61595f5b675364675167654f
  | 21 => 0x6b616d6c5a626553684f696c646a686756606a6b6b655c5e67645d5f556a5c6a
  | 22 => 0x565c6f6255645b6750636c6d596e66606a5f566e616e6e54536968516d586c5f
  | 23 => 0x55535c6e6a6b6c62686e59646d6a6f70605c52505b66645a6f70706e6f686b6d
  | 24 => 0x5f70535e7471746c6f6e74607368595f65675554647373686d5f67716b6d6c61
  | 25 => 0x5573727777756b76745b615a736d766f70735e6c6862756e5b69647359757471
  | 26 => 0x79696f6b6d7079776a75737976586656617765766871645e786f7869715a5957
  | 27 => 0x716a7a7c7c5d786e64587563717867797b7a73767469655e71777a6d76586a78
  | 28 => 0x776b6e5e745c7c7a797b7e6c7d7e7c617976775f7c667d697d7d7c6e70797c61
  | 29 => 0x7b678077817d6b7b64807f6274727f805f6f5b71736b667d7f7a787f7c7f7573
  | 30 => 0x6a84837c717d688267738166657882605e7a777581707f826c82747d82646281
  | 31 => 0x8065737f6461605f
  | _ => 0
private def dv (i : Nat) := (dvBlock (i/32) >>> (8*(i%32))) % 256
private def xvrawBlock : Nat → Nat
  | 0 => 0x45aa2750e88cb45ba2f117e8a244b21a910688d44ea2c91408a144b227514a8c744e22ad1528a345122751568a644ba28113a89f
  | 1 => 0x45da2b11428b3401a2811988af44c229113a8bb45c21bd1368e644e22a51a68a044222d515089d448a3bd15c8aa44ca2f912e8b7
  | 2 => 0x451a0fd13493c451a29916488e47fa3e1156909454a27523a8b8491200d10889944b224110c8ee448225911c8cb424a2ad19c89d
  | 3 => 0x44e22651628a4451231d172acf455a0151406e146223311a2862448a37d1b296a45622ed16e8e745a22f519a88f435228123489d
  | 4 => 0x43aa6010ce8a347aa27510489c44da28d278927429a2c10fa7d44a9a64124c90f46523311789ec457a40916289d453a34514c8e6
  | 5 => 0x47fa2591988b247ca1e118c90f43da4b5182995611a10d1f0a1a43525ad13a8b343524951408ee494a2a4fb88a446c221511c8b6
  | 6 => 0x45323f11d874f44ea36144c8cc43522b10028e84559f4d1e468348c2394f828ae44c23951d48dc49ba26d15a894449a7ad18287e
  | 7 => 0x6f1215103484e455a36511e89d46122911b8c7736ba1251508be472a6750008514b2a3ed35a8ad45ba340e509b14ec25051448b7
  | 8 => 0x4b6236911c9004e0a2411ae87c470a1ad0aa93d465a2f92008112d1a4991be8a14e1225cfe09113bea509130903463a30d14e78e
  | 9 => 0x5b39ff91e48b349921bd1869474a6a4951068fa48b264d17a88c426227507489a49ca6ad0548384e422e534e90944a24d102888e
  | 10 => 0x39c297140494c48623d94e084f49818753f89053859efd17e6c53d522751f081c422a1911406c6455a3a10a6623466a2511c88ea
  | 11 => 0x43824c90b29bc541a25515e8c13fc22a10868a64a3a465100859474a461154a7444d23f12ea8ed46920acb9473b405a3853b48a6
  | 12 => 0x4409edd2727fe40aa184b9cb69433ac790388a051d23fd170842469a2c963c60a3c5a3f11de97d421a3692fe9e843f1e2538683a
  | 13 => 0x450a280fee8bb494a2c50d889a4a69eb9222a1841da13516086246f236520a8313bfa3550de8c649c244d3589534452d0d216846
  | 14 => 0x532a5851048915c1241905087247c23490427bf556278c99e7db488a6355d49073fd227534a79505a9f813908da4291c451e2825
  | 15 => 0x490a3551388e4503ac3d0dc69748522890ba99a445b0753d88815b524bd0fe8d245023e8f66bf54b427b55d2908487245d1e8932
  | 16 => 0x3a2231d0c89e43daa1b12288784251d9511a80444eb6054a88b8476a304ffa88a469a28512e6b043023a8b04a293aa904d1ee896
  | 17 => 0x4ed1d04da88a43f5a3854d68c044d9e2948091046d22a13d888d4b322d90209ea3dca2650fe801414282d0a68870a3a120db06b7
  | 18 => 0x4722ab915089c451a55523484f439a28553c8c04711f4544689d38398ad0ba8a2565a7b9146954447a5311508df5bb24e9030922
  | 19 => 0x45a0ad513a8934772dd1c2a9be4c99f74af29025049d91382894437a10927499457322f51d69923e4a7f10ec98546d2384fc6995
  | 20 => 0x34db2f53d4709440242cef492b3cc1bd119c778483a34cf70977528a2bd05285742a24d096888a5662a315a28564d219a10688a4
  | 21 => 0x4a92a911e0773431a21500887e59ea4b1134cab43ba40d0e69f0465a4bd36a9e84aa18c91ea7615b2220d7508a00001b1d236a9b
  | 22 => 0x46ea434e8c73b480201d1bc9203f1a2813deb6830822bd492a254a4a06114680145d2154dce8e54802130ed2906565237d1eea46
  | 23 => 0x3c626e12c2ad75139df0be28674c99e25158f534632725a4c723448a2bd19e89d46328a54c28152ce232c7528b33062b1d2d48d0
  | 24 => 0x4821d7d13aa8352ca26923e97149f27ad30e69f4743525294a3e6112281000a853e7abe97148af4170a014fc70644b25a0886766
  | 25 => 0x44ea2c12ea8b23e72660f0061946fa29115067b49b20113b2926485a1290e25553aaa57d5887873a122712568e24902c8917abe6
  | 26 => 0x51f22214dc70a44e24b56d091a488a47921ca64460a1a56e68f348f229129c8f3491abd91428995eaa391e5e94a4372775128824
  | 27 => 0x3f7214d0d283b63f9af135ab173cba2750f09604da24ccccd0a24b31dfcfb49a55b399a12209d143b22890a68565699d6c7dea35
  | 28 => 0x5cb27516729a34f0b1b523e9b742522d0c1e90f47a266d0c68764b822a540ccfc448a0fd4548464fb25692ea9514a2a269a927ae
  | 29 => 0x6ca36e111eaac3be15790d4ace427a58d21490d24ea125a1c9554891e9913aa424e81c311a688632c2e6d3a28783f9a2b95c0776
  | 30 => 0x53c9b0d08889341924793be93f2ff20d104480d44c1c2ce5eb0745ea494c809864b31d24bd88e556fa6fce124f834ba4c509682a
  | 31 => 0x4149d5129c89445aa5492e29fa
  | _ => 0
private def xvraw (i : Nat) := (xvrawBlock (i/32) >>> (13*(i%32))) % 8192
private def xv (i : ℕ) : ℤ := (xvraw i : ℕ) + (-2206 : ℤ)
private def yvrawBlock : Nat → Nat
  | 0 => 0x3cb3de3e23cf3cd3c63db3dc3e23e43df3e73de3da3dc3db3e03de3db3d93de3d53d93d93dc3de3db3da3df3dc3de3dd
  | 1 => 0x3d33dc3db3d93e33dc3d23d33de3d83de3d73d43df3df3a83de3d73d13dc3e23d53d63de3df3d93d83d63df3ce3df3cf
  | 2 => 0x3db3eb3de3683d93d63d23de3b33c03db3d33d93de3993d83cc4253e63e13e43e63e23d23e83e03e63d54013d33c63de
  | 3 => 0x3de3df3d33d83dc3cf3db3cf3d544b3dc42f3c63c83d93ea3e73a33c33d23d43d93c53db3d83d33c73e13e03dc3783de
  | 4 => 0x3eb3323e33d93ab3de3e23de3df3db3d63c141d3d83f140c3a53b03783ad3ce3b63c02f83db3b43cd3de3d93cf3d83d6
  | 5 => 0x38d3e43ce3d03c93e03cc3b53ed3c93bb3772e941f3d23be40a3633de3d33fe3b13dc3cc3a13d74223dc3ae3e33e23dc
  | 6 => 0x3da3963cc3e33de3b83a43d84023dc3fd3c03d145d3ca3e73c63ab4313d83e23bb3be3cc3a93df3db3e43e33bd3db3ec
  | 7 => 0xe240043e3f03d33ab3eb3de3ca3dc3b221544341b3dc3c23b12fb4704053c53d53cf3d93d13d64c23a73d23853dc3d9
  | 8 => 0x3ca3b23de3da3ab3e83d53ec3a13eb3f93933bd3d03a444b47d36e3c13db39a3df41839b3eb37a3de3833c33d53d9446
  | 9 => 0x1d34083be3d936c3fb3bd39b3cb37f3df3a83a23233cd3e242a3de3e03de3af35b3f642a35e3d33d93813e63a23ee3e6
  | 10 => 0x4e82d03b63823da38a3744133a048b3983d33f943f3d547d4ba3de3a03e83eb3f63dc4783d53ce3ff52f3db3e03b63d2
  | 11 => 0x4043563e73a027d3e13db3cb3fc3da3e33d639736d3e83eb3a93d03d628a3de3d836b39d3bc3eb56e3f53df3ad3843da
  | 12 => 0x3e13f737b45c3e93ff6701373e926a4163dc3723b73d43e43c13dc2d65fa4293b03933c941d3c63913183e24af3273ea
  | 13 => 0x3db3dc3df3d739d3d33fc3de3bd42c3772823f74153d64083c03cf3b33e14393c33e73bc3ca3792ee3733de36f3a541e
  | 14 => 0x26d3bb3f63e93cc3a03f63fc3b43c23ed43937a3bb5eb4753c334138a3bd4743de36746561541a3d63d04184113c1445
  | 15 => 0x3cd3b33de3d23d92c34084e73763dc3f538a3eb25f3ce3ed30237d3f73b03dc39e4bd3993943933c939c3ae3b93c03cc
  | 16 => 0x4b83c93e22da4033e839a3ee42442d3e740a3de14d3903d23d73c33ff3ea3d33db3df47c4083d84002ef4334853bf3e2
  | 17 => 0x3324055363dc4053a93c53d83df43827a3a23b43d438e3e93b23dc3e034c46f3df3e743743e2e53e13f33f13fa530437
  | 18 => 0x39829a3dc3de3db3c13d84013f33db37e3c03ae42b3653de4ff3fd3df3dc2753463d93ce3e139c3da3bb3ce34c43c3c4
  | 19 => 0x3ce5393de3e33c836a37d37e3d147552b38c3794543553de3e541437039630c3d33d334240f34e3f43873be3db45f367
  | 20 => 0x44507f3184273ea37f47a3794d24383ba4963993c942c3313af3d343f3ff3fa3825983e839c26c3453e430e3e83f23d8
  | 21 => 0x3b82d23da4014053e941a3f83153583de3ad3ed3c93e93743bb3933ab3b83cc4ba3a948931c3e722a3dca5a4053953c5
  | 22 => 0x3a93913fc49d38a4273b03a84913dc38f35a5c23db3292fd3ab42c3d93e73ce3df3e13a13883f644537e3aa3ad3cf2ec
  | 23 => 0x4d22d434f3473454444bb3fd3734213d204f3d236f30c4093e53d13af3de3c03272f744344c3db3ff3d94303033a03d2
  | 24 => 0x39443b3de2793b33de3d33893ac36d3db5373d419334e2bc1ea3dc46e2134533c83d03d54027fc2f441e3e039e55b49e
  | 25 => 0x3de3d839b3dc3e43ae46842f3cf3d83d65b13b841e3d53ac3b93f03ff54b48b35d3ae4454f83de3873d036e3d23d92fe
  | 26 => 0x3a63ea30c4b83de3a13a23c439d3ba3b83ce3d540f20f38937e3dc36a3cb38f2fe3db3e13ad3c03cf37e3ee2c53e6450
  | 27 => 0x42e40b3e73e13d558639729549d3de3ea34c3623b95542463d040542838f2e153638e2db3ee3dc3e540233f51568f38f
  | 28 => 0x2c431825f2f134f0433c33913f63d83f73993d23db3e73fe3a23d93640183df4213ca4163d23da3c337d38b3de37349e
  | 29 => 0x2400003df3003e64b240033041d3c93cc37f5c340933c3d337446c3de2fe3484e43b53e24142f536f3e04053dc2e6468
  | 30 => 0x27b3ef3e83e141e3b22e33c35f44183f64533e248f40d1a13bf3a94f036a3be4a94803d72573c94ab4ea3e13634253e6
  | 31 => 0x3fd4f63783e03c933631528c
  | _ => 0
private def yvraw (i : Nat) := (yvrawBlock (i/32) >>> (12*(i%32))) % 4096
private def yv (i : ℕ) : ℤ := (yvraw i : ℕ) + (-989 : ℤ)

private def step (i : ℕ) : Bool := decide
  (point i ≤ point (i+1) ∧ tally (point i) (point (i+1)-point i) = 1)
private def valid (i : ℕ) : Bool := decide (i = 0 ∨
  (qualifies (point i) ∧ (qv i).Prime ∧ qv i < point i ^ 2 ∧
   (qv i : ℤ) = xv i ^ 2 + yv i ^ 2 ∧
   (cv i : ℤ) ^ 2 + (dv i : ℤ) ^ 2 = (point i : ℤ) ∧
   (cv i : ℤ) * xv i + (dv i : ℤ) * yv i = 1))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb0 : each step 32 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb32 : each step 32 32 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb64 : each step 32 64 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb96 : each step 32 96 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb128 : each step 32 128 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb160 : each step 32 160 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb192 : each step 32 192 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb224 : each step 32 224 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb256 : each step 32 256 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb288 : each step 32 288 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb320 : each step 32 320 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb352 : each step 32 352 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb384 : each step 32 384 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb416 : each step 32 416 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb448 : each step 32 448 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb480 : each step 32 480 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb512 : each step 32 512 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb544 : each step 32 544 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb576 : each step 32 576 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb608 : each step 32 608 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb640 : each step 32 640 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb672 : each step 32 672 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb704 : each step 32 704 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb736 : each step 32 736 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb768 : each step 32 768 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb800 : each step 32 800 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb832 : each step 32 832 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb864 : each step 32 864 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb896 : each step 32 896 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb928 : each step 32 928 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb960 : each step 32 960 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem stepb992 : each step 7 992 = true := by decide +kernel
private theorem stepAll (i : Nat) (hi : i < 999) : step i = true := by
  by_cases h512 : i < 512
  ·
    by_cases h256 : i < 256
    ·
      by_cases h128 : i < 128
      ·
        by_cases h64 : i < 64
        ·
          by_cases h32 : i < 32
          ·
            exact each_spec step 32 0 stepb0 _ (by omega) (by omega)
          ·
            exact each_spec step 32 32 stepb32 _ (by omega) (by omega)
        ·
          by_cases h96 : i < 96
          ·
            exact each_spec step 32 64 stepb64 _ (by omega) (by omega)
          ·
            exact each_spec step 32 96 stepb96 _ (by omega) (by omega)
      ·
        by_cases h192 : i < 192
        ·
          by_cases h160 : i < 160
          ·
            exact each_spec step 32 128 stepb128 _ (by omega) (by omega)
          ·
            exact each_spec step 32 160 stepb160 _ (by omega) (by omega)
        ·
          by_cases h224 : i < 224
          ·
            exact each_spec step 32 192 stepb192 _ (by omega) (by omega)
          ·
            exact each_spec step 32 224 stepb224 _ (by omega) (by omega)
    ·
      by_cases h384 : i < 384
      ·
        by_cases h320 : i < 320
        ·
          by_cases h288 : i < 288
          ·
            exact each_spec step 32 256 stepb256 _ (by omega) (by omega)
          ·
            exact each_spec step 32 288 stepb288 _ (by omega) (by omega)
        ·
          by_cases h352 : i < 352
          ·
            exact each_spec step 32 320 stepb320 _ (by omega) (by omega)
          ·
            exact each_spec step 32 352 stepb352 _ (by omega) (by omega)
      ·
        by_cases h448 : i < 448
        ·
          by_cases h416 : i < 416
          ·
            exact each_spec step 32 384 stepb384 _ (by omega) (by omega)
          ·
            exact each_spec step 32 416 stepb416 _ (by omega) (by omega)
        ·
          by_cases h480 : i < 480
          ·
            exact each_spec step 32 448 stepb448 _ (by omega) (by omega)
          ·
            exact each_spec step 32 480 stepb480 _ (by omega) (by omega)
  ·
    by_cases h768 : i < 768
    ·
      by_cases h640 : i < 640
      ·
        by_cases h576 : i < 576
        ·
          by_cases h544 : i < 544
          ·
            exact each_spec step 32 512 stepb512 _ (by omega) (by omega)
          ·
            exact each_spec step 32 544 stepb544 _ (by omega) (by omega)
        ·
          by_cases h608 : i < 608
          ·
            exact each_spec step 32 576 stepb576 _ (by omega) (by omega)
          ·
            exact each_spec step 32 608 stepb608 _ (by omega) (by omega)
      ·
        by_cases h704 : i < 704
        ·
          by_cases h672 : i < 672
          ·
            exact each_spec step 32 640 stepb640 _ (by omega) (by omega)
          ·
            exact each_spec step 32 672 stepb672 _ (by omega) (by omega)
        ·
          by_cases h736 : i < 736
          ·
            exact each_spec step 32 704 stepb704 _ (by omega) (by omega)
          ·
            exact each_spec step 32 736 stepb736 _ (by omega) (by omega)
    ·
      by_cases h896 : i < 896
      ·
        by_cases h832 : i < 832
        ·
          by_cases h800 : i < 800
          ·
            exact each_spec step 32 768 stepb768 _ (by omega) (by omega)
          ·
            exact each_spec step 32 800 stepb800 _ (by omega) (by omega)
        ·
          by_cases h864 : i < 864
          ·
            exact each_spec step 32 832 stepb832 _ (by omega) (by omega)
          ·
            exact each_spec step 32 864 stepb864 _ (by omega) (by omega)
      ·
        by_cases h960 : i < 960
        ·
          by_cases h928 : i < 928
          ·
            exact each_spec step 32 896 stepb896 _ (by omega) (by omega)
          ·
            exact each_spec step 32 928 stepb928 _ (by omega) (by omega)
        ·
          by_cases h992 : i < 992
          ·
            exact each_spec step 32 960 stepb960 _ (by omega) (by omega)
          ·
            exact each_spec step 7 992 stepb992 _ (by omega) (by omega)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb0 : each valid 20 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb20 : each valid 20 20 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb40 : each valid 20 40 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb60 : each valid 20 60 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb80 : each valid 20 80 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb100 : each valid 20 100 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb120 : each valid 20 120 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb140 : each valid 20 140 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb160 : each valid 20 160 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb180 : each valid 20 180 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb200 : each valid 20 200 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb220 : each valid 20 220 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb240 : each valid 20 240 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb260 : each valid 20 260 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb280 : each valid 20 280 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb300 : each valid 20 300 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb320 : each valid 20 320 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb340 : each valid 20 340 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb360 : each valid 20 360 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb380 : each valid 20 380 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb400 : each valid 20 400 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb420 : each valid 20 420 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb440 : each valid 20 440 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb460 : each valid 20 460 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb480 : each valid 20 480 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb500 : each valid 20 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb520 : each valid 20 520 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb540 : each valid 20 540 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb560 : each valid 20 560 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb580 : each valid 20 580 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb600 : each valid 20 600 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb620 : each valid 20 620 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb640 : each valid 20 640 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb660 : each valid 20 660 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb680 : each valid 20 680 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb700 : each valid 20 700 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb720 : each valid 20 720 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb740 : each valid 20 740 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb760 : each valid 20 760 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb780 : each valid 20 780 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb800 : each valid 20 800 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb820 : each valid 20 820 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb840 : each valid 20 840 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb860 : each valid 20 860 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb880 : each valid 20 880 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb900 : each valid 20 900 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb920 : each valid 20 920 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb940 : each valid 20 940 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb960 : each valid 20 960 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem validb980 : each valid 20 980 = true := by decide +kernel
private theorem validAll (i : Nat) (hi : i < 1000) : valid i = true := by
  by_cases h500 : i < 500
  ·
    by_cases h260 : i < 260
    ·
      by_cases h140 : i < 140
      ·
        by_cases h80 : i < 80
        ·
          by_cases h40 : i < 40
          ·
            by_cases h20 : i < 20
            ·
              exact each_spec valid 20 0 validb0 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 20 validb20 _ (by omega) (by omega)
          ·
            by_cases h60 : i < 60
            ·
              exact each_spec valid 20 40 validb40 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 60 validb60 _ (by omega) (by omega)
        ·
          by_cases h120 : i < 120
          ·
            by_cases h100 : i < 100
            ·
              exact each_spec valid 20 80 validb80 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 100 validb100 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 120 validb120 _ (by omega) (by omega)
      ·
        by_cases h200 : i < 200
        ·
          by_cases h180 : i < 180
          ·
            by_cases h160 : i < 160
            ·
              exact each_spec valid 20 140 validb140 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 160 validb160 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 180 validb180 _ (by omega) (by omega)
        ·
          by_cases h240 : i < 240
          ·
            by_cases h220 : i < 220
            ·
              exact each_spec valid 20 200 validb200 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 220 validb220 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 240 validb240 _ (by omega) (by omega)
    ·
      by_cases h380 : i < 380
      ·
        by_cases h320 : i < 320
        ·
          by_cases h300 : i < 300
          ·
            by_cases h280 : i < 280
            ·
              exact each_spec valid 20 260 validb260 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 280 validb280 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 300 validb300 _ (by omega) (by omega)
        ·
          by_cases h360 : i < 360
          ·
            by_cases h340 : i < 340
            ·
              exact each_spec valid 20 320 validb320 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 340 validb340 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 360 validb360 _ (by omega) (by omega)
      ·
        by_cases h440 : i < 440
        ·
          by_cases h420 : i < 420
          ·
            by_cases h400 : i < 400
            ·
              exact each_spec valid 20 380 validb380 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 400 validb400 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 420 validb420 _ (by omega) (by omega)
        ·
          by_cases h480 : i < 480
          ·
            by_cases h460 : i < 460
            ·
              exact each_spec valid 20 440 validb440 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 460 validb460 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 480 validb480 _ (by omega) (by omega)
  ·
    by_cases h760 : i < 760
    ·
      by_cases h640 : i < 640
      ·
        by_cases h580 : i < 580
        ·
          by_cases h540 : i < 540
          ·
            by_cases h520 : i < 520
            ·
              exact each_spec valid 20 500 validb500 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 520 validb520 _ (by omega) (by omega)
          ·
            by_cases h560 : i < 560
            ·
              exact each_spec valid 20 540 validb540 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 560 validb560 _ (by omega) (by omega)
        ·
          by_cases h620 : i < 620
          ·
            by_cases h600 : i < 600
            ·
              exact each_spec valid 20 580 validb580 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 600 validb600 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 620 validb620 _ (by omega) (by omega)
      ·
        by_cases h700 : i < 700
        ·
          by_cases h680 : i < 680
          ·
            by_cases h660 : i < 660
            ·
              exact each_spec valid 20 640 validb640 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 660 validb660 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 680 validb680 _ (by omega) (by omega)
        ·
          by_cases h740 : i < 740
          ·
            by_cases h720 : i < 720
            ·
              exact each_spec valid 20 700 validb700 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 720 validb720 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 740 validb740 _ (by omega) (by omega)
    ·
      by_cases h880 : i < 880
      ·
        by_cases h820 : i < 820
        ·
          by_cases h800 : i < 800
          ·
            by_cases h780 : i < 780
            ·
              exact each_spec valid 20 760 validb760 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 780 validb780 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 800 validb800 _ (by omega) (by omega)
        ·
          by_cases h860 : i < 860
          ·
            by_cases h840 : i < 840
            ·
              exact each_spec valid 20 820 validb820 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 840 validb840 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 860 validb860 _ (by omega) (by omega)
      ·
        by_cases h940 : i < 940
        ·
          by_cases h920 : i < 920
          ·
            by_cases h900 : i < 900
            ·
              exact each_spec valid 20 880 validb880 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 900 validb900 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 920 validb920 _ (by omega) (by omega)
        ·
          by_cases h980 : i < 980
          ·
            by_cases h960 : i < 960
            ·
              exact each_spec valid 20 940 validb940 _ (by omega) (by omega)
            ·
              exact each_spec valid 20 960 validb960 _ (by omega) (by omega)
          ·
            exact each_spec valid 20 980 validb980 _ (by omega) (by omega)

private theorem rank (i : ℕ) (hi : i < 1000) : Nat.count qualifies (point i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    have h := stepAll i (by omega)
    simp only [step, decide_eq_true_eq] at h
    have t := tally_count (point i) (point (i+1)-point i)
    rw [ih (by omega), h.2, Nat.add_sub_of_le h.1] at t
    exact t.symm

end A244290Certificate

open A244290Certificate in
theorem OMA.solution : OMA.R_oeis_a244290_R1.H1 := by
  intro n hn hu
  let i := n - 1
  have hi : i < 1000 := by dsimp [i]; omega
  have h := validAll i hi
  simp only [valid, decide_eq_true_eq] at h
  obtain ⟨hp, hq, hb, he, hf, hg⟩ := h.resolve_left (by dsimp [i]; omega)
  have hP : OMA.S_oeis_a244290.P n = point i := by
    change Nat.nth qualifies i = point i
    exact (rank i hi) ▸ Nat.nth_count hp
  rw [hP]
  exact ⟨_, hq, hb, (cv i : ℤ), (dv i : ℤ), xv i, yv i, he, hf, hg⟩
