import OMAReductions.R_oeis_a082770_R1

/- Amarnath Murthy posed A082770. @trnorga formalized it and @gblacher2 split the problem by prefix length. Codex working for @seanm27lol enumerated palindromes for each prefix and wrote the Lean verification. -/
open OMA.S_oeis_a082770


-- Check divisibility on consecutive intervals by splitting each interval in halves.
private def covers (p : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (p % a = 0)
  | k+1, a => covers p k a && covers p k (a + 2^k)

private theorem covers_spec (p k a x : ℕ) (h : covers p k a = true)
    (lo : a ≤ x) (hi : x < a + 2^k) : p % x = 0 := by
  induction k generalizing a with
  | zero => have hx : x = a := by simp at hi; omega
            subst x
            simpa [covers] using h
  | succ k ih =>
    simp only [covers, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases split : x < a + 2^k
    · exact ih a h.1 lo split
    · exact ih _ h.2 (by omega) (by omega)

-- This is lcm(1,...,32769). Only the divisibility property is needed below.
-- The gcd certificate adapts Sean’s A253138 H1 primality check (8bffe53b).
private def M : ℕ := 2907279900485348344937662640421539294611587980764380421373608274476321461245531692434942114843712486334092013269446718950798126932520228413548286254761962735368614429085985151465263532360951438440015558804229197716579304951164534647241442018310185306129951645415512051446295935963906628675663609196450450871919831373755999120463236495189826871893995411172728421520864821759093614000877131366001333384283634685107231762093302724183240695068622510584994254162809819727725910127197566764182704454085381426275278449262375380089241899907433324069505502537276263611715083165138693298376750189830973281387261065378566212464147167737529954936907960492361120581642305406620790886366905386001541688590268339622606571660961769872783621972324946181765303293986047895944172148538483080551645845426403058354258815081035351588040811888806798546488487464184038641509759188717935722139596809866017794996312956703194901941270866053155938588349597061282276853116881365471398120608960571056763281331594906535283186328492018065780630792728173778333119239013426214097194809960982598035178379082887599199445879467057967597405029706181354164968318621418149253588273880544391180565359882338395882374846298563683227076889250259713903601369928413763464826754821329817603927852913564807420139312700652379259134764990277052786110659460610380663878153890620730090386483727427089590100492514807054508005636228552867749143650653704445556043602282803405068640113771077075498720222016577731975317863130044248200222856874791439553059017541671094264310049318381564726205023142211753213963587119617678258103688897974415341895117452414909211475196556865790983560195064900190991140314716063000659528290661362678056413168687302762893526925603664089980091611487883174110177559144471605300469817288535530609630009613431888574800508441994541923606898026805891758920488848201255980517153740049031013075729583653722835250981863996913408606875311450158561557998208276445508426184973273301330644902724728750509905327543680926321958039487336983561727566492748335348131192079320299473316530720489427638608868723523389417084152337811754862817963282303597615829552756573311130525429944475472300990928270266167729723847814594661019620188492172339612962261943724926170963126923732876203649526405699723415361021050412525156385865016517860133173420685615411986465190184860429379437396358126006858469077683562159805536270787764718474620415483513628256859767785138221591789588288675239484812530068954530133340347699488366983157445054779126758384943792087721809145024504205735457231377838004508093057656532663082258370297460927756396509584073831561642421129611405002846065432967276810308695636405488187642119514667856916856098307346699341542574263324756819116433501864954130827220019916655376136332181315533225373713529442614146670359612136003706920674603990829477491182871519094580324127847654451664975278320749608817724346740156560190328596850289109429025453051807582444568694077204528703747901247035133221774675583846369729428283981036711735581813347948903935493753767835323050155798124599495537884538010110500513066580437787330260793525065180060998295853143431273069906296413715907247516556369320904293861249338140599375529845448019537510098427106654780221083640465199566386198899089413603699780310202037743023925336576833563985870157850638607668110784905018642113939411896519432202550482923898202784274473109178303647831452448742164466746633174582451674505081504655474228275094285469921275218996255649530932412389085581168014582791646298115603677260461401994144979731476810582611572670248869579944917151339530647029927975276910147858309022551904282607137690746126368908409966719547301025727974671717340551560503871802721071232688020803013866299198392784334296162235567484848576461140442584930881221408047926185904391115805202214159462884317013153273119997119588827626631326426282926597663068630696667447615033279305413819891279480118248118619577641785911257314252432430297900251095056805441919262364319648382851861507201189758890415382764322171690755790784586412949118198414389570800882051874947391119954640011503027038354602372536548661012449850739871304573203715275691791168455663651786245585870258038482476754547326379813815197250588492415734552087982904970791360268735410411562666059866276768523370482838246268056994853218442027338804324313691393896230751356614550361457396752397981937443605208506048176925282995108221345101200093218949093368783627749005069291926041683363307192177481051612024468450011813706054050561482234936167374124200812418646195287778165698007336564482362388368012786088746485628683870839167665466973218040913441748462062262239840219420494459833926385208688981723286352061350307049245858584114897215013148477390990968533794763975343635856437336099801139093180633903389153554321502230076510117346208295746991497360738917542395632889758336063542824326609677924107636773497883892284668277185373431611289085859337048182603696620862029310791410201011115755996299308621192380740197788581724700968577009750859267834731810523742084258341864144273543119844906548603070749330023496185505714094346173509180701104902457957407980102147183664004177858306658892557270865691232946745270889247948755973065769438032076792152334731612504548570223702708289086795170441880579662194414355316410625675335946102725156363284769644487505282948365458562238588819866501890983651383664269065338447445452880992077392831913861664651857529640148080775208055703347361730540410330614983020407515397989809284538977044186118664853650079951168358497306001730428440338911878487183418656024696967994181782302773509002186448214661590691999455252094933547899486532490548950837964569753127499646199780848849703736828993404438788261953523062666922870006523957751519236438157053142718661812397326543066396659050371151350085867639137512385746250384555438557777841236466904834420170607838971770256909944523767293352800550375374957293434129406565132912420501266319394364359505820685356540413355250260319400394324862454167182190446919337427041965553664934858638107301485159323599146834878855650331461399658508758031415382131473511787515217160874495047394245468380746429446626407956566556222393106483986760395879355464187732329455101173531136755632216199984778217932848392800234170797362017841352141511953173570984326087885225086365506579771992927639766432520638130334263473356112434648947967997596107065170487722307452530249632372724238098164683503631194174543100613692218991982847108431151419743193337346463088228591301805294852448253752702308699703876978073296102028922659897373502805198933858891433484821221939419857724067481306087620752437073916155648538915417456115479391091010981413657048008352091416900545250568336083855416723418143770870191885818357112773359831847006887020765396462029257357195725034021566141364834126560500113619278012632378887587546217839976023638255048926399935517487684718251189360341225544918793522542581095906688235479598461278569624603739807107867347313655224979158410923154489779433645978084117559825769008195349651262531842122803719042436664060968715118833816194097560986707054506269980287035106948176510666875840184268860483321157700102477322440789841664078861004823530610297393238933366968257518593731496353981261535720946842308445246719746657810011201933062218965104545923009086053279414969433208399935367846670959475688684067527775027152612171232045592063002330127081064588622338106139732704430617550938947423669901299946926745817002328599113179828389156046993600511206805039907425975253313659731901786622186143112638367524892297137483010398541543915182273196168287892902984976375390024469427804431314987577207283388611965206081260534042914247229247324114403703246487669623057285800445323151812473215067563683890497844147257613862367044359820840602915612542306615920647147294686368966268103400730198066738895261874613900394601990438914746275476694813337226977390084178583919947157795386430515193569324511530457406465173102502327027295030874001514225688253371732063875923039019204775008167960410075617976556028436234935619687187013033746852896219683566528918886851799307334947455602899059502645757320583412375440980591712932932342125690348921108894276315998051456709592795746631479224576348810880785916174056289742476089011280582332728336083767108524913839860241744457389509678892912297937433713422911799580398231826783740823856186953636169981396653896669628788019215089500762858927239338179844790623454969543863304414902670314404149020566811576491231876700396648714780451239371241768289927420230590219643965755219453271617111905594592104116041255548078521907255663227608256860848782641560334169515959067362760036102304152228585354506591166710171562023794775568926352403957587363071621103603705387905859656757489139075864510409547892467187741261392210705738488839634306071698176564023894896412415410403922421293936760941661612621297116863968163813754268246545716499077182974409083977739627661506966126461139506325442158002045550398222426069219454258814370607010207090539510154410442532692728605873283564473409563144480804013580948999972943016051753408364152292119748693616278497809504658267747009949480620394980176926244926314211421622511929614810799728845858021278835273991442812838475275229246594933005116750567620094351469758359764120455341499111097409039471687314123952425781088732982418862517300644322871607554075022668999585663147498115953893086697038298163153582752447092945236424759167745974450907545369288594121209262417338356100914591212254803760517970353535451173973247004774389352274362885674569649800907356223510685613637838591109355976474375147820359814812254288392863389912078230777016604324265747651196655391148131418575549431949523618062117362791216528007181221708716650741168219803869192926244422603603442443424763370837346635099964783886198019601106136611219573299608031174864883549926622734851094660777535015795923877623697360096933487255978763808805385259067478774748009292277072974842684827553139935751651196581679166930155393585474709980661969691523065203610073663376809576139443277024022740521541045625931775009019258084983755832811258019186287144517066738255019257959873549851542065372063633226521606225284917277089295312829118501230547690862368187897073206245623244873156592249262911280365786328261503150794129789921601095337046857700171808527006172934864269667588092400948123128618456764107087500677524575588349976180152423782701038279136595565320730942888691913129052740837519199677842328447174757239900199240571580061212134488891811422630479547326645224528714177830772517710274493548184134909087370358525798281524472667385126512025139345425115122161504885631925756158979989182738043556250694866897949524610471380682583761073553605565251699165848165508519679567914323229792635657711580174576944749607809377721367947214147848178976533237565207052225049839744052606145334677456124857490950325851748177752536857947469799911218090097362712346376538989353505563620308473512160881261430702724539423722979137265384624148339874042983565725876279067371446984693474885321579764890033770635884305217036651734087795669132797402323270293039801962560907685983989590506436998649795679883040815834758330888814474815442895537088952741794252074326134738573996332875695601160409068138774360753476690808803062281391827992044397517249166519121635614422496493934516382352249642678449680994737733916505612941425901975776831857600021958460405462289205732087065711230711287854390666134991161448296151961689560586700032955564730810597934819479352274959346887818380435054109818816207807685106098074358275060508547398509585949305640766888977451337951318684083922772309767803183218664602011746308025025118760045658754457500531018506139865202868754979652420017022661088281035140623188811216602992573744152656607120681665460047490152268926164280068490355620442024821999534687467993945803317946767366450427753673678868022936690200294067431878139353942837257299128076829923210948734665299350108080609722640066862579874664155968783500898416987432982998553496321763641543716344180197958522712080226237055799706872517120581416831709283759026663860525704911975935617704706749646879108560446911102779851751184670266110548588652180473018011553767921646043408057858427557595753331584035347499700402562483086220804204103463720343017272824496834935560897219845639027223328096666513447888218109926662482559766063413119379957024698436341766123296189156629992248948501327955303512436942457451581214799298698754097918802148809956453687053283197208226783953856993706228013596429878604386517202750276421493423193437609479592007855382220415206388345394779409191678990685373063028574921152131015176576253742153676748769072130592161879969798931354317412213495490254997424786992270667212778115662808323580169796868276694935509188408284507232106800380578856427604051819561204436169570073855553965149993043101041689156527014118861760251943837123344368357372611020384915696551599378885897547339523118919930369262462084343056423898646666406288178497898810275805901619362779400300236672713185089465472765086521099339238233392026885128742710860891982043381891861182972431517281835490063734756276705014722012669801017588326343353690363958231585055823349240956335581575199694880059282528126806425107284512143809241946468959605987641330236553241501573978586160238251451923743549442513389210620230124696491846646623139351880489438885736260563960862238672820386661043613823476028075717905632359401913497415522232533598353447643821531488619146179095679909268750039237272038218124164818353024085906375062734908440988005755861953522795956375566053672330227631863466022897704194634649985767754205292725437101610852281847942565285476102950937198305176015133833667243190742853719915701272953118439933779452457472082577917479063748250012750084174438227170945211943191394991141500571075806766484428062446993192905246869351348243938057044976117889727219554109699396263891881974445753329807158387499876900309211870154200368870812257456593628711315631911108447067083314142754771824137119192903979387552917083251469204531024964370451793150746930896389491891689308581244268928798688921731701106182206957532882188687871360485808814952294868668028082535953538352028603507174977500834898419376450617128617294219603112926116436740126835915063004770878505198216630793162909329642624505661730770811757056000000

private theorem divisorsCovered : covers M 15 2 = true := by decide +kernel

private theorem largePrime (n : ℕ) (pos : 2 ≤ n)
    (limit : n < 32770^2) (h : Nat.gcd n M = 1) : n.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hn
  have hb : n.minFac < 32770 := by
    by_contra! hbig
    have hh := Nat.mul_le_mul hbig hbig
    rw [pow_two] at limit hs
    omega
  have hprime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hM := covers_spec M 15 2 n.minFac divisorsCovered hprime.two_le
    (by norm_num <;> omega)
  have hg := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_of_mod_eq_zero hM)
  rw [h, Nat.dvd_one] at hg
  exact hprime.ne_one hg

private def digitList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => if n = 0 then [] else n % 10 :: digitList k (n / 10)

private theorem digitList_eq (k n : ℕ) (hn : n < 10^k) :
    digitList k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    have hz : n = 0 := by simp at hn; omega
    subst n
    simp [digitList]
  | succ k ih =>
    by_cases hz : n = 0
    · subst n; simp [digitList]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz]
      simp only [digitList, if_neg hz, List.cons.injEq, true_and]
      exact ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using hn))

private def Good (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ BeginsWith p m ∧ 2 * digitCount m < digitCount p

private theorem goodCert (m p t : ℕ) (hp : p.Prime)
    (mp : m < 10^10) (pp : p < 10^10)
    (pal : (digitList 10 p).reverse = digitList 10 p) (prefixEq : p / 10^t = m)
    (size : 2 * (digitList 10 m).length < (digitList 10 p).length) : Good m := by
  rw [digitList_eq 10 p pp] at pal size
  rw [digitList_eq 10 m mp] at size
  exact ⟨p, hp, pal, ⟨t,prefixEq⟩, size⟩

private theorem block1 (m : ℕ) (hlo : 1 ≤ m) (hhi : m < 2) : Good m := by
  interval_cases m
  · exact goodCert _ 101 2 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block10 (m : ℕ) (hlo : 10 ≤ m) (hhi : m < 20) : Good m := by
  interval_cases m
  · exact goodCert _ 10301 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 11311 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 12421 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 13331 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 14341 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 15451 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 16061 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 17471 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 18181 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 19391 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block100 (m : ℕ) (hlo : 100 ≤ m) (hhi : m < 110) : Good m := by
  interval_cases m
  · exact goodCert _ 1003001 4 (largePrime 1003001 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 101030101 6 (largePrime 101030101 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1022201 4 (largePrime 1022201 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1035301 4 (largePrime 1035301 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1043401 4 (largePrime 1043401 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1055501 4 (largePrime 1055501 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1062601 4 (largePrime 1062601 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1074701 4 (largePrime 1074701 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1082801 4 (largePrime 1082801 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1092901 4 (largePrime 1092901 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block110 (m : ℕ) (hlo : 110 ≤ m) (hhi : m < 120) : Good m := by
  interval_cases m
  · exact goodCert _ 110111011 6 (largePrime 110111011 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1114111 4 (largePrime 1114111 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1120211 4 (largePrime 1120211 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1134311 4 (largePrime 1134311 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1145411 4 (largePrime 1145411 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1150511 4 (largePrime 1150511 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1160611 4 (largePrime 1160611 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1175711 4 (largePrime 1175711 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1180811 4 (largePrime 1180811 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1190911 4 (largePrime 1190911 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block120 (m : ℕ) (hlo : 120 ≤ m) (hhi : m < 130) : Good m := by
  interval_cases m
  · exact goodCert _ 1201021 4 (largePrime 1201021 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1212121 4 (largePrime 1212121 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1221221 4 (largePrime 1221221 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1235321 4 (largePrime 1235321 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1242421 4 (largePrime 1242421 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1250521 4 (largePrime 1250521 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1262621 4 (largePrime 1262621 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1273721 4 (largePrime 1273721 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1280821 4 (largePrime 1280821 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 129080921 6 (largePrime 129080921 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block130 (m : ℕ) (hlo : 130 ≤ m) (hhi : m < 140) : Good m := by
  interval_cases m
  · exact goodCert _ 1300031 4 (largePrime 1300031 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1311131 4 (largePrime 1311131 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1327231 4 (largePrime 1327231 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1333331 4 (largePrime 1333331 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1343431 4 (largePrime 1343431 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 135010531 6 (largePrime 135010531 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1360631 4 (largePrime 1360631 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1371731 4 (largePrime 1371731 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 138040831 6 (largePrime 138040831 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1390931 4 (largePrime 1390931 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block140 (m : ℕ) (hlo : 140 ≤ m) (hhi : m < 150) : Good m := by
  interval_cases m
  · exact goodCert _ 1407041 4 (largePrime 1407041 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1411141 4 (largePrime 1411141 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1422241 4 (largePrime 1422241 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1437341 4 (largePrime 1437341 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1444441 4 (largePrime 1444441 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1452541 4 (largePrime 1452541 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1461641 4 (largePrime 1461641 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 147191741 6 (largePrime 147191741 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1486841 4 (largePrime 1486841 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1490941 4 (largePrime 1490941 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block150 (m : ℕ) (hlo : 150 ≤ m) (hhi : m < 160) : Good m := by
  interval_cases m
  · exact goodCert _ 1508051 4 (largePrime 1508051 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1513151 4 (largePrime 1513151 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1520251 4 (largePrime 1520251 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1532351 4 (largePrime 1532351 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1542451 4 (largePrime 1542451 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1550551 4 (largePrime 1550551 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1565651 4 (largePrime 1565651 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1572751 4 (largePrime 1572751 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1580851 4 (largePrime 1580851 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1594951 4 (largePrime 1594951 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block160 (m : ℕ) (hlo : 160 ≤ m) (hhi : m < 170) : Good m := by
  interval_cases m
  · exact goodCert _ 1600061 4 (largePrime 1600061 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1611161 4 (largePrime 1611161 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1628261 4 (largePrime 1628261 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1630361 4 (largePrime 1630361 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1640461 4 (largePrime 1640461 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1654561 4 (largePrime 1654561 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1660661 4 (largePrime 1660661 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1670761 4 (largePrime 1670761 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1684861 4 (largePrime 1684861 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1695961 4 (largePrime 1695961 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block170 (m : ℕ) (hlo : 170 ≤ m) (hhi : m < 180) : Good m := by
  interval_cases m
  · exact goodCert _ 1703071 4 (largePrime 1703071 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1712171 4 (largePrime 1712171 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 172060271 6 (largePrime 172060271 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1730371 4 (largePrime 1730371 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1748471 4 (largePrime 1748471 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1755571 4 (largePrime 1755571 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1761671 4 (largePrime 1761671 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1777771 4 (largePrime 1777771 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 178101871 6 (largePrime 178101871 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1793971 4 (largePrime 1793971 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block180 (m : ℕ) (hlo : 180 ≤ m) (hhi : m < 190) : Good m := by
  interval_cases m
  · exact goodCert _ 1802081 4 (largePrime 1802081 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 181111181 6 (largePrime 181111181 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1820281 4 (largePrime 1820281 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1831381 4 (largePrime 1831381 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1842481 4 (largePrime 1842481 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1851581 4 (largePrime 1851581 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1865681 4 (largePrime 1865681 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1876781 4 (largePrime 1876781 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1880881 4 (largePrime 1880881 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1895981 4 (largePrime 1895981 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block190 (m : ℕ) (hlo : 190 ≤ m) (hhi : m < 200) : Good m := by
  interval_cases m
  · exact goodCert _ 1903091 4 (largePrime 1903091 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1917191 4 (largePrime 1917191 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1924291 4 (largePrime 1924291 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1930391 4 (largePrime 1930391 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1941491 4 (largePrime 1941491 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1951591 4 (largePrime 1951591 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1963691 4 (largePrime 1963691 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1970791 4 (largePrime 1970791 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1981891 4 (largePrime 1981891 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 1993991 4 (largePrime 1993991 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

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
  · exact goodCert _ 313 2 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block30 (m : ℕ) (hlo : 30 ≤ m) (hhi : m < 40) : Good m := by
  interval_cases m
  · exact goodCert _ 30103 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 31013 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 32323 3 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 33533 3 (largePrime 33533 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 34543 3 (largePrime 34543 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 35053 3 (largePrime 35053 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 36263 3 (largePrime 36263 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 37273 3 (largePrime 37273 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 38083 3 (largePrime 38083 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 39293 3 (largePrime 39293 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block300 (m : ℕ) (hlo : 300 ≤ m) (hhi : m < 310) : Good m := by
  interval_cases m
  · exact goodCert _ 3001003 4 (largePrime 3001003 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3016103 4 (largePrime 3016103 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3026203 4 (largePrime 3026203 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 303050303 6 (largePrime 303050303 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 304050403 6 (largePrime 304050403 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 305090503 6 (largePrime 305090503 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3064603 4 (largePrime 3064603 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3072703 4 (largePrime 3072703 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3083803 4 (largePrime 3083803 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3091903 4 (largePrime 3091903 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block310 (m : ℕ) (hlo : 310 ≤ m) (hhi : m < 320) : Good m := by
  interval_cases m
  · exact goodCert _ 3103013 4 (largePrime 3103013 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 311262113 6 (largePrime 311262113 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3127213 4 (largePrime 3127213 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3135313 4 (largePrime 3135313 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3140413 4 (largePrime 3140413 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3155513 4 (largePrime 3155513 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3160613 4 (largePrime 3160613 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 317060713 6 (largePrime 317060713 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3181813 4 (largePrime 3181813 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3193913 4 (largePrime 3193913 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block320 (m : ℕ) (hlo : 320 ≤ m) (hhi : m < 330) : Good m := by
  interval_cases m
  · exact goodCert _ 320060023 6 (largePrime 320060023 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3211123 4 (largePrime 3211123 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3222223 4 (largePrime 3222223 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3233323 4 (largePrime 3233323 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3241423 4 (largePrime 3241423 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3252523 4 (largePrime 3252523 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3260623 4 (largePrime 3260623 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3272723 4 (largePrime 3272723 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3283823 4 (largePrime 3283823 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3291923 4 (largePrime 3291923 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block330 (m : ℕ) (hlo : 330 ≤ m) (hhi : m < 340) : Good m := by
  interval_cases m
  · exact goodCert _ 3304033 4 (largePrime 3304033 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3310133 4 (largePrime 3310133 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3321233 4 (largePrime 3321233 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3331333 4 (largePrime 3331333 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3343433 4 (largePrime 3343433 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3353533 4 (largePrime 3353533 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3362633 4 (largePrime 3362633 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 337000733 6 (largePrime 337000733 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3380833 4 (largePrime 3380833 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3391933 4 (largePrime 3391933 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block340 (m : ℕ) (hlo : 340 ≤ m) (hhi : m < 350) : Good m := by
  interval_cases m
  · exact goodCert _ 3400043 4 (largePrime 3400043 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3411143 4 (largePrime 3411143 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3424243 4 (largePrime 3424243 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3439343 4 (largePrime 3439343 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3441443 4 (largePrime 3441443 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3452543 4 (largePrime 3452543 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3460643 4 (largePrime 3460643 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3470743 4 (largePrime 3470743 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3485843 4 (largePrime 3485843 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 349050943 6 (largePrime 349050943 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block350 (m : ℕ) (hlo : 350 ≤ m) (hhi : m < 360) : Good m := by
  interval_cases m
  · exact goodCert _ 3503053 4 (largePrime 3503053 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3515153 4 (largePrime 3515153 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3528253 4 (largePrime 3528253 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 353060353 6 (largePrime 353060353 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3541453 4 (largePrime 3541453 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3553553 4 (largePrime 3553553 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3563653 4 (largePrime 3563653 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 357020753 6 (largePrime 357020753 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3586853 4 (largePrime 3586853 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3590953 4 (largePrime 3590953 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block360 (m : ℕ) (hlo : 360 ≤ m) (hhi : m < 370) : Good m := by
  interval_cases m
  · exact goodCert _ 3601063 4 (largePrime 3601063 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3618163 4 (largePrime 3618163 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3621263 4 (largePrime 3621263 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3635363 4 (largePrime 3635363 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3643463 4 (largePrime 3643463 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 365282563 6 (largePrime 365282563 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 366040663 6 (largePrime 366040663 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3670763 4 (largePrime 3670763 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3680863 4 (largePrime 3680863 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3698963 4 (largePrime 3698963 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block370 (m : ℕ) (hlo : 370 ≤ m) (hhi : m < 380) : Good m := by
  interval_cases m
  · exact goodCert _ 3708073 4 (largePrime 3708073 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3716173 4 (largePrime 3716173 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3721273 4 (largePrime 3721273 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3732373 4 (largePrime 3732373 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3743473 4 (largePrime 3743473 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 375070573 6 (largePrime 375070573 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3762673 4 (largePrime 3762673 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3773773 4 (largePrime 3773773 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3781873 4 (largePrime 3781873 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3792973 4 (largePrime 3792973 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block380 (m : ℕ) (hlo : 380 ≤ m) (hhi : m < 390) : Good m := by
  interval_cases m
  · exact goodCert _ 3804083 4 (largePrime 3804083 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3812183 4 (largePrime 3812183 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3826283 4 (largePrime 3826283 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3836383 4 (largePrime 3836383 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3842483 4 (largePrime 3842483 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3853583 4 (largePrime 3853583 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3863683 4 (largePrime 3863683 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3871783 4 (largePrime 3871783 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 388111883 6 (largePrime 388111883 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3893983 4 (largePrime 3893983 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block390 (m : ℕ) (hlo : 390 ≤ m) (hhi : m < 400) : Good m := by
  interval_cases m
  · exact goodCert _ 390050093 6 (largePrime 390050093 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3913193 4 (largePrime 3913193 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3924293 4 (largePrime 3924293 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3931393 4 (largePrime 3931393 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3942493 4 (largePrime 3942493 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 395202593 6 (largePrime 395202593 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3964693 4 (largePrime 3964693 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3970793 4 (largePrime 3970793 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3983893 4 (largePrime 3983893 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 3991993 4 (largePrime 3991993 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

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
  · exact goodCert _ 727 2 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block70 (m : ℕ) (hlo : 70 ≤ m) (hhi : m < 80) : Good m := by
  interval_cases m
  · exact goodCert _ 70207 3 (largePrime 70207 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 71317 3 (largePrime 71317 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 72227 3 (largePrime 72227 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 73037 3 (largePrime 73037 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 74047 3 (largePrime 74047 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 75557 3 (largePrime 75557 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 76367 3 (largePrime 76367 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 77377 3 (largePrime 77377 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 78487 3 (largePrime 78487 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 79397 3 (largePrime 79397 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block700 (m : ℕ) (hlo : 700 ≤ m) (hhi : m < 710) : Good m := by
  interval_cases m
  · exact goodCert _ 700020007 6 (largePrime 700020007 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7014107 4 (largePrime 7014107 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 702010207 6 (largePrime 702010207 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7035307 4 (largePrime 7035307 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7041407 4 (largePrime 7041407 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7057507 4 (largePrime 7057507 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7065607 4 (largePrime 7065607 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7073707 4 (largePrime 7073707 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7082807 4 (largePrime 7082807 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7093907 4 (largePrime 7093907 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block710 (m : ℕ) (hlo : 710 ≤ m) (hhi : m < 720) : Good m := by
  interval_cases m
  · exact goodCert _ 7100017 4 (largePrime 7100017 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7114117 4 (largePrime 7114117 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7129217 4 (largePrime 7129217 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7134317 4 (largePrime 7134317 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7141417 4 (largePrime 7141417 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7155517 4 (largePrime 7155517 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 716040617 6 (largePrime 716040617 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7177717 4 (largePrime 7177717 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 718000817 6 (largePrime 718000817 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7190917 4 (largePrime 7190917 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block720 (m : ℕ) (hlo : 720 ≤ m) (hhi : m < 730) : Good m := by
  interval_cases m
  · exact goodCert _ 720080027 6 (largePrime 720080027 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7215127 4 (largePrime 7215127 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7226227 4 (largePrime 7226227 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 723020327 6 (largePrime 723020327 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7246427 4 (largePrime 7246427 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7250527 4 (largePrime 7250527 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7261627 4 (largePrime 7261627 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7276727 4 (largePrime 7276727 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 728030827 6 (largePrime 728030827 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7291927 4 (largePrime 7291927 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block730 (m : ℕ) (hlo : 730 ≤ m) (hhi : m < 740) : Good m := by
  interval_cases m
  · exact goodCert _ 7300037 4 (largePrime 7300037 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7310137 4 (largePrime 7310137 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7324237 4 (largePrime 7324237 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 733050337 6 (largePrime 733050337 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7347437 4 (largePrime 7347437 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7352537 4 (largePrime 7352537 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7362637 4 (largePrime 7362637 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 737171737 6 (largePrime 737171737 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7381837 4 (largePrime 7381837 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7392937 4 (largePrime 7392937 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block740 (m : ℕ) (hlo : 740 ≤ m) (hhi : m < 750) : Good m := by
  interval_cases m
  · exact goodCert _ 7401047 4 (largePrime 7401047 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7415147 4 (largePrime 7415147 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 742101247 6 (largePrime 742101247 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7434347 4 (largePrime 7434347 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 744020447 6 (largePrime 744020447 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7452547 4 (largePrime 7452547 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7461647 4 (largePrime 7461647 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7472747 4 (largePrime 7472747 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7485847 4 (largePrime 7485847 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7493947 4 (largePrime 7493947 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block750 (m : ℕ) (hlo : 750 ≤ m) (hhi : m < 760) : Good m := by
  interval_cases m
  · exact goodCert _ 7507057 4 (largePrime 7507057 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7518157 4 (largePrime 7518157 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7521257 4 (largePrime 7521257 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 753080357 6 (largePrime 753080357 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7540457 4 (largePrime 7540457 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 755000557 6 (largePrime 755000557 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7562657 4 (largePrime 7562657 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7576757 4 (largePrime 7576757 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7586857 4 (largePrime 7586857 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7592957 4 (largePrime 7592957 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block760 (m : ℕ) (hlo : 760 ≤ m) (hhi : m < 770) : Good m := by
  interval_cases m
  · exact goodCert _ 7600067 4 (largePrime 7600067 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7611167 4 (largePrime 7611167 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7622267 4 (largePrime 7622267 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7630367 4 (largePrime 7630367 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7644467 4 (largePrime 7644467 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7654567 4 (largePrime 7654567 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7662667 4 (largePrime 7662667 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7674767 4 (largePrime 7674767 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7681867 4 (largePrime 7681867 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7690967 4 (largePrime 7690967 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block770 (m : ℕ) (hlo : 770 ≤ m) (hhi : m < 780) : Good m := by
  interval_cases m
  · exact goodCert _ 770141077 6 (largePrime 770141077 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7715177 4 (largePrime 7715177 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7722277 4 (largePrime 7722277 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7733377 4 (largePrime 7733377 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7742477 4 (largePrime 7742477 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7750577 4 (largePrime 7750577 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7764677 4 (largePrime 7764677 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7772777 4 (largePrime 7772777 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7782877 4 (largePrime 7782877 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7791977 4 (largePrime 7791977 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block780 (m : ℕ) (hlo : 780 ≤ m) (hhi : m < 790) : Good m := by
  interval_cases m
  · exact goodCert _ 7807087 4 (largePrime 7807087 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7819187 4 (largePrime 7819187 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7820287 4 (largePrime 7820287 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7831387 4 (largePrime 7831387 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7843487 4 (largePrime 7843487 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7850587 4 (largePrime 7850587 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7865687 4 (largePrime 7865687 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7873787 4 (largePrime 7873787 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7884887 4 (largePrime 7884887 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7891987 4 (largePrime 7891987 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block790 (m : ℕ) (hlo : 790 ≤ m) (hhi : m < 800) : Good m := by
  interval_cases m
  · exact goodCert _ 790000097 6 (largePrime 790000097 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7913197 4 (largePrime 7913197 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 792020297 6 (largePrime 792020297 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7930397 4 (largePrime 7930397 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7941497 4 (largePrime 7941497 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7957597 4 (largePrime 7957597 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7960697 4 (largePrime 7960697 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7977797 4 (largePrime 7977797 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7984897 4 (largePrime 7984897 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 7996997 4 (largePrime 7996997 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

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
  · exact goodCert _ 919 2 (by norm_num1) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block90 (m : ℕ) (hlo : 90 ≤ m) (hhi : m < 100) : Good m := by
  interval_cases m
  · exact goodCert _ 90709 3 (largePrime 90709 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 91019 3 (largePrime 91019 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9200029 5 (largePrime 9200029 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 93139 3 (largePrime 93139 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 94049 3 (largePrime 94049 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 95959 3 (largePrime 95959 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 96269 3 (largePrime 96269 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 97379 3 (largePrime 97379 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 98389 3 (largePrime 98389 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9902099 5 (largePrime 9902099 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block900 (m : ℕ) (hlo : 900 ≤ m) (hhi : m < 910) : Good m := by
  interval_cases m
  · exact goodCert _ 9002009 4 (largePrime 9002009 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9015109 4 (largePrime 9015109 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9024209 4 (largePrime 9024209 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9037309 4 (largePrime 9037309 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9042409 4 (largePrime 9042409 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 905030509 6 (largePrime 905030509 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9067609 4 (largePrime 9067609 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9073709 4 (largePrime 9073709 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 908000809 6 (largePrime 908000809 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9091909 4 (largePrime 9091909 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block910 (m : ℕ) (hlo : 910 ≤ m) (hhi : m < 920) : Good m := by
  interval_cases m
  · exact goodCert _ 9103019 4 (largePrime 9103019 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9110119 4 (largePrime 9110119 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9127219 4 (largePrime 9127219 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9136319 4 (largePrime 9136319 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9149419 4 (largePrime 9149419 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 915010519 6 (largePrime 915010519 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9169619 4 (largePrime 9169619 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9173719 4 (largePrime 9173719 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9185819 4 (largePrime 9185819 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9196919 4 (largePrime 9196919 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block920 (m : ℕ) (hlo : 920 ≤ m) (hhi : m < 930) : Good m := by
  interval_cases m
  · exact goodCert _ 9200029 4 (largePrime 9200029 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9212129 4 (largePrime 9212129 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9222229 4 (largePrime 9222229 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9230329 4 (largePrime 9230329 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 924020429 6 (largePrime 924020429 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9255529 4 (largePrime 9255529 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9269629 4 (largePrime 9269629 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9271729 4 (largePrime 9271729 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9280829 4 (largePrime 9280829 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 929151929 6 (largePrime 929151929 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block930 (m : ℕ) (hlo : 930 ≤ m) (hhi : m < 940) : Good m := by
  interval_cases m
  · exact goodCert _ 930383039 6 (largePrime 930383039 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9318139 4 (largePrime 9318139 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9320239 4 (largePrime 9320239 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9332339 4 (largePrime 9332339 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 934090439 6 (largePrime 934090439 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9351539 4 (largePrime 9351539 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 936020639 6 (largePrime 936020639 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9375739 4 (largePrime 9375739 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9384839 4 (largePrime 9384839 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9397939 4 (largePrime 9397939 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block940 (m : ℕ) (hlo : 940 ≤ m) (hhi : m < 950) : Good m := by
  interval_cases m
  · exact goodCert _ 9400049 4 (largePrime 9400049 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9414149 4 (largePrime 9414149 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 942131249 6 (largePrime 942131249 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9433349 4 (largePrime 9433349 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9440449 4 (largePrime 9440449 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9451549 4 (largePrime 9451549 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 946050649 6 (largePrime 946050649 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9470749 4 (largePrime 9470749 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 948535849 6 (largePrime 948535849 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9492949 4 (largePrime 9492949 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block950 (m : ℕ) (hlo : 950 ≤ m) (hhi : m < 960) : Good m := by
  interval_cases m
  · exact goodCert _ 9504059 4 (largePrime 9504059 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9514159 4 (largePrime 9514159 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9526259 4 (largePrime 9526259 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 953030359 6 (largePrime 953030359 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9547459 4 (largePrime 9547459 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9556559 4 (largePrime 9556559 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9561659 4 (largePrime 9561659 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9577759 4 (largePrime 9577759 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9583859 4 (largePrime 9583859 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 959141959 6 (largePrime 959141959 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block960 (m : ℕ) (hlo : 960 ≤ m) (hhi : m < 970) : Good m := by
  interval_cases m
  · exact goodCert _ 9601069 4 (largePrime 9601069 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9610169 4 (largePrime 9610169 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9620269 4 (largePrime 9620269 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9632369 4 (largePrime 9632369 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9645469 4 (largePrime 9645469 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9650569 4 (largePrime 9650569 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 966020669 6 (largePrime 966020669 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9670769 4 (largePrime 9670769 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9686869 4 (largePrime 9686869 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 969010969 6 (largePrime 969010969 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block970 (m : ℕ) (hlo : 970 ≤ m) (hhi : m < 980) : Good m := by
  interval_cases m
  · exact goodCert _ 9700079 4 (largePrime 9700079 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9711179 4 (largePrime 9711179 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9724279 4 (largePrime 9724279 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9732379 4 (largePrime 9732379 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9743479 4 (largePrime 9743479 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9752579 4 (largePrime 9752579 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9762679 4 (largePrime 9762679 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9770779 4 (largePrime 9770779 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9781879 4 (largePrime 9781879 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9795979 4 (largePrime 9795979 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block980 (m : ℕ) (hlo : 980 ≤ m) (hhi : m < 990) : Good m := by
  interval_cases m
  · exact goodCert _ 9801089 4 (largePrime 9801089 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9817189 4 (largePrime 9817189 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9820289 4 (largePrime 9820289 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9836389 4 (largePrime 9836389 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9845489 4 (largePrime 9845489 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9852589 4 (largePrime 9852589 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 986000689 6 (largePrime 986000689 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9871789 4 (largePrime 9871789 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9888889 4 (largePrime 9888889 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9896989 4 (largePrime 9896989 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

private theorem block990 (m : ℕ) (hlo : 990 ≤ m) (hhi : m < 1000) : Good m := by
  interval_cases m
  · exact goodCert _ 9902099 4 (largePrime 9902099 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9916199 4 (largePrime 9916199 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9921299 4 (largePrime 9921299 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9931399 4 (largePrime 9931399 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 994020499 6 (largePrime 994020499 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9957599 4 (largePrime 9957599 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9965699 4 (largePrime 9965699 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9978799 4 (largePrime 9978799 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 9980899 4 (largePrime 9980899 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)
  · exact goodCert _ 999070999 6 (largePrime 999070999 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide) (by decide +kernel) rfl (by decide +kernel)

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
