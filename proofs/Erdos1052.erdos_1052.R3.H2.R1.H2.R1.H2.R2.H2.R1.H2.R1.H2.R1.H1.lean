import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Ten distinct prime factors in a unitary perfect number

Writing a positive integer as a product of its full prime powers turns the
unitary-perfect equation into a product of the factors one greater than each
component. The search removes the least remaining component and reduces the
remaining rational ratio. Prime divisors of its denominator force distinct
remaining prime bases. The increasing order of the components bounds the next
component by a telescoping product, so the search needs no magnitude cutoff on
the original integer. Four midpoint tests tighten each component bound using the forced prime powers.
Each numerical certificate is a proof term defined separately so Lean elaborates
the finite calculations one at a time under its ordinary compiler settings.
-/

namespace UnitarySearch

/-- Powers through the largest exponent allowed by the upper bound. -/
def powersTo (p u : ℕ) : List ℕ :=
  if u = 0 then [] else (List.range (Nat.log p u + 1)).map (p ^ ·)

theorem pow_mem_powersTo {p e u : ℕ} (hp : p.Prime) (h : p ^ e ≤ u) :
    p ^ e ∈ powersTo p u := by
  have hu : u ≠ 0 := (lt_of_lt_of_le (pow_pos hp.pos e) h).ne'
  simp only [powersTo, if_neg hu, List.mem_map, List.mem_range]
  exact ⟨e, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt h), rfl⟩

theorem one_mem_powersTo {p u : ℕ} (hu : 0 < u) : 1 ∈ powersTo p u := by
  simp only [powersTo, if_neg hu.ne', List.mem_map, List.mem_range]
  exact ⟨0, Nat.succ_pos _, pow_zero _⟩

/-- A component contributes a ratio that decreases as its value increases. -/
theorem ratio_coordinate_bound (X : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ x ∈ X, m x ≤ x) :
    (∏ x ∈ X, (x+1)) * (∏ x ∈ X, m x) ≤ (∏ x ∈ X, x) * ∏ x ∈ X, (m x+1) := by
  simp only [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' (fun x hx => by nlinarith only [hm x hx])

theorem residual_strict (X : Finset ℕ) (A B q : ℕ) (hB : 0 < B)
    (hAB : (∏ x ∈ X, (x+1)) * B = A * ∏ x ∈ X, x)
    (hpos : ∀ x ∈ X, 0 < x) (hq : q ∈ X) (hk : 2 ≤ X.card) :
    (q+1) * B < A * q := by
  classical
  have hc := Finset.card_erase_of_mem hq
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < (X.erase q).card by omega)
  have hlt : (∏ x ∈ X.erase q, x) < ∏ x ∈ X.erase q, (x+1) := by
    apply Finset.prod_lt_prod
    · intro x hx
      exact hpos x (Finset.mem_of_mem_erase hx)
    · intro x hx
      omega
    · exact ⟨t, ht, by omega⟩
  have hpos' : 0 < (q+1)*B := Nat.mul_pos (by omega) hB
  have hh : ((q+1)*B) * (∏ x ∈ X.erase q, x) < (A*q) * (∏ x ∈ X.erase q, x) := calc
    ((q+1)*B) * (∏ x ∈ X.erase q, x) < ((q+1)*B) * (∏ x ∈ X.erase q, (x+1)) :=
      Nat.mul_lt_mul_of_pos_left hlt hpos'
    _ = ((q+1) * (∏ x ∈ X.erase q, (x+1))) * B := by ring
    _ = (∏ x ∈ X, (x+1)) * B := by rw [Finset.mul_prod_erase X (fun x => x+1) hq]
    _ = A * (∏ x ∈ X, x) := hAB
    _ = (A*q) * (∏ x ∈ X.erase q, x) := by rw [mul_assoc, Finset.mul_prod_erase X (fun x => x) hq]
  exact Nat.lt_of_mul_lt_mul_right hh

/-- Every prime dividing a component is that component's unique prime base. -/
theorem component_base {x p : ℕ} (hx : IsPrimePow x) (hp : p.Prime) (hd : p ∣ x) :
    x.minFac = p := by
  obtain ⟨r, e, hr, he, rfl⟩ := (isPrimePow_nat_iff x).mp hx
  rw [hr.pow_minFac he.ne']
  exact ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hd)).symm

theorem demand_subset {X D : Finset ℕ} (hc : ∀ x ∈ X, IsPrimePow x)
    (hD : ∀ p ∈ D, p.Prime ∧ p ∣ ∏ x ∈ X, x) : D ⊆ X.image Nat.minFac := by
  intro p hpD
  obtain ⟨hp, hd⟩ := hD p hpD
  obtain ⟨x, hx, hd'⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
  exact Finset.mem_image.mpr ⟨x, hx, component_base (hc x hx) hp hd'⟩

theorem base_mem_of_full {X D : Finset ℕ} (hc : ∀ x ∈ X, IsPrimePow x)
    (hD : ∀ p ∈ D, p.Prime ∧ p ∣ ∏ x ∈ X, x) (hfull : D.card = X.card)
    {x : ℕ} (hx : x ∈ X) : x.minFac ∈ D := by
  have heq := Finset.eq_of_subset_of_card_le (demand_subset hc hD)
    (Finset.card_image_le.trans hfull.ge)
  rw [heq]
  exact Finset.mem_image_of_mem _ hx

theorem remaining_base_mem {X D : Finset ℕ} (hc : ∀ x ∈ X, IsPrimePow x)
    (hD : ∀ p ∈ D, p.Prime ∧ p ∣ ∏ x ∈ X, x) (hnear : D.card+1 = X.card)
    {x : ℕ} (hx : x ∈ X) (hxD : x.minFac ∉ D)
    {y p : ℕ} (hy : y ∈ X.erase x) (hp : p.Prime) (hd : p ∣ y) : p ∈ D := by
  have subset : D ⊆ (X.erase x).image Nat.minFac := by
    intro d hd
    obtain ⟨z, hz, hbase⟩ := Finset.mem_image.mp (demand_subset hc hD hd)
    have hzx : z ≠ x := by
      rintro rfl
      exact hxD (hbase ▸ hd)
    exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, hbase⟩
  have hcard : (X.erase x).card ≤ D.card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  have heq := Finset.eq_of_subset_of_card_le subset (Finset.card_image_le.trans hcard)
  rw [heq, ← component_base (hc y (Finset.mem_of_mem_erase hy)) hp hd]
  exact Finset.mem_image_of_mem _ hy

structure StateOK (X : Finset ℕ) (lo A B P : ℕ) : Prop where
  pp : ∀ x ∈ X, IsPrimePow x
  pair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Nat.Coprime x y
  low : ∀ x ∈ X, lo ≤ x
  eqn : (∏ x ∈ X, (x+1)) * B = A * ∏ x ∈ X, x
  positiveA : 0 < A
  positiveB : 0 < B
  reduced : Nat.Coprime A B
  fresh : Nat.Coprime (∏ x ∈ X, x) P

theorem baselineDemand {X : Finset ℕ} {lo A B P : ℕ} (s : StateOK X lo A B P) :
    ∀ p ∈ B.primeFactors, p.Prime ∧ p ∣ ∏ x ∈ X, x := by
  intro p hp
  obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hB : B ∣ A * ∏ x ∈ X, x := s.eqn ▸ dvd_mul_left _ _
  exact ⟨hp', hd.trans (s.reduced.symm.dvd_of_dvd_mul_left hB)⟩

theorem erase_state {X : Finset ℕ} {lo A B P x : ℕ} (s : StateOK X lo A B P)
    (hx : x ∈ X) (hmin : ∀ y ∈ X, x ≤ y) :
    let g := (A*x).gcd (B*(x+1))
    StateOK (X.erase x) (x+1) ((A*x)/g) ((B*(x+1))/g) (P*x) := by
  classical
  let L := X.erase x
  let g := (A*x).gcd (B*(x+1))
  have pa := Nat.mul_pos s.positiveA (s.pp x hx).pos
  have pb := Nat.mul_pos s.positiveB (Nat.zero_lt_succ x)
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ pa
  have divA : (A*x)/g*g = A*x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have divB : (B*(x+1))/g*g = B*(x+1) := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hxprod : x * (∏ y ∈ L, y) = ∏ y ∈ X, y :=
    Finset.mul_prod_erase X (fun y => y) hx
  have hxshift : (x+1) * (∏ y ∈ L, (y+1)) = ∏ y ∈ X, (y+1) :=
    Finset.mul_prod_erase X (fun y => y+1) hx
  refine ⟨fun y hy => s.pp y (Finset.mem_of_mem_erase hy),
    fun y hy z hz => s.pair y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz),
    ?_, ?_, Nat.div_pos (Nat.gcd_le_left _ pa) pg, Nat.div_pos (Nat.gcd_le_right _ pb) pg,
    Nat.coprime_div_gcd_div_gcd pg, ?_⟩
  · intro y hy
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hmin y (Finset.mem_of_mem_erase hy))
      (Finset.ne_of_mem_erase hy).symm)
  · change (∏ y ∈ L, (y+1)) * ((B*(x+1))/g) = ((A*x)/g) * ∏ y ∈ L, y
    apply Nat.mul_right_cancel pg
    calc ((∏ y ∈ L, (y+1)) * ((B*(x+1))/g))*g =
            (∏ y ∈ L, (y+1)) * (B*(x+1)) := by rw [Nat.mul_assoc, divB]
         _ = ((x+1) * (∏ y ∈ L, (y+1))) * B := by ring
         _ = A * ∏ y ∈ X, y := by rw [hxshift, s.eqn]
         _ = (A*x) * ∏ y ∈ L, y := by rw [Nat.mul_assoc, hxprod]
         _ = (((A*x)/g) * ∏ y ∈ L, y)*g := by rw [mul_right_comm ((A*x)/g) _ g, divA]
  · have hd : (∏ y ∈ L, y) ∣ ∏ y ∈ X, y := hxprod ▸ dvd_mul_left _ _
    exact (Nat.Coprime.of_dvd_left hd s.fresh).mul_right
      (Nat.Coprime.prod_left (fun y hy => s.pair y (Finset.mem_of_mem_erase hy) x hx
        (Finset.ne_of_mem_erase hy)))

def pure (p : ℕ) : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k+1, n => if n=1 then true else n%p==0 && pure p k (n/p)

def primePower (x : ℕ) : Bool := 1 < x && pure x.minFac (x.log2+1) x

def terminal (lo A B P : ℕ) : Bool :=
  let y := B/(A-B)
  !(B%(A-B) == 0 && lo ≤ y && y.gcd P == 1)

private theorem erase_nodup (as : List ℕ) : as.eraseDups.Nodup := by
  match as with
  | [] => simp
  | a :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, erase_nodup _⟩
termination_by as.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem pure_pow {p e fuel : ℕ} (hp : 0 < p) (h : e ≤ fuel) :
    pure p fuel (p ^ e) = true := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by omega
    simp [he, pure]
  | succ fuel ih =>
    cases e with
    | zero => simp [pure]
    | succ e =>
      rw [pure]
      split_ifs with he
      · rfl
      · simpa [pow_succ, Nat.mul_div_cancel _ hp] using ih (e := e) (by omega)

theorem primePower_true {x : ℕ} (hx : IsPrimePow x) : primePower x = true := by
  obtain ⟨e, he, _, hxe⟩ := (isPrimePow_nat_iff_bounded_log_minFac x).mp hx
  have hpow := pure_pow (p := x.minFac) (e := e) (fuel := x.log2+1)
    (Nat.minFac_pos x) (by rw [Nat.log2_eq_log_two]; omega)
  rw [← hxe] at hpow
  have hx1 : 1 < x := hx.two_le
  simp [primePower, hx1, hpow]

theorem terminal_false {lo A B P x : ℕ} (hl : lo ≤ x) (hc : x.Coprime P)
    (he : (x+1)*B = A*x) (hB : 0 < B) : terminal lo A B P = false := by
  have hlt : B < A := by
    by_contra! h
    have := Nat.mul_le_mul_right x h
    nlinarith
  have hprod : (A-B)*x = B := by
    rw [Nat.sub_mul]
    nlinarith [Nat.sub_add_cancel (Nat.mul_le_mul_right x hlt.le)]
  have hdiv : B / (A-B) = x := by
    calc B / (A-B) = ((A-B)*x)/(A-B) := congrArg (· / (A-B)) hprod.symm
         _ = x := Nat.mul_div_cancel_left _ (by omega)
  have hmod : B % (A-B) = 0 := Nat.mod_eq_zero_of_dvd ⟨x, hprod.symm⟩
  simp [terminal, hdiv, hmod, hc.gcd_eq_one, hl]

/-- Bounded trial division with a fallback once the budget is exhausted. -/
def trialMin (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n.minFac
  | fuel+1, d =>
    if d*d > n then n else if n % d = 0 then d else trialMin n fuel (d+1)

theorem trialMin_eq (n fuel d : ℕ) (hn : 1 < n) (hd : 2 ≤ d) (hlo : d ≤ n.minFac) :
    trialMin n fuel d = n.minFac := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [trialMin]
    split_ifs with hcut hdvd
    · have prime : n.Prime := by
        by_contra h
        have b := Nat.minFac_sq_le_self (by omega : 0 < n) h
        have c := Nat.mul_le_mul hlo hlo
        rw [pow_two] at b
        omega
      exact prime.minFac_eq.symm
    · exact le_antisymm hlo (Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero hdvd))
    · apply ih _ (by omega)
      obtain h | h := eq_or_lt_of_le hlo
      · exact False.elim (hdvd (Nat.mod_eq_zero_of_dvd (h ▸ Nat.minFac_dvd n)))
      · omega

private def primalityMask : ℕ := 167269193191001170516995246879367623401850700235673655982230529087007497001150189464562167172244191810665887847061637079033572657587606724927176064411850673538816702094852249025170976846544894144492238547330879766103003737614588529869631274547146786486313136709493904720895941960615037390908827437698953474096249623860359480640047349040733433804728876364450963667628649245193472994473426299983829288535300331569658839843683941937484701719248710449059649772609232826660927442513874961446552519035703842425586329739136571385916008010499692353806298527098095619357949916717757471763375079695338045095734802867900539901811438653172260631408744187119026744886274190722977068970333058934735559698504818896666594967618205627427915668047813731528741984434253880829651365185257156926079584550717439298373834616543222621007932030195616966635627358210950933249166947190176851856626721766355737249649913525261767325505033525707650952451197669902386791427505854373774467592511445037955157363519844046070866012323564203247053923418941638476980895731673690269105846605963819878284099117073715073600110089079910239267591220513622217926920931339913069942301627691548028154720203269146609575157682076398045793038415042524529319710467963856177837558185933925900685196829348560910716449478050894130104705347519687402278780429129026019434214905354580682873162986740046246038598314168114689685857501050134492203190452427896082989429524668626650741086133683100285358314171585888160808657686833198165689617199176570794580594861549118782788264227169691791347263308662634291899095808175352666673055949591557628807748056299521597721933276401879259600207078203739783302354022502194460658715129277239489679570253190443510863937928258341813889673260710017639897506164389015195471697436293670556508944823627700409290748710269779349342587535181536813134901920073870552977622575556528345288257109379242710259321033707657002073809143306233535883750088962826233934576421995210730902178447093793160171627356086119361696607654532685304373715059901418912273687371106661903493110965724766007030303870277700083994961152287619313578287965106908428302670288859326911083417287658478213844557845922361261144224806426346987922659552956258949288101283104872720525023085898655803546626380592048131705867720734250305987681851326173632820163600387388398089026095858587764904854291170517090545362244570703885801746023014292672387375040109088651831279314994939204259824487691682661231343556742236296129252641239314489270072416416549932943048773654041359683229482796591192744407118102930670207618586551539454897832037593583882442517560181784165466616793266976983033634130664709045324600902327938386725285995086243230922494951386701173918319688395401655894166911689959525666459610030336487532811226847600197599099346233794078363367237022330741017754910105473671628337534780107084659727978666797848881380668633809988337108150512370914765984403579249663948211831376305688321379358431443456667195971489954005279332440019720317478881482193523834769250503063761868645030042252407951341026394430900079291938697570262873301146378433667503844425805937180871002202437528936895608469083367673199107442663630415017388768903934035674236405734062929156099190011071598442124521987854112885443963556185486289803374754941822528490518288516883219558122342523741976035593565290858151167088514316383423587538913203462632990060848589619930427250130428130884988916940638013701385075991330566996305098877980737551992278106273979311186940103821495400181313935519382687311666286856929354335347961436977426987638588447802144821439555205618073937498757307837188061159203981347318152194748959091212093235493788916715388209822873729588951940265253660059695704849699741647172533628588515596871466021548739162300985307143733129071686063097871954394342828399474722216537978868354775837798505520465938065648645012947725939503241475642256923523576262501678185947970243719608592625402812051035044612000128854163660698380721903388628306255117259081230879574984377360678362642469615230376812458697494087512253639549727677777791571409722171969421661069155656416027953758713000041815806570217028451575202876187083236942137962937080621987614123032731606781904254337327428221998691483670099003073108056738845992787333862413262589168163260674385337993343700836872004120669732156188963224065093100850773700462470906303131937560382334349997468350757403744335718854601575454245391401774015005518272801726874979019267349249602097480915186924984498959314184936572815501961886290417901595709001715157866529304118201049828994959092957467230085568207825160359576597044939531456250996897793728304503301986664974826207148065579099704589596858638161672280719273932556915174040025823485583427043874325793893343221010172613515662279283702259217760717545402883347162274913641573329347722091780519025801297201032612799322717574776178506885916555844224505711135948732252102732784827810585083122193635922599881491040354230967216654731796061870931844008552081037414143072843872955471407149682930418194076245284204274086611926846723351201777998483690543807511643388936308228593127757114645345922523921559538451340314989055523539009171241398077499560928811731408904581724401522402400390760933003529139272265025386252056773385300278995252352046095863967520848774577211110041904438900473448028126068785755337158310807628322116014699696668090567733086561902838770716848362489206927133868528735328455884800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 12000 in
private theorem primalityMask_eq : primalityMask = Nat.factorial 2048 := by decide +kernel

private theorem minFac_of_mask {x : ℕ} (hx : 1 < x) (hbound : x ≤ 4194304)
    (hcop : x.Coprime primalityMask) : x.minFac = x := by
  apply Nat.Prime.minFac_eq
  by_contra hnot
  have hm := Nat.minFac_sq_le_self (by omega : 0 < x) hnot
  have hsmall : x.minFac ≤ 2048 := by
    by_contra! hn
    have := Nat.mul_le_mul hn hn
    rw [pow_two] at hm
    omega
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  have hdiv : x.minFac ∣ primalityMask := by
    rw [primalityMask_eq]
    exact Nat.dvd_factorial hp.pos hsmall
  have hg : x.minFac ∣ x.gcd primalityMask := Nat.dvd_gcd (Nat.minFac_dvd x) hdiv
  rw [show x.gcd primalityMask = 1 from hcop] at hg
  exact hp.not_dvd_one hg

def fastMin (n : ℕ) : ℕ :=
  if n < 2 then n.minFac
  else if 2048 < n ∧ n ≤ 4194304 ∧ n.Coprime primalityMask then n
  else trialMin n 4096 2

theorem fastMin_eq (n : ℕ) : fastMin n = n.minFac := by
  unfold fastMin
  split_ifs with hn h
  · rfl
  · exact (minFac_of_mask (by omega) h.2.1 h.2.2).symm
  · exact trialMin_eq _ _ _ (by omega) (by decide) (Nat.minFac_prime (by omega)).two_le

/-- Primitive recursion lets the kernel evaluate this list without reducing
well-founded recursion for either factorization or primality. -/
def factorLoop : ℕ → ℕ → List ℕ
  | 0, n => n.primeFactorsList
  | fuel+1, n => if n < 2 then [] else
    let d := fastMin n
    d :: factorLoop fuel (n/d)

theorem factorLoop_eq (fuel n : ℕ) : factorLoop fuel n = n.primeFactorsList := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    rcases n with _ | _ | n
    · simp [factorLoop]
    · simp [factorLoop]
    · rw [factorLoop, if_neg (by omega)]
      dsimp only
      rw [fastMin_eq, ih, Nat.primeFactorsList_add_two]

def fastFactors (n : ℕ) : List ℕ := factorLoop (n.log2+1) n

theorem fastFactors_eq (n : ℕ) : fastFactors n = n.primeFactorsList := factorLoop_eq ..

def fastPrimePower (x : ℕ) : Bool := 1 < x && pure (fastMin x) (x.log2+1) x

theorem fastPrimePower_eq (x : ℕ) : fastPrimePower x = primePower x := by
  simp only [fastPrimePower, primePower, fastMin_eq]

private theorem state_valuation {X : Finset ℕ} {lo A B P : ℕ} (s : StateOK X lo A B P) (p : ℕ) :
    (∑ x ∈ X, (x+1).factorization p) + B.factorization p =
      A.factorization p + ∑ x ∈ X, x.factorization p := by
  have hp : ∀ x ∈ X, 0 < x := fun x hx => (s.pp x hx).pos
  have hs : ∀ x ∈ X, 0 < x+1 := by intros; omega
  have he := congrArg (fun z : ℕ => z.factorization p) s.eqn
  simpa only [Nat.factorization_mul (Finset.prod_pos hs).ne' s.positiveB.ne',
    Nat.factorization_mul s.positiveA.ne' (Finset.prod_pos hp).ne', Finsupp.add_apply,
    Nat.factorization_prod_apply (fun x hx => (hp x hx).ne'),
    Nat.factorization_prod_apply (fun x hx => (hs x hx).ne')] using he

private theorem odd_successors {X : Finset ℕ} (h : ∀ x ∈ X, ¬ 2 ∣ x) :
    X.card ≤ ∑ x ∈ X, (x+1).factorization 2 := by
  calc X.card = ∑ _x ∈ X, 1 := by simp
       _ ≤ _ := ?_
  refine Finset.sum_le_sum fun x hx => ?_
  have hx' := h x hx
  exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)

theorem even_required {X : Finset ℕ} {lo A B P : ℕ} (s : StateOK X lo A B P)
    (gt : A.factorization 2 < X.card + B.factorization 2) : ∃ x ∈ X, 2 ∣ x := by
  by_contra! allOdd
  have hzero : (∑ x ∈ X, x.factorization 2) = 0 :=
    Finset.sum_eq_zero (fun x hx => Nat.factorization_eq_zero_of_not_dvd (allOdd x hx))
  have he := state_valuation s 2
  have ho := odd_successors allOdd
  omega

theorem even_exponent_bound {X : Finset ℕ} {lo A B P x : ℕ} (s : StateOK X lo A B P)
    (hx : x ∈ X) (h2 : 2 ∣ x) : X.card - 1 + B.factorization 2 ≤
      A.factorization 2 + x.factorization 2 := by
  have ho : ∀ y ∈ X.erase x, ¬ 2 ∣ y := by
    intro y hy h2y
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    have hf := Nat.Coprime.of_dvd h2y h2 (s.pair y hy x hx hne)
    norm_num at hf
  have he := state_valuation s 2
  have hsum := Finset.add_sum_erase X (fun y : ℕ => y.factorization 2) hx
  have h0 : (∑ y ∈ X.erase x, y.factorization 2) = 0 :=
    Finset.sum_eq_zero (fun y hy => Nat.factorization_eq_zero_of_not_dvd (ho y hy))
  have hsum' := Finset.add_sum_erase X (fun y : ℕ => (y+1).factorization 2) hx
  have hcard := Finset.card_erase_of_mem hx
  have hodd := odd_successors ho
  omega

/-- Multiply by `p` until the running power reaches `z` or fuel is exhausted. -/
def roundPowerLoop (p z : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => if z ≤ x then x else roundPowerLoop p z k (x*p)

def roundPower (p z : ℕ) : ℕ := roundPowerLoop p z (z.log2+2) 1

private theorem roundPowerLoop_le {p z : ℕ} (hp : 2 ≤ p) (k a e : ℕ)
    (ha : a ≤ e) (hz : z ≤ p^e) : roundPowerLoop p z k (p^a) ≤ p^e := by
  induction k generalizing a with
  | zero => exact Nat.pow_le_pow_right (by omega) ha
  | succ k ih =>
    rw [roundPowerLoop]
    split_ifs with h
    · exact Nat.pow_le_pow_right (by omega) ha
    · have hne : a ≠ e := by rintro rfl; exact h hz
      rw [← pow_succ]
      exact ih (a+1) (by omega)

theorem roundPower_le {p z e : ℕ} (hp : 2 ≤ p) (hz : z ≤ p^e) : roundPower p z ≤ p^e := by
  simpa [roundPower] using roundPowerLoop_le hp (z.log2+2) 0 e (Nat.zero_le _) hz

/-- Lower bound on a remaining component with prime base `p`. -/
def forcedFloor (k A B p z : ℕ) : ℕ :=
  roundPower p (max z (max (p ^ B.factorization p)
    (if p = 2 then 2 ^ (k - 1 + B.factorization 2 - A.factorization 2) else 1)))

theorem forcedFloor_le {X : Finset ℕ} {lo A B P x : ℕ} (s : StateOK X lo A B P)
    (hx : x ∈ X) {z : ℕ} (hz : z ≤ x) : forcedFloor X.card A B x.minFac z ≤ x := by
  have hpp := s.pp x hx
  have hp := Nat.minFac_prime hpp.ne_one
  have hd := Nat.minFac_dvd x
  have hprod : B ∣ ∏ y ∈ X, y := s.reduced.symm.dvd_of_dvd_mul_left
    (s.eqn ▸ dvd_mul_left _ _)
  have hpos (y : ℕ) (hy : y ∈ X) := (s.pp y hy).pos
  have hle := (Nat.factorization_le_iff_dvd s.positiveB.ne' (Finset.prod_pos hpos).ne').mpr hprod
  have hv := Finsupp.le_def.mp hle x.minFac
  rw [Nat.factorization_prod_apply (fun y hy => (hpos y hy).ne')] at hv
  have hsingle : (∑ y ∈ X, y.factorization x.minFac) = x.factorization x.minFac := by
    apply Finset.sum_eq_single_of_mem x hx
    intro y hy hne
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hydiv
    have hcop := Nat.Coprime.of_dvd hydiv hd (s.pair y hy x hx hne)
    exact hp.ne_one (by simpa [Nat.Coprime] using hcop)
  rw [hsingle] at hv
  have heq := hpp.minFac_pow_factorization_eq
  have hfloor : x.minFac ^ B.factorization x.minFac ≤ x :=
    (Nat.pow_le_pow_right hp.one_lt.le hv).trans heq.le
  have htwo : (if x.minFac = 2 then 2 ^ (X.card-1+B.factorization 2-A.factorization 2) else 1) ≤ x := by
    split_ifs with h
    · rw [h] at heq hd
      have hv2 := even_exponent_bound s hx hd
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans heq.le
    · exact hpp.pos
  exact (roundPower_le hp.two_le (e := x.factorization x.minFac)
    ((max_le hz (max_le hfloor htwo)).trans heq.ge)).trans heq.le

private theorem base_injOn {X : Finset ℕ} {lo A B P : ℕ} (s : StateOK X lo A B P) :
    Set.InjOn Nat.minFac (X : Set ℕ) := by
  intro x hx y hy h
  by_contra hne
  have hn := s.pair x hx y hy hne
  have hc := Nat.Coprime.of_dvd (Nat.minFac_dvd x) (h ▸ Nat.minFac_dvd y) hn
  have hp := Nat.minFac_prime (s.pp x hx).ne_one
  exact hp.ne_one (by simpa [Nat.Coprime] using hc)

private theorem prod_by_base {X D : Finset ℕ} (hf : Set.InjOn Nat.minFac (X : Set ℕ))
    (hD : D ⊆ X.image Nat.minFac) (z : ℕ) (v : ℕ → ℕ) :
    (∏ x ∈ X, if x.minFac ∈ D then v x.minFac else z) =
      (∏ p ∈ D, v p) * z^(X.card - D.card) := by
  classical
  let I := X.image Nat.minFac
  let w := fun p : ℕ => if p ∈ D then v p else z
  change (∏ x ∈ X, w x.minFac) = _
  have hdiff : (∏ p ∈ I \ D, w p) = z^((I \ D).card) := by
    calc (∏ p ∈ I \ D, w p) = ∏ _p ∈ I \ D, z :=
            Finset.prod_congr rfl fun p hp => if_neg (Finset.mem_sdiff.mp hp).2
         _ = _ := Finset.prod_const _
  have hin : (∏ p ∈ D, w p) = ∏ p ∈ D, v p :=
    Finset.prod_congr rfl fun p hp => if_pos hp
  calc
    (∏ x ∈ X, w x.minFac) = ∏ p ∈ I, w p := (Finset.prod_image hf).symm
    _ = (∏ p ∈ I \ D, w p) * ∏ p ∈ D, w p := (Finset.prod_sdiff hD).symm
    _ = _ := by rw [hdiff, hin, Finset.card_sdiff_of_subset hD, Finset.card_image_of_injOn hf, mul_comm]

/-- Bound the remaining abundancy using a different lower bound for each forced
base and a common lower bound for every additional component. -/
theorem forced_ratio {X D : Finset ℕ} {lo A B P z : ℕ} (s : StateOK X lo A B P)
    (hD : D ⊆ X.image Nat.minFac) (v : ℕ → ℕ)
    (hsmall : ∀ x ∈ X, z ≤ x) (hlarge : ∀ x ∈ X, x.minFac ∈ D → v x.minFac ≤ x) :
    A * ((∏ p ∈ D, v p) * z^(X.card-D.card)) ≤
      B * ((∏ p ∈ D, (v p+1)) * (z+1)^(X.card-D.card)) := by
  classical
  let m := fun x : ℕ => if x.minFac ∈ D then v x.minFac else z
  have hm : ∀ x ∈ X, m x ≤ x := by
    intro x hx
    simp only [m]
    split_ifs with h
    · exact hlarge x hx h
    · exact hsmall x hx
  have hab := ratio_coordinate_bound X m hm
  have hx : 0 < ∏ x ∈ X, x := Finset.prod_pos fun x hx => (s.pp x hx).pos
  have h : A * (∏ x ∈ X, m x) ≤ B * ∏ x ∈ X, (m x+1) := by
    apply Nat.le_of_mul_le_mul_right _ hx
    calc
      (A*(∏ x ∈ X, m x)) * (∏ x ∈ X, x) = (A*(∏ x ∈ X, x)) * ∏ x ∈ X, m x := by ring
      _ = B*((∏ x ∈ X, (x+1)) * (∏ x ∈ X, m x)) := by rw [← s.eqn]; ring
      _ ≤ B*((∏ x ∈ X, x) * ∏ x ∈ X, (m x+1)) := Nat.mul_le_mul_left _ hab
      _ = (B*(∏ x ∈ X, (m x+1))) * ∏ x ∈ X, x := by ring
  have hsucc : (∏ x ∈ X, (m x+1)) =
      ∏ x ∈ X, (if x.minFac ∈ D then v x.minFac+1 else z+1) := by
    apply Finset.prod_congr rfl
    intro x hx
    simp only [m]
    split_ifs <;> rfl
  rw [hsucc, prod_by_base (base_injOn s) hD (z+1) (fun p => v p+1)] at h
  exact (prod_by_base (base_injOn s) hD z v) ▸ h

def forcedBases (k A B : ℕ) : Finset ℕ :=
  if A.factorization 2 < k + B.factorization 2 then insert 2 B.primeFactors else B.primeFactors

private theorem forcedBases_subset {X : Finset ℕ} {lo A B P : ℕ} (s : StateOK X lo A B P) :
    forcedBases X.card A B ⊆ X.image Nat.minFac := by
  have hB := demand_subset s.pp (baselineDemand s)
  unfold forcedBases
  split_ifs with h
  · obtain ⟨x, hx, hx2⟩ := even_required s h
    apply Finset.insert_subset _ hB
    exact Finset.mem_image.mpr ⟨x, hx, component_base (s.pp x hx) Nat.prime_two hx2⟩
  · exact hB

def possibleFloor (k A B z : ℕ) : Bool :=
  let D := forcedBases k A B
  let v := fun p => forcedFloor k A B p z
  A * ((∏ p ∈ D, v p) * z^(k-D.card)) ≤ B * ((∏ p ∈ D, (v p+1)) * (z+1)^(k-D.card))

theorem possibleFloor_of_le {X : Finset ℕ} {lo A B P z : ℕ} (s : StateOK X lo A B P)
    (hz : ∀ x ∈ X, z ≤ x) : possibleFloor X.card A B z = true := by
  exact decide_eq_true (forced_ratio s (forcedBases_subset s) _ hz
    (fun _x hx _ => forcedFloor_le s hx (hz _ hx)))

/-- The gcd extracts the low power of two using the kernel's integer arithmetic. -/
def fastValTwo (n : ℕ) : ℕ := (n.gcd (2^n.log2)).log2

theorem fastValTwo_eq (n : ℕ) : fastValTwo n = n.factorization 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rfl
  · let e := n.factorization 2
    have hd : 2^e ∣ n := Nat.ordProj_dvd n 2
    have he : e ≤ n.log2 := (Nat.le_log2 hn.ne').mpr (Nat.le_of_dvd hn hd)
    have hg : n.gcd (2^n.log2) = 2^e := by
      apply Nat.dvd_antisymm _ (Nat.dvd_gcd hd (pow_dvd_pow 2 he))
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right n (2^n.log2))
      have hc := Nat.gcd_dvd_left n (2^n.log2)
      rw [hk] at hc ⊢
      exact pow_dvd_pow _ ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp hc)
    rw [fastValTwo, hg, Nat.log2_two_pow]

/-- Enumerate powers by restricting both ends of the exponent interval. -/
def powersBetween (p l u : ℕ) : List ℕ :=
  let e := Nat.clog p l
  (List.range' e (Nat.log p u + 1 - e)).map (p ^ ·)

theorem pow_mem_powersBetween {p e l u : ℕ} (hp : p.Prime) (hl : l ≤ p^e) (hu : p^e ≤ u) :
    p^e ∈ powersBetween p l u := by
  have hL : Nat.clog p l ≤ e := (Nat.clog_mono_right p hl).trans (Nat.clog_pow p e hp.one_lt).le
  have hU := Nat.le_log_of_pow_le hp.one_lt hu
  apply List.mem_map.mpr
  exact ⟨e, List.mem_range'_1.mpr ⟨hL, by omega⟩, rfl⟩

/-- Wheel enumeration of prime powers in the wide free-component intervals. -/
def wheelCandidates (W l u A P : ℕ) : List ℕ :=
  let rs := (List.range W).filter fun r => r.gcd W == 1 && decide ((r+1).gcd (W.gcd P) ∣ A)
  let js := List.range' (l/W) (u/W+1-l/W)
  (W.primeFactorsList.flatMap fun p => powersTo p u) ++
    (js.flatMap fun j => rs.map fun r => r + W*j)

theorem mem_wheelCandidates {X : Finset ℕ} {lo A B P x W l u : ℕ} (s : StateOK X lo A B P)
    (hx : x ∈ X) (hl : l ≤ x) (hu : x ≤ u) (hW : 0 < W) : x ∈ wheelCandidates W l u A P := by
  classical
  by_cases hc : x.Coprime W
  · let d := (x%W+1).gcd (W.gcd P)
    have hdW : d ∣ W := (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)
    have hdP : d ∣ P := (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)
    have hdx : d ∣ x+1 := by
      have h := dvd_add (Nat.gcd_dvd_left (x%W+1) (W.gcd P)) (dvd_mul_of_dvd_left hdW (x/W))
      have he : (x%W+1)+W*(x/W) = x+1 := by have := Nat.mod_add_div x W; omega
      exact he ▸ h
    have hfull : d ∣ A * ∏ y ∈ X, y := s.eqn ▸
      dvd_mul_of_dvd_left (hdx.trans (Finset.dvd_prod_of_mem (fun y : ℕ => y+1) hx)) B
    have hda := (Nat.Coprime.of_dvd_left hdP s.fresh.symm).dvd_of_dvd_mul_right hfull
    have hg : (x%W).gcd W = 1 := (Nat.gcd_rec W x).symm.trans hc.symm.gcd_eq_one
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨x/W, List.mem_range'_1.mpr ⟨Nat.div_le_div_right hl, ?_⟩, ?_⟩
    · have := Nat.div_le_div_right (c := W) hu
      omega
    · apply List.mem_map.mpr
      refine ⟨x%W, ?_, Nat.mod_add_div x W⟩
      simp [List.mem_filter, Nat.mod_lt _ hW, hg, show (x%W+1).gcd (W.gcd P) ∣ A from hda]
  · obtain ⟨p, hp, hpx, hpW⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨p, (Nat.mem_primeFactorsList_iff_dvd hW.ne' hp).mpr hpW, ?_⟩
    have hbase := component_base (s.pp x hx) hp hpx
    have he := (s.pp x hx).minFac_pow_factorization_eq
    rw [hbase] at he
    exact he ▸ pow_mem_powersTo hp (he.le.trans hu)

def strongBases (k A B : ℕ) : List ℕ :=
  let fs := fastFactors B
  if fastValTwo A < k + fs.count 2 then fs.eraseDups.insert 2 else fs.eraseDups

private theorem strongBases_set (k A B : ℕ) :
    (strongBases k A B).toFinset = forcedBases k A B := by
  simp only [strongBases, forcedBases, fastValTwo_eq, fastFactors_eq, Nat.primeFactorsList_count_eq]
  split_ifs <;> ext p <;> simp

private theorem strongBases_nodup (k A B : ℕ) : (strongBases k A B).Nodup := by
  unfold strongBases
  dsimp only
  split_ifs
  · exact (erase_nodup _).insert
  · exact erase_nodup _

private theorem strongBases_length (k A B : ℕ) :
    (strongBases k A B).length = (forcedBases k A B).card := by
  rw [← strongBases_set, List.toFinset_card_of_nodup (strongBases_nodup ..)]

theorem strongBasesLength_le {X : Finset ℕ} {lo A B P : ℕ} (s : StateOK X lo A B P) :
    (strongBases X.card A B).length ≤ X.card := by
  rw [strongBases_length]
  exact (Finset.card_le_card (forcedBases_subset s)).trans Finset.card_image_le

theorem evenComponentFloor {X : Finset ℕ} {lo A B P x : ℕ} (s : StateOK X lo A B P)
    (hx : x ∈ X) (he : x%2 = 0) : 2^(X.card-1+fastValTwo B-fastValTwo A) ≤ x := by
  simp only [fastValTwo_eq]
  have h2 : 2 ∣ x := Nat.dvd_of_mod_eq_zero he
  have hval := even_exponent_bound s hx h2
  exact (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : X.card-1+B.factorization 2-A.factorization 2 ≤ x.factorization 2)).trans
    (Nat.ordProj_le 2 (s.pp x hx).ne_zero)

private theorem forcedBaseDemand {X : Finset ℕ} {lo A B P : ℕ} (s : StateOK X lo A B P) :
    ∀ p ∈ forcedBases X.card A B, p.Prime ∧ p ∣ ∏ x ∈ X, x := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (forcedBases_subset s hp)
  exact ⟨Nat.minFac_prime (s.pp x hx).ne_one, (Nat.minFac_dvd x).trans (Finset.dvd_prod_of_mem (fun y : ℕ => y) hx)⟩

private theorem strongSucc {X : Finset ℕ} {lo A B P x q : ℕ} (s : StateOK X lo A B P)
    (hx : x ∈ X) (hm : x.minFac ∉ forcedBases X.card A B)
    (hnear : (forcedBases X.card A B).card+1 = X.card) (hq : q.Prime) (hd : q ∣ x+1) :
    q ∈ ((fastFactors A ++ strongBases X.card A B).eraseDups) := by
  have hright : q ∣ A * ∏ y ∈ X, y := s.eqn ▸
    dvd_mul_of_dvd_left (hd.trans (Finset.dvd_prod_of_mem (fun y : ℕ => y+1) hx)) B
  simp only [List.mem_eraseDups, List.mem_append]
  rcases hq.dvd_mul.mp hright with hA | hh
  · exact Or.inl (fastFactors_eq A ▸ (Nat.mem_primeFactorsList_iff_dvd s.positiveA.ne' hq).mpr hA)
  · obtain ⟨y, hy, hqy⟩ := (hq.prime.dvd_finsetProd_iff (fun y : ℕ => y)).mp hh
    have hn : y ≠ x := by
      rintro rfl
      exact hq.not_dvd_one (by simpa using Nat.dvd_sub hd hqy)
    have hd := remaining_base_mem s.pp (forcedBaseDemand s) hnear hx hm (Finset.mem_erase.mpr ⟨hn, hy⟩) hq hqy
    apply Or.inr
    rw [← strongBases_set] at hd
    exact List.mem_toFinset.mp hd

def fastFloor (k A B z : ℕ) : Bool :=
  let fb := fastFactors B
  let a := fastValTwo A
  let b := fb.count 2
  let d := if a < k+b then insert 2 fb.toFinset else fb.toFinset
  let v := fun p => roundPower p (max z (max (p ^ fb.count p)
    (if p=2 then 2 ^ (k-1+b-a) else 1)))
  A * ((∏ p ∈ d, v p) * z^(k-d.card)) ≤ B * ((∏ p ∈ d, (v p+1)) * (z+1)^(k-d.card))

theorem fastFloor_eq (k A B z : ℕ) : fastFloor k A B z = possibleFloor k A B z := by
  simp only [fastFloor, possibleFloor, forcedBases, forcedFloor, fastFactors_eq,
    Nat.primeFactorsList_count_eq, Nat.primeFactors, fastValTwo_eq]
  rfl

/-- Ordered distinct positive integers give the telescoping consecutive-integer bound. -/
theorem staircase_prod (X : Finset ℕ) (z : ℕ) (hz : ∀ x ∈ X, z ≤ x) :
    z * (∏ x ∈ X, (x+1)) ≤ (z+X.card) * ∏ x ∈ X, x := by
  induction X using Finset.induction_on_min generalizing z with
  | empty => simp
  | insert a X hlo ih =>
    have ha : a ∉ X := fun h => (hlo a h).false
    have hza := hz a (Finset.mem_insert_self ..)
    have hi := ih (a+1) hlo
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc
      z * ((a + 1) * ∏ x ∈ X, (x + 1)) ≤ z * ((a + 1 + X.card) * ∏ x ∈ X, x) :=
        Nat.mul_le_mul_left z hi
      _ = (z * (a+1+X.card)) * ∏ x ∈ X, x := by ring
      _ ≤ ((z + (X.card + 1)) * a) * ∏ x ∈ X, x := by
        apply Nat.mul_le_mul_right
        nlinarith [Nat.mul_le_mul_right X.card hza]
      _ = _ := by ring

theorem staircase_bound {X : Finset ℕ} {lo A B P z : ℕ} (s : StateOK X lo A B P)
    (hz : ∀ x ∈ X, z ≤ x) : A*z ≤ B*(z+X.card) := by
  have hprod := Finset.prod_pos (f := fun x : ℕ => x)
    (s := X) (fun x hx => (s.pp x hx).two_le.trans_lt' (by decide : 0<2))
  apply Nat.le_of_mul_le_mul_right _ hprod
  calc
    (A*z) * ∏ x ∈ X, x = z * ((∏ x ∈ X, (x+1)) * B) := by rw [s.eqn]; ring
    _ = B * (z * ∏ x ∈ X, (x+1)) := by ring
    _ ≤ B * ((z+X.card) * ∏ x ∈ X, x) := Nat.mul_le_mul_left B (staircase_prod X z hz)
    _ = _ := by ring

theorem staircase_cut {X : Finset ℕ} {lo A B P z : ℕ} (s : StateOK X lo A B P)
    (hAB : B < A) (hz : ∀ x ∈ X, z ≤ x) : z ≤ B*X.card/(A-B) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < A-B)).2
  have h := staircase_bound s hz
  rw [Nat.mul_sub, Nat.mul_comm z A, Nat.mul_comm z B]
  rw [Nat.mul_add] at h
  omega

private def lowerQuot (l a : ℕ) : ℕ := if l = 0 then 0 else (l-1)/a + 1

private theorem lowerQuot_le {l a b : ℕ} (ha : 0 < a) (h : l ≤ a*b) :
    lowerQuot l a ≤ b := by
  unfold lowerQuot
  split_ifs with hl
  · omega
  · apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul ha).mpr
    rw [Nat.mul_comm]; omega

/-- Enumerate smooth numbers within the requested interval. In the last block,
only powers between the two remaining bounds are generated. -/
def narrowSmooth : List ℕ → ℕ → ℕ → List ℕ
  | [], l, u => if l ≤ 1 ∧ 1 ≤ u then [1] else []
  | p::ps, l, u => if ps.isEmpty then powersBetween p l u else
      (powersTo p u).flatMap fun a => (narrowSmooth ps (lowerQuot l a) (u/a)).map (a * ·)

private theorem narrowOne {p l u : ℕ} (hl : l ≤ 1) : 1 ∈ powersBetween p l u := by
  unfold powersBetween
  rw [Nat.clog_of_right_le_one hl p]
  apply List.mem_map.mpr
  exact ⟨0, List.mem_range'_1.mpr ⟨by omega, by omega⟩, pow_zero _⟩

theorem mem_narrowSmooth {ps : List ℕ} {n l u : ℕ} (hn : 0 < n) (hl : l ≤ n) (hu : n ≤ u)
    (hall : ∀ q, q.Prime → q ∣ n → q ∈ ps) : n ∈ narrowSmooth ps l u := by
  induction ps generalizing n l u with
  | nil =>
    have hone : n = 1 := by
      by_contra h
      obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
      simpa using hall q hq hd
    simp [narrowSmooth, hone, hone ▸ hl, hone ▸ hu]
  | cons p ps ih =>
    cases hp0 : ps with
    | nil =>
      simp only [narrowSmooth, List.isEmpty_nil, if_true]
      by_cases hp : p.Prime
      · have he : n = p ^ n.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd hn.ne'
          (fun hq hd => by simpa [hp0] using hall _ hq hd)
        rw [he] at hl hu ⊢
        exact pow_mem_powersBetween hp hl hu
      · have hone : n = 1 := by
          by_contra h
          obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
          have he : q=p := by simpa [hp0] using hall _ hq hd
          exact hp (he ▸ hq)
        exact hone ▸ narrowOne (hone ▸ hl)
    | cons q qs =>
      rw [narrowSmooth, if_neg (by simp : ¬(q::qs).isEmpty = true)]
      apply List.mem_flatMap.mpr
      by_cases hp : p.Prime
      · let a := p ^ n.factorization p
        have ha := pow_mem_powersTo hp ((Nat.ordProj_le p hn.ne').trans hu)
        have had : a * (n/a) = n := Nat.ordProj_mul_ordCompl_eq_self n p
        refine ⟨a, ha, List.mem_map.mpr ⟨n/a, ?_, had⟩⟩
        rw [← hp0]
        have hla : l ≤ a * (n/a) := by rw [had]; exact hl
        apply ih (Nat.ordCompl_pos p hn.ne') (lowerQuot_le (pow_pos hp.pos _) hla) (Nat.div_le_div_right hu)
        intro t ht hd
        exact (List.mem_cons.mp (hall t ht (hd.trans (Nat.ordCompl_dvd n p)))).resolve_left
          (fun e => Nat.not_dvd_ordCompl hp hn.ne' (e ▸ hd))
      · refine ⟨1, one_mem_powersTo (hn.trans_le hu), List.mem_map.mpr ⟨n, ?_, one_mul _⟩⟩
        rw [← hp0, Nat.div_one]
        apply ih hn (lowerQuot_le (by decide) (by simpa using hl)) hu
        exact fun t ht hd => (List.mem_cons.mp (hall t ht hd)).resolve_left (fun e => hp (e ▸ ht))

/-- Modular exponentiation by repeated squaring. The exponent fallback makes
the computation structural without requiring arithmetic proofs in its body. -/
def residuePower (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, p, e => p^e % q
  | fuel+1, p, e =>
    if e=0 then 1%q else
      let v := residuePower q fuel (p*p%q) (e/2)
      if e%2=0 then v else v*p%q

private theorem residuePower_cast (q fuel p e : ℕ) :
    (residuePower q fuel p e : ZMod q) = (p : ZMod q)^e := by
  induction fuel generalizing p e with
  | zero => simp [residuePower]
  | succ fuel ih =>
    rw [residuePower]
    split_ifs with he hpar
    · simp [he]
    · have h : e = 2*(e/2) := by omega
      rw [ih, ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul, ← h]
    · have h : e = 2*(e/2)+1 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih, ZMod.natCast_mod, Nat.cast_mul,
        ← pow_two, ← pow_mul, ← pow_succ, ← h]

def noSuccessor (p q : ℕ) : Bool :=
  let t := (q-1) / ((q-1).gcd (2^(q-1).log2))
  2 < q && (p%q==0 || t%2==1 && residuePower q (t.log2+1) p t == 1)

theorem noSuccessor_sound {p q e : ℕ} (h : noSuccessor p q = true) (he : 0 < e) :
    ¬ q ∣ p^e+1 := by
  let t := (q-1) / ((q-1).gcd (2^(q-1).log2))
  change (decide (2 < q) && (p%q==0 || t%2==1 && residuePower q (t.log2+1) p t == 1)) = true at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hq,hp | ⟨ho,hp⟩⟩ := h
  · intro hd
    have hd1 : q ∣ 1 := by
      simpa using Nat.dvd_sub hd (dvd_pow (Nat.dvd_of_mod_eq_zero hp) he.ne')
    have := Nat.le_of_dvd Nat.one_pos hd1
    omega
  · intro hd
    have hpz := residuePower_cast q (t.log2+1) p t
    rw [hp, Nat.cast_one] at hpz
    have hez : (p : ZMod q)^e + 1 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hez' : (p : ZMod q)^e = -1 := eq_neg_of_add_eq_zero_left hez
    have hodd : Odd t := Nat.odd_iff.mpr ho
    have hh := congrArg (·^t) hez'
    rw [← pow_mul, Nat.mul_comm e t, pow_mul, ← hpz, one_pow, hodd.neg_one_pow] at hh
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by
      have := congrArg (·+(1 : ZMod q)) hh
      simpa [one_add_one_eq_two] using this
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp h2)
    omega

/-- An odd prime with no available successor among the forced bases must be
supplied entirely by the one free component. -/
private theorem missingSupply_dvd {X : Finset ℕ} {lo A B P x q : ℕ} (s : StateOK X lo A B P)
    (hx : x ∈ X) (hm : x.minFac ∉ forcedBases X.card A B)
    (hn : (forcedBases X.card A B).card + 1 = X.card) (hq : q.Prime) (hqA : q ∣ A)
    (hb : ∀ p ∈ strongBases X.card A B, noSuccessor p q = true) :
    q ^ A.factorization q ∣ x+1 := by
  have hB : B.factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have := Nat.Coprime.of_dvd hqA hd s.reduced
    exact hq.ne_one ((Nat.coprime_self q).mp this)
  have hzero : (∑ y ∈ X.erase x, (y+1).factorization q) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    apply Nat.factorization_eq_zero_of_not_dvd
    have hpp := s.pp y (Finset.mem_of_mem_erase hy)
    have hp := Nat.minFac_prime hpp.ne_one
    have hd := Nat.minFac_dvd y
    have hmem := remaining_base_mem s.pp (forcedBaseDemand s) hn hx hm hy hp hd
    rw [← strongBases_set, List.mem_toFinset] at hmem
    have he := hp.factorization_pos_of_dvd hpp.ne_zero hd
    have hnq := noSuccessor_sound (hb _ hmem) he
    rwa [hpp.minFac_pow_factorization_eq] at hnq
  apply (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero x)).2
  change A.factorization q ≤ (x+1).factorization q
  have hv := state_valuation s q
  have hs := Finset.add_sum_erase X (fun y => (y+1).factorization q) hx
  omega

private def missedPower (A : ℕ) (ds : List ℕ) : ℕ :=
  let fs := fastFactors A
  ((fs.eraseDups.filter (fun q => ds.all (fun p => noSuccessor p q))).map
    (fun q => q^(fs.count q))).foldr max 1

private theorem foldMax_dvd {ns : List ℕ} {m : ℕ} (h : ∀ v ∈ ns, v ∣ m) :
    ns.foldr max 1 ∣ m := by
  induction ns with
  | nil => exact one_dvd _
  | cons a ns ih =>
    simp only [List.foldr_cons]
    rcases max_choice a (ns.foldr max 1) with he | he
    · rw [he]; exact h a (by simp)
    · rw [he]; exact ih (fun v hv => h v (by simp [hv]))

theorem missedPower_dvd {X : Finset ℕ} {lo A B P x : ℕ} (s : StateOK X lo A B P)
    (hx : x ∈ X) (hm : x.minFac ∉ forcedBases X.card A B)
    (hn : (forcedBases X.card A B).card + 1 = X.card) :
    missedPower A (strongBases X.card A B) ∣ x+1 := by
  unfold missedPower
  apply foldMax_dvd
  intro v hv
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hq, hf⟩ := List.mem_filter.mp hq
  rw [List.mem_eraseDups, fastFactors_eq] at hq
  rw [fastFactors_eq, Nat.primeFactorsList_count_eq]
  exact missingSupply_dvd s hx hm hn (Nat.prime_of_mem_primeFactorsList hq)
    (Nat.dvd_of_mem_primeFactorsList hq) (List.all_eq_true.mp hf)

def stairCandidates (k A B l u P : ℕ) : List ℕ :=
  let ds := strongBases k A B
  let forced := ds.flatMap fun p => powersBetween p l u
  if ds.length = k then forced
  else if ds.length+1 = k then
    let m := missedPower A ds
    forced ++ ((narrowSmooth (fastFactors A ++ ds).eraseDups (lowerQuot (l+1) m) ((u+1)/m)).map
      (fun v => m*v - 1))
  else if u-l < 300 then List.range' l (u+1-l)
  else wheelCandidates 30 l u A P

theorem mem_stairCandidates {X : Finset ℕ} {lo A B P x l u k : ℕ}
    (s : StateOK X lo A B P) (hx : x ∈ X) (hl : l ≤ x) (hu : x ≤ u) (hk : X.card = k) :
    x ∈ stairCandidates k A B l u P := by
  subst k
  let D := forcedBases X.card A B
  let ds := strongBases X.card A B
  have hlen : ds.length = D.card := strongBases_length ..
  have hforced (hm : x.minFac ∈ D) : x ∈ ds.flatMap (fun p => powersBetween p l u) := by
    apply List.mem_flatMap.mpr
    have hpp := s.pp x hx
    have heq := hpp.minFac_pow_factorization_eq
    have hw := pow_mem_powersBetween (Nat.minFac_prime hpp.ne_one) (hl.trans heq.ge) (heq.le.trans hu)
    refine ⟨x.minFac, ?_, (congrArg (· ∈ powersBetween x.minFac l u) heq).mp hw⟩
    apply List.mem_toFinset.mp
    rw [show ds.toFinset = D from strongBases_set ..]
    exact hm
  simp only [stairCandidates]
  split_ifs with hfull hnear hsmall
  · exact hforced (base_mem_of_full s.pp (forcedBaseDemand s) (hlen.symm.trans hfull) hx)
  · by_cases hm : x.minFac ∈ D
    · exact List.mem_append_left _ (hforced hm)
    · apply List.mem_append_right
      apply List.mem_map.mpr
      have hnear' : D.card+1 = X.card := by change ds.length+1 = X.card at hnear; omega
      let m := missedPower A ds
      have hd : m ∣ x+1 := missedPower_dvd s hx hm hnear'
      have hmul : m*((x+1)/m) = x+1 := Nat.mul_div_cancel' hd
      have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
      refine ⟨(x+1)/m, mem_narrowSmooth
        (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd) hmpos)
        (lowerQuot_le hmpos (by rw [hmul]; omega))
        (Nat.div_le_div_right (by omega : x+1 ≤ u+1))
        (fun q hq hdiv => strongSucc s hx hm hnear' hq
          (hdiv.trans (Nat.div_dvd_of_dvd hd))), ?_⟩
      change m*((x+1)/m)-1 = x
      rw [hmul]; omega
  · exact List.mem_range'_1.mpr ⟨hl, by omega⟩
  · exact mem_wheelCandidates s hx hl hu (by decide)

/-- Refine an exclusive upper bound using a necessary test at at most `fuel` midpoints. -/
def refineUpper (ok : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
      if hi ≤ lo+1 then hi else
        let mid := (lo+hi)/2
        if ok mid then refineUpper ok fuel mid hi else refineUpper ok fuel lo mid

theorem refineUpper_gt (ok : ℕ → Bool) (fuel lo hi x : ℕ) (hx : x < hi)
    (hpass : ∀ z, z ≤ x → ok z = true) : x < refineUpper ok fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => exact hx
  | succ fuel ih =>
    rw [refineUpper]
    split
    · exact hx
    · dsimp only
      split
      · apply ih; exact hx
      · rename_i hmid
        apply ih
        by_contra! h
        exact hmid (hpass _ h)

def stairUpper (k A B l : ℕ) : ℕ :=
  refineUpper (fastFloor k A B) 4 l (B*k/(A-B)+1) - 1

theorem le_stairUpper {X : Finset ℕ} {lo A B P x l : ℕ} (s : StateOK X lo A B P)
    (hAB : B < A) (hmin : ∀ y ∈ X, x ≤ y) : x ≤ stairUpper X.card A B l := by
  have h₁ := staircase_cut s hAB hmin
  have h₂ := refineUpper_gt (fastFloor X.card A B) 4 l (B*X.card/(A-B)+1) x (by omega)
    fun z hz => by
      rw [fastFloor_eq]
      exact possibleFloor_of_le s (fun y hy => hz.trans (hmin y hy))
  unfold stairUpper
  omega

def stairSearch : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, A, B, _ => A != B
  | 1, lo, A, B, P => terminal lo A B P
  | r+2, lo, A, B, P =>
      let k := r+2
      if A ≤ B ∨ B.gcd P ≠ 1 ∨ B*(lo+k) < A*lo then true
      else if (strongBases k A B).length > k ∨ fastFloor k A B lo = false then true
      else
        let l := max lo (B/(A-B)+1)
        let u := stairUpper k A B l
        (stairCandidates k A B l u P).all fun x =>
          if x < l ∨ u < x ∨ x.gcd P ≠ 1 ∨ fastPrimePower x = false ∨
              (x%2 = 0 ∧ x < 2^(k-1+fastValTwo B-fastValTwo A)) then true
          else
            let a := A*x
            let b := B*(x+1)
            let g := a.gcd b
            stairSearch (r+1) (x+1) (a/g) (b/g) (P*x)

/-- Every genuine factor set follows at least one branch of the search. -/
theorem stairSearch_sound (k : ℕ) {X : Finset ℕ} {lo A B P : ℕ} (s : StateOK X lo A B P)
    (hk : X.card = k) : stairSearch k lo A B P = true → False := by
  classical
  induction k using Nat.strong_induction_on generalizing X lo A B P with
  | h k ih =>
    cases k with
    | zero =>
      have hX := Finset.card_eq_zero.mp hk
      subst X
      have h := s.eqn
      simp only [Finset.prod_empty, one_mul, mul_one] at h
      simp [stairSearch, h]
    | succ m =>
      cases m with
      | zero =>
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hk
        have h := terminal_false (s.low x (Finset.mem_singleton_self _))
          (by simpa using s.fresh) (by simpa using s.eqn) s.positiveB
        simp [stairSearch, h]
      | succ r =>
        let k := r+2
        have hpos (y) (hy : y ∈ X) : 0 < y := by have := (s.pp y hy).two_le; omega
        have hne : X.Nonempty := Finset.card_pos.mp (by omega)
        let x := X.min' hne
        have hx : x ∈ X := X.min'_mem hne
        have hmin : ∀ y ∈ X, x ≤ y := fun y hy => X.min'_le _ hy
        have hstrict := residual_strict X A B x s.positiveB s.eqn hpos hx (by omega)
        have hAB : B < A := by
          by_contra! h
          have hh := Nat.mul_le_mul_right x h
          nlinarith
        have hBp : B ∣ ∏ y ∈ X, y := s.reduced.symm.dvd_of_dvd_mul_left
          (s.eqn ▸ dvd_mul_left _ _)
        have hcB := Nat.Coprime.of_dvd_left hBp s.fresh
        have hc : B.gcd P = 1 := hcB
        have hb := staircase_bound s s.low
        rw [hk] at hb
        have hd := strongBasesLength_le s
        rw [hk] at hd
        have hl : max lo (B/(A-B)+1) ≤ x := by
          apply max_le (s.low x hx)
          apply Nat.succ_le_of_lt
          apply (Nat.div_lt_iff_lt_mul (by omega : 0 < A-B)).2
          rw [Nat.mul_sub]
          have h' : B+x*B < x*A := by nlinarith
          omega
        have hqfalse : ¬ (A ≤ B ∨ B.gcd P ≠ 1 ∨ B*(lo+k) < A*lo) := by
          exact not_or.mpr ⟨not_le.mpr hAB, not_or.mpr ⟨not_not.mpr hc, not_lt.mpr hb⟩⟩
        intro h
        have hflo : fastFloor k A B lo = true := by
          rw [fastFloor_eq, ← (show X.card = k from hk)]
          exact possibleFloor_of_le s s.low
        have hnoguard : ¬ ((strongBases k A B).length > k ∨ fastFloor k A B lo = false) := by
          simp only [hflo, Bool.true_eq_false, or_false]; exact not_lt_of_ge hd
        rw [stairSearch, if_neg hqfalse, if_neg hnoguard] at h
        have hu := le_stairUpper (l := max lo (B/(A-B)+1)) s hAB hmin
        rw [hk] at hu
        have hmem := mem_stairCandidates s hx hl hu hk
        have hnext := List.all_eq_true.mp h x hmem
        have hxP : Nat.gcd x P = 1 := Nat.Coprime.of_dvd_left
          (Finset.dvd_prod_of_mem (fun y : ℕ => y) hx) s.fresh
        have hpp := primePower_true (s.pp x hx)
        have hguard : ¬ (x < max lo (B/(A-B)+1) ∨ stairUpper k A B (max lo (B/(A-B)+1)) < x ∨
            x.gcd P ≠ 1 ∨ fastPrimePower x = false ∨
            (x%2 = 0 ∧ x < 2^(k-1+fastValTwo B-fastValTwo A))) := by
          have he : x%2=0 → 2^(k-1+fastValTwo B-fastValTwo A) ≤ x := fun hEven => by
            rw [← (show X.card = k from hk)]; exact evenComponentFloor s hx hEven
          simp [not_lt_of_ge hl, hxP, fastPrimePower_eq, hpp]
          exact ⟨hu, he⟩
        rw [if_neg hguard] at hnext
        exact ih (r+1) (by omega) (erase_state s hx hmin) (by
          rw [Finset.card_erase_of_mem hx, hk]; omega) hnext

abbrev Node := ℕ × ℕ × ℕ × ℕ

def nextNode (A B P x : ℕ) : Node :=
  let a := A*x
  let b := B*(x+1)
  let g := a.gcd b
  (x+1, a/g, b/g, P*x)

def Covers (xs : List ℕ) (pred : ℕ → Bool) (i j : ℕ) : Prop :=
  ∀ n, i ≤ n → n < j → ∀ x, xs[n]? = some x → pred x = true

theorem combinePages {xs : List ℕ} {pred : ℕ → Bool} {i m j : ℕ}
    (left : Covers xs pred i m) (right : Covers xs pred m j) : Covers xs pred i j := by
  intro n hn hj x hx
  by_cases h : n < m
  · exact left n hn h x hx
  · exact right n (by omega) hj x hx

theorem checkedPage {xs : List ℕ} {pred check : ℕ → Bool} {i j : ℕ}
    (map : ∀ x, check x = true → pred x = true)
    (calcOK : (((xs.drop i).take (j-i)).all check) = true) : Covers xs pred i j := by
  intro n hn hj x hx
  apply map
  apply (List.all_eq_true.mp calcOK) x
  apply List.mem_iff_getElem?.mpr
  refine ⟨n-i, ?_⟩
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
    show i+(n-i) = n by omega, hx]

def stairNodePass (k : ℕ) (v : Node) : Prop := stairSearch k v.1 v.2.1 v.2.2.1 v.2.2.2 = true

/-- One value for the next component. A cached node may be used if a separate
theorem certifies its entire subtree. -/
def stairPoint (r l u A B P : ℕ) (holes : List Node) (x : ℕ) : Bool :=
  if x < l ∨ u < x ∨ x.gcd P ≠ 1 ∨ fastPrimePower x = false ∨
      (x%2 = 0 ∧ x < 2^(r+2-1+fastValTwo B-fastValTwo A)) then true
  else
    let v := nextNode A B P x
    if v ∈ holes then true else stairSearch (r+1) v.1 v.2.1 v.2.2.1 v.2.2.2

theorem stairRestorePoint {r l u A B P x : ℕ} {holes : List Node}
    (hs : ∀ y ∈ holes, stairNodePass (r+1) y) (h : stairPoint r l u A B P holes x = true) :
    stairPoint r l u A B P [] x = true := by
  unfold stairPoint at *
  dsimp only at *
  split <;> rename_i hcond
  · rfl
  · rw [if_neg hcond] at h
    simp only [List.not_mem_nil, if_false]
    split at h <;> rename_i hv
    · exact hs _ hv
    · exact h

theorem stairSealPages {r lo A B P l u j : ℕ}
    (hl : l = max lo (B/(A-B)+1)) (hu : u = stairUpper (r+2) A B l)
    (endPos : (stairCandidates (r+2) A B l u P).length ≤ j)
    (pages : Covers (stairCandidates (r+2) A B l u P) (stairPoint r l u A B P []) 0 j) :
    stairSearch (r+2) lo A B P = true := by
  subst l u
  rw [stairSearch]
  dsimp only
  split
  · rfl
  split
  · rfl
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  have hb := (List.getElem?_eq_some_iff.mp hi).choose
  have h := pages i (by omega) (by omega) x hi
  simpa only [stairPoint, List.not_mem_nil, if_false, nextNode] using h

private theorem flatDropBlocks {α β : Type*} (rows : List α) (f : α → List β)
    (m : ℕ) (uniform : ∀ a, (f a).length = m) (q : ℕ) :
    (rows.flatMap f).drop (m*q) = (rows.drop q).flatMap f := by
  induction q generalizing rows with
  | zero => simp
  | succ q ih =>
    cases rows with
    | nil => simp
    | cons a as =>
      simp only [List.flatMap_cons, List.drop_succ_cons, Nat.mul_succ]
      rw [List.drop_append, uniform]
      simp [ih, uniform]

/-- Start directly at the first block containing the requested wheel index. -/
private def wheelPage (W l u A P i j : ℕ) : List ℕ :=
  let rs := (List.range W).filter fun r => r.gcd W == 1 && decide ((r+1).gcd (W.gcd P) ∣ A)
  let pre := W.primeFactorsList.flatMap fun p => powersTo p u
  let skip := (i-pre.length)/rs.length
  let rows := List.range' (l/W+skip) (u/W+1-l/W-skip)
  ((pre.drop i) ++
    (rows.flatMap fun b => rs.map fun r => r + W*b).drop ((i-pre.length)%rs.length)).take (j-i)

private theorem wheelPage_eq (W l u A P i j : ℕ) :
    wheelPage W l u A P i j = ((wheelCandidates W l u A P).drop i).take (j-i) := by
  let rs := (List.range W).filter fun r => r.gcd W == 1 && decide ((r+1).gcd (W.gcd P) ∣ A)
  let pre := W.primeFactorsList.flatMap fun p => powersTo p u
  let rows := List.range' (l/W) (u/W+1-l/W)
  let f := fun b : ℕ => rs.map fun r => r + W*b
  let q := i-pre.length
  have h := flatDropBlocks rows f rs.length (by simp [f]) (q/rs.length)
  have h' := congrArg (List.drop (q%rs.length)) h
  rw [List.drop_drop, Nat.div_add_mod] at h'
  dsimp only [rows] at h'
  rw [List.drop_range', Nat.mul_one] at h'
  change ((pre.drop i) ++ _).take _ = ((pre ++ rows.flatMap f).drop i).take _
  rw [List.drop_append, h']

def stairPageValues (k A B l u P i j : ℕ) : List ℕ :=
  let n := (strongBases k A B).length
  if n = k ∨ n+1 = k then ((stairCandidates k A B l u P).drop i).take (j-i)
  else if u-l < 300 then List.range' (l+i) (min (j-i) (u+1-l-i))
  else wheelPage 30 l u A P i j

private theorem stairPageValues_eq (k A B l u P i j : ℕ) :
    stairPageValues k A B l u P i j = ((stairCandidates k A B l u P).drop i).take (j-i) := by
  unfold stairPageValues
  dsimp only
  split
  · rfl
  · rename_i hn
    rw [not_or] at hn
    simp only [stairCandidates, if_neg hn.1, if_neg hn.2]
    split
    · rw [List.drop_range', Nat.mul_one]
      by_cases h : j-i ≤ u+1-l-i
      · rw [min_eq_left h, List.take_range'_of_length_ge h]
      · have h' : u+1-l-i ≤ j-i := by omega
        rw [min_eq_right h', List.take_range'_of_length_le h']
    · exact wheelPage_eq ..

def stairPageCert (r l u A B P i j : ℕ) (holes : List Node) : Bool :=
  (stairPageValues (r+2) A B l u P i j).all (stairPoint r l u A B P holes)

theorem stairCertPage {r l u A B P i j : ℕ} {holes : List Node}
    (hs : ∀ v ∈ holes, stairNodePass (r+1) v)
    (h : stairPageCert r l u A B P i j holes = true) :
    Covers (stairCandidates (r+2) A B l u P) (stairPoint r l u A B P []) i j := by
  apply checkedPage (check := stairPoint r l u A B P holes)
  · exact fun _ hx => stairRestorePoint hs hx
  · simpa only [stairPageCert, stairPageValues_eq] using h

namespace ComponentBalance

-- The unitary divisor product formula below is from @adammcarter, Erdos1052.erdos_1052.R1.
-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end ComponentBalance

/-- The distinct full prime powers in a unitary perfect number give the
initial coprime component set in the search, and their product recovers n. -/
theorem initial_components {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∃ X : Finset ℕ, X.card = n.primeFactors.card ∧
      (∏ x ∈ X, x) = n ∧ StateOK X 2 2 1 1 := by
  classical
  let comp (p : ℕ) := p ^ n.factorization p
  have prime {p : ℕ} (hp : p ∈ n.primeFactors) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have pp {p : ℕ} (hp : p ∈ n.primeFactors) : IsPrimePow (comp p) :=
    (prime hp).isPrimePow.pow ((prime hp).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hp)).ne'
  have cp {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
      Nat.Coprime (comp p) (comp q) :=
    ((Nat.coprime_primes (prime hp) (prime hq)).mpr hne).pow _ _
  have inj : Set.InjOn comp (n.primeFactors : Set ℕ) := by
    intro p hp q hq he
    by_contra hne
    have hc := cp hp hq hne
    rw [← he] at hc
    exact (pp hp).ne_one (by simpa [Nat.Coprime] using hc)
  let X := n.primeFactors.image comp
  have prodX : (∏ x ∈ X, x) = n := by
    change (∏ x ∈ n.primeFactors.image comp, x) = n
    rw [Finset.prod_image inj]
    exact ComponentBalance.prod_primeFactors_pow_self hn.2.ne'
  have primes (x : ℕ) (hx : x ∈ X) : IsPrimePow x := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact pp hp
  refine ⟨X, Finset.card_image_of_injOn inj, prodX, primes, ?_, fun x hx => (primes x hx).two_le,
    ?_, by decide, by decide, by decide, Nat.coprime_one_right _⟩
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact cp hp hq (fun he => hxy (congrArg comp he))
  · rw [Nat.mul_one, prodX]
    change (∏ x ∈ n.primeFactors.image comp, (x+1)) = 2*n
    rw [Finset.prod_image inj]
    simpa only [comp, Nat.add_comm 1] using ComponentBalance.prod_eq_two_mul hn

theorem initial_state {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∃ X : Finset ℕ, X.card = n.primeFactors.card ∧ StateOK X 2 2 1 1 := by
  obtain ⟨X, hcard, _, hstate⟩ := initial_components hn
  exact ⟨X, hcard, hstate⟩

end UnitarySearch

namespace UnitarySearch

/-- A checked search calculation, elaborated before the next group of pages. -/
private structure Certificate (p : Prop) : Type where
  checked : p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_44_46655_45056_139965_p0 : Certificate (Covers (stairCandidates 5 46655 45056 44 115 139965) (stairPoint 3 44 115 46655 45056 139965 []) 0 26) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_44_46655_45056_139965_p26 : Certificate (Covers (stairCandidates 5 46655 45056 44 115 139965) (stairPoint 3 44 115 46655 45056 139965 []) 26 72) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_44_46655_45056_139965 : Certificate (stairSearch 5 44 46655 45056 139965 = true) := ⟨by
  apply stairSealPages (l := 44) (u := 115) (j := 72)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_5_44_46655_45056_139965_p0.checked sc_5_44_46655_45056_139965_p26.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_40145_38912_120435_p0 : Certificate (Covers (stairCandidates 5 40145 38912 38 112 120435) (stairPoint 3 38 112 40145 38912 120435 []) 0 23) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_40145_38912_120435_p23 : Certificate (Covers (stairCandidates 5 40145 38912 38 112 120435) (stairPoint 3 38 112 40145 38912 120435 []) 23 35) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_40145_38912_120435_p35 : Certificate (Covers (stairCandidates 5 40145 38912 38 112 120435) (stairPoint 3 38 112 40145 38912 120435 []) 35 75) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_40145_38912_120435 : Certificate (stairSearch 5 38 40145 38912 120435 = true) := ⟨by
  apply stairSealPages (l := 38) (u := 112) (j := 75)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_5_38_40145_38912_120435_p0.checked (combinePages sc_5_38_40145_38912_120435_p23.checked sc_5_38_40145_38912_120435_p35.checked))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_32_1085_1024_3255_p0 : Certificate (Covers (stairCandidates 6 1085 1024 32 86 3255) (stairPoint 4 32 86 1085 1024 3255 []) 0 55) := ⟨by
  apply stairCertPage (holes := [(38, 40145, 38912, 120435), (44, 46655, 45056, 139965)])
  · exact (List.forall_mem_cons.mpr ⟨sc_5_38_40145_38912_120435.checked, (List.forall_mem_cons.mpr ⟨sc_5_44_46655_45056_139965.checked, (by simp)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_32_1085_1024_3255 : Certificate (stairSearch 6 32 1085 1024 3255 = true) := ⟨by
  apply stairSealPages (l := 32) (u := 86) (j := 55)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_6_32_1085_1024_3255_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_104_26677_26624_7602945_p0 : Certificate (Covers (stairCandidates 4 26677 26624 503 1443 7602945) (stairPoint 2 503 1443 26677 26624 7602945 []) 0 107) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_104_26677_26624_7602945_p107 : Certificate (Covers (stairCandidates 4 26677 26624 503 1443 7602945) (stairPoint 2 503 1443 26677 26624 7602945 []) 107 122) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_104_26677_26624_7602945 : Certificate (stairSearch 4 104 26677 26624 7602945 = true) := ⟨by
  apply stairSealPages (l := 503) (u := 1443) (j := 122)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_104_26677_26624_7602945_p0.checked sc_4_104_26677_26624_7602945_p107.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_164_42217_41984_12031845_p0 : Certificate (Covers (stairCandidates 4 42217 41984 181 416 12031845) (stairPoint 2 181 416 42217 41984 12031845 []) 0 236) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_164_42217_41984_12031845 : Certificate (stairSearch 4 164 42217 41984 12031845 = true) := ⟨by
  apply stairSealPages (l := 181) (u := 416) (j := 236)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_4_164_42217_41984_12031845_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_158_40663_40448_11588955_p0 : Certificate (Covers (stairCandidates 4 40663 40448 189 434 11588955) (stairPoint 2 189 434 40663 40448 11588955 []) 0 246) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_158_40663_40448_11588955 : Certificate (stairSearch 4 158 40663 40448 11588955 = true) := ⟨by
  apply stairSealPages (l := 189) (u := 434) (j := 246)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_4_158_40663_40448_11588955_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_259_256_73815_p0 : Certificate (Covers (stairCandidates 5 259 256 86 361 73815) (stairPoint 3 86 361 259 256 73815 []) 0 41) := ⟨by
  apply stairCertPage (holes := [(104, 26677, 26624, 7602945)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_104_26677_26624_7602945.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_259_256_73815_p41 : Certificate (Covers (stairCandidates 5 259 256 86 361 73815) (stairPoint 3 86 361 259 256 73815 []) 41 77) := ⟨by
  apply stairCertPage (holes := [(158, 40663, 40448, 11588955)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_158_40663_40448_11588955.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_259_256_73815_p77 : Certificate (Covers (stairCandidates 5 259 256 86 361 73815) (stairPoint 3 86 361 259 256 73815 []) 77 107) := ⟨by
  apply stairCertPage (holes := [(164, 42217, 41984, 12031845)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_164_42217_41984_12031845.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_259_256_73815_p107 : Certificate (Covers (stairCandidates 5 259 256 86 361 73815) (stairPoint 3 86 361 259 256 73815 []) 107 125) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_259_256_73815_p125 : Certificate (Covers (stairCandidates 5 259 256 86 361 73815) (stairPoint 3 86 361 259 256 73815 []) 125 137) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_259_256_73815_p137 : Certificate (Covers (stairCandidates 5 259 256 86 361 73815) (stairPoint 3 86 361 259 256 73815 []) 137 155) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_259_256_73815_p155 : Certificate (Covers (stairCandidates 5 259 256 86 361 73815) (stairPoint 3 86 361 259 256 73815 []) 155 276) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_38_259_256_73815 : Certificate (stairSearch 5 38 259 256 73815 = true) := ⟨by
  apply stairSealPages (l := 86) (u := 361) (j := 276)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages sc_5_38_259_256_73815_p0.checked (combinePages sc_5_38_259_256_73815_p41.checked sc_5_38_259_256_73815_p77.checked)) (combinePages (combinePages sc_5_38_259_256_73815_p107.checked sc_5_38_259_256_73815_p125.checked) (combinePages sc_5_38_259_256_73815_p137.checked sc_5_38_259_256_73815_p155.checked)))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_182_106609_106496_11193945_p0 : Certificate (Covers (stairCandidates 4 106609 106496 943 2355 11193945) (stairPoint 2 943 2355 106609 106496 11193945 []) 0 94) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_182_106609_106496_11193945_p94 : Certificate (Covers (stairCandidates 4 106609 106496 943 2355 11193945) (stairPoint 2 943 2355 106609 106496 11193945 []) 94 169) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_182_106609_106496_11193945 : Certificate (stairSearch 4 182 106609 106496 11193945 = true) := ⟨by
  apply stairSealPages (l := 943) (u := 2355) (j := 169)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_182_106609_106496_11193945_p0.checked sc_4_182_106609_106496_11193945_p94.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_434_8227_8192_26778885_p0 : Certificate (Covers (stairCandidates 4 8227 8192 434 715 26778885) (stairPoint 2 434 715 8227 8192 26778885 []) 0 173) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_434_8227_8192_26778885_p173 : Certificate (Covers (stairCandidates 4 8227 8192 434 715 26778885) (stairPoint 2 434 715 8227 8192 26778885 []) 173 282) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_434_8227_8192_26778885 : Certificate (stairSearch 4 434 8227 8192 26778885 = true) := ⟨by
  apply stairSealPages (l := 434) (u := 715) (j := 282)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_434_8227_8192_26778885_p0.checked sc_4_434_8227_8192_26778885_p173.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_158_647311_647168_9709665_p0 : Certificate (Covers (stairCandidates 4 647311 647168 4526 10464 9709665) (stairPoint 2 4526 10464 647311 647168 9709665 []) 0 103) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_158_647311_647168_9709665_p103 : Certificate (Covers (stairCandidates 4 647311 647168 4526 10464 9709665) (stairPoint 2 4526 10464 647311 647168 9709665 []) 103 184) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_158_647311_647168_9709665_p184 : Certificate (Covers (stairCandidates 4 647311 647168 4526 10464 9709665) (stairPoint 2 4526 10464 647311 647168 9709665 []) 184 340) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_158_647311_647168_9709665_p340 : Certificate (Covers (stairCandidates 4 647311 647168 4526 10464 9709665) (stairPoint 2 4526 10464 647311 647168 9709665 []) 340 571) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_158_647311_647168_9709665_p571 : Certificate (Covers (stairCandidates 4 647311 647168 4526 10464 9709665) (stairPoint 2 4526 10464 647311 647168 9709665 []) 571 626) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_158_647311_647168_9709665 : Certificate (stairSearch 4 158 647311 647168 9709665 = true) := ⟨by
  apply stairSealPages (l := 4526) (u := 10464) (j := 626)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages sc_4_158_647311_647168_9709665_p0.checked sc_4_158_647311_647168_9709665_p103.checked) (combinePages sc_4_158_647311_647168_9709665_p184.checked (combinePages sc_4_158_647311_647168_9709665_p340.checked sc_4_158_647311_647168_9709665_p571.checked)))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_332_1364713_1359872_20470695_p0 : Certificate (Covers (stairCandidates 4 1364713 1359872 332 628 20470695) (stairPoint 2 332 628 1364713 1359872 20470695 []) 0 275) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_332_1364713_1359872_20470695_p275 : Certificate (Covers (stairCandidates 4 1364713 1359872 332 628 20470695) (stairPoint 2 332 628 1364713 1359872 20470695 []) 275 297) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_332_1364713_1359872_20470695 : Certificate (stairSearch 4 332 1364713 1359872 20470695 = true) := ⟨by
  apply stairSealPages (l := 332) (u := 628) (j := 297)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_332_1364713_1359872_20470695_p0.checked sc_4_332_1364713_1359872_20470695_p275.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_164_672049_671744_10080735_p0 : Certificate (Covers (stairCandidates 4 672049 671744 2203 4679 10080735) (stairPoint 2 2203 4679 672049 671744 10080735 []) 0 167) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_164_672049_671744_10080735_p167 : Certificate (Covers (stairCandidates 4 672049 671744 2203 4679 10080735) (stairPoint 2 2203 4679 672049 671744 10080735 []) 167 276) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_164_672049_671744_10080735 : Certificate (stairSearch 4 164 672049 671744 10080735 = true) := ⟨by
  apply stairSealPages (l := 2203) (u := 4679) (j := 276)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_164_672049_671744_10080735_p0.checked sc_4_164_672049_671744_10080735_p167.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_3_608_4196191_4194304_8371401045_p0 : Certificate (Covers (stairCandidates 3 4196191 4194304 2223 4722 8371401045) (stairPoint 1 2223 4722 4196191 4194304 8371401045 []) 0 221) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_3_608_4196191_4194304_8371401045_p221 : Certificate (Covers (stairCandidates 3 4196191 4194304 2223 4722 8371401045) (stairPoint 1 2223 4722 4196191 4194304 8371401045 []) 221 279) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_3_608_4196191_4194304_8371401045 : Certificate (stairSearch 3 608 4196191 4194304 8371401045 = true) := ⟨by
  apply stairSealPages (l := 2223) (u := 4722) (j := 279)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_3_608_4196191_4194304_8371401045_p0.checked sc_3_608_4196191_4194304_8371401045_p221.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_224_131347_131072_13791435_p0 : Certificate (Covers (stairCandidates 4 131347 131072 477 1458 13791435) (stairPoint 2 477 1458 131347 131072 13791435 []) 0 77) := ⟨by
  apply stairCertPage (holes := [(608, 4196191, 4194304, 8371401045)])
  · exact (List.forall_mem_cons.mpr ⟨sc_3_608_4196191_4194304_8371401045.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_224_131347_131072_13791435_p77 : Certificate (Covers (stairCandidates 4 131347 131072 477 1458 13791435) (stairPoint 2 477 1458 131347 131072 13791435 []) 77 125) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_224_131347_131072_13791435 : Certificate (stairSearch 4 224 131347 131072 13791435 = true) := ⟨by
  apply stairSealPages (l := 477) (u := 1458) (j := 125)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_224_131347_131072_13791435_p0.checked sc_4_224_131347_131072_13791435_p77.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_242_993643_991232_14904645_p0 : Certificate (Covers (stairCandidates 4 993643 991232 412 1258 14904645) (stairPoint 2 412 1258 993643 991232 14904645 []) 0 83) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_242_993643_991232_14904645_p83 : Certificate (Covers (stairCandidates 4 993643 991232 412 1258 14904645) (stairPoint 2 412 1258 993643 991232 14904645 []) 83 110) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_242_993643_991232_14904645 : Certificate (stairSearch 4 242 993643 991232 14904645 = true) := ⟨by
  apply stairSealPages (l := 412) (u := 1258) (j := 110)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_242_993643_991232_14904645_p0.checked sc_4_242_993643_991232_14904645_p83.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_32_4123_4096_61845_p0 : Certificate (Covers (stairCandidates 5 4123 4096 152 644 61845) (stairPoint 3 152 644 4123 4096 61845 []) 0 27) := ⟨by
  apply stairCertPage (holes := [(158, 647311, 647168, 9709665), (164, 672049, 671744, 10080735), (182, 106609, 106496, 11193945)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_158_647311_647168_9709665.checked, (List.forall_mem_cons.mpr ⟨sc_4_164_672049_671744_10080735.checked, (List.forall_mem_cons.mpr ⟨sc_4_182_106609_106496_11193945.checked, (by simp)⟩)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_32_4123_4096_61845_p27 : Certificate (Covers (stairCandidates 5 4123 4096 152 644 61845) (stairPoint 3 152 644 4123 4096 61845 []) 27 33) := ⟨by
  apply stairCertPage (holes := [(224, 131347, 131072, 13791435), (242, 993643, 991232, 14904645)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_224_131347_131072_13791435.checked, (List.forall_mem_cons.mpr ⟨sc_4_242_993643_991232_14904645.checked, (by simp)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_32_4123_4096_61845_p33 : Certificate (Covers (stairCandidates 5 4123 4096 152 644 61845) (stairPoint 3 152 644 4123 4096 61845 []) 33 34) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_32_4123_4096_61845_p34 : Certificate (Covers (stairCandidates 5 4123 4096 152 644 61845) (stairPoint 3 152 644 4123 4096 61845 []) 34 37) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_32_4123_4096_61845_p37 : Certificate (Covers (stairCandidates 5 4123 4096 152 644 61845) (stairPoint 3 152 644 4123 4096 61845 []) 37 40) := ⟨by
  apply stairCertPage (holes := [(332, 1364713, 1359872, 20470695)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_332_1364713_1359872_20470695.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_32_4123_4096_61845_p40 : Certificate (Covers (stairCandidates 5 4123 4096 152 644 61845) (stairPoint 3 152 644 4123 4096 61845 []) 40 43) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_32_4123_4096_61845_p43 : Certificate (Covers (stairCandidates 5 4123 4096 152 644 61845) (stairPoint 3 152 644 4123 4096 61845 []) 43 46) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_32_4123_4096_61845_p46 : Certificate (Covers (stairCandidates 5 4123 4096 152 644 61845) (stairPoint 3 152 644 4123 4096 61845 []) 46 53) := ⟨by
  apply stairCertPage (holes := [(434, 8227, 8192, 26778885)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_434_8227_8192_26778885.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_32_4123_4096_61845_p53 : Certificate (Covers (stairCandidates 5 4123 4096 152 644 61845) (stairPoint 3 152 644 4123 4096 61845 []) 53 72) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_32_4123_4096_61845 : Certificate (stairSearch 5 32 4123 4096 61845 = true) := ⟨by
  apply stairSealPages (l := 152) (u := 644) (j := 72)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages (combinePages sc_5_32_4123_4096_61845_p0.checked sc_5_32_4123_4096_61845_p27.checked) (combinePages sc_5_32_4123_4096_61845_p33.checked sc_5_32_4123_4096_61845_p34.checked)) (combinePages (combinePages sc_5_32_4123_4096_61845_p37.checked sc_5_32_4123_4096_61845_p40.checked) (combinePages sc_5_32_4123_4096_61845_p43.checked (combinePages sc_5_32_4123_4096_61845_p46.checked sc_5_32_4123_4096_61845_p53.checked))))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_62_8113_7936_121695_p0 : Certificate (Covers (stairCandidates 5 8113 7936 62 152 121695) (stairPoint 3 62 152 8113 7936 121695 []) 0 74) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_62_8113_7936_121695_p74 : Certificate (Covers (stairCandidates 5 8113 7936 62 152 121695) (stairPoint 3 62 152 8113 7936 121695 []) 74 91) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_62_8113_7936_121695 : Certificate (stairSearch 5 62 8113 7936 121695 = true) := ⟨by
  apply stairSealPages (l := 62) (u := 152) (j := 91)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_5_62_8113_7936_121695_p0.checked sc_5_62_8113_7936_121695_p74.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_44_5719_5632_85785_p0 : Certificate (Covers (stairCandidates 5 5719 5632 65 209 85785) (stairPoint 3 65 209 5719 5632 85785 []) 0 56) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_44_5719_5632_85785_p56 : Certificate (Covers (stairCandidates 5 5719 5632 65 209 85785) (stairPoint 3 65 209 5719 5632 85785 []) 56 62) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_44_5719_5632_85785_p62 : Certificate (Covers (stairCandidates 5 5719 5632 65 209 85785) (stairPoint 3 65 209 5719 5632 85785 []) 62 86) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_44_5719_5632_85785_p86 : Certificate (Covers (stairCandidates 5 5719 5632 65 209 85785) (stairPoint 3 65 209 5719 5632 85785 []) 86 145) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_44_5719_5632_85785 : Certificate (stairSearch 5 44 5719 5632 85785 = true) := ⟨by
  apply stairSealPages (l := 65) (u := 209) (j := 145)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages sc_5_44_5719_5632_85785_p0.checked sc_5_44_5719_5632_85785_p56.checked) (combinePages sc_5_44_5719_5632_85785_p62.checked sc_5_44_5719_5632_85785_p86.checked))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_20_133_128_1995_p0 : Certificate (Covers (stairCandidates 6 133 128 26 137 1995) (stairPoint 4 26 137 133 128 1995 []) 0 47) := ⟨by
  apply stairCertPage (holes := [(32, 4123, 4096, 61845), (38, 259, 256, 73815), (44, 5719, 5632, 85785), (62, 8113, 7936, 121695)])
  · exact (List.forall_mem_cons.mpr ⟨sc_5_32_4123_4096_61845.checked, (List.forall_mem_cons.mpr ⟨sc_5_38_259_256_73815.checked, (List.forall_mem_cons.mpr ⟨sc_5_44_5719_5632_85785.checked, (List.forall_mem_cons.mpr ⟨sc_5_62_8113_7936_121695.checked, (by simp)⟩)⟩)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_20_133_128_1995_p47 : Certificate (Covers (stairCandidates 6 133 128 26 137 1995) (stairPoint 4 26 137 133 128 1995 []) 47 112) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_20_133_128_1995 : Certificate (stairSearch 6 20 133 128 1995 = true) := ⟨by
  apply stairSealPages (l := 26) (u := 137) (j := 112)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_6_20_133_128_1995_p0.checked sc_6_20_133_128_1995_p47.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_242_341497_340736_35857185_p0 : Certificate (Covers (stairCandidates 4 341497 340736 448 1370 35857185) (stairPoint 2 448 1370 341497 340736 35857185 []) 0 70) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_242_341497_340736_35857185_p70 : Certificate (Covers (stairCandidates 4 341497 340736 448 1370 35857185) (stairPoint 2 448 1370 341497 340736 35857185 []) 70 119) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_242_341497_340736_35857185 : Certificate (stairSearch 4 242 341497 340736 35857185 = true) := ⟨by
  apply stairSealPages (l := 448) (u := 1370) (j := 119)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_242_341497_340736_35857185_p0.checked sc_4_242_341497_340736_35857185_p70.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_110_1417_1408_148785_p0 : Certificate (Covers (stairCandidates 5 1417 1408 157 586 148785) (stairPoint 3 157 586 1417 1408 148785 []) 0 26) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_110_1417_1408_148785_p26 : Certificate (Covers (stairCandidates 5 1417 1408 157 586 148785) (stairPoint 3 157 586 1417 1408 148785 []) 26 65) := ⟨by
  apply stairCertPage (holes := [(242, 341497, 340736, 35857185)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_242_341497_340736_35857185.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_110_1417_1408_148785 : Certificate (stairSearch 5 110 1417 1408 148785 = true) := ⟨by
  apply stairSealPages (l := 157) (u := 586) (j := 65)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_5_110_1417_1408_148785_p0.checked sc_5_110_1417_1408_148785_p26.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_152_9815_9728_206115_p0 : Certificate (Covers (stairCandidates 5 9815 9728 152 380 206115) (stairPoint 3 152 380 9815 9728 206115 []) 0 125) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_152_9815_9728_206115_p125 : Certificate (Covers (stairCandidates 5 9815 9728 152 380 206115) (stairPoint 3 152 380 9815 9728 206115 []) 125 229) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_152_9815_9728_206115 : Certificate (stairSearch 5 152 9815 9728 206115 = true) := ⟨by
  apply stairSealPages (l := 152) (u := 380) (j := 229)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_5_152_9815_9728_206115_p0.checked sc_5_152_9815_9728_206115_p125.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_158_10205_10112_214305_p0 : Certificate (Covers (stairCandidates 5 10205 10112 158 374 214305) (stairPoint 3 158 374 10205 10112 214305 []) 0 155) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_158_10205_10112_214305_p155 : Certificate (Covers (stairCandidates 5 10205 10112 158 374 214305) (stairPoint 3 158 374 10205 10112 214305 []) 155 217) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_158_10205_10112_214305 : Certificate (stairSearch 5 158 10205 10112 214305 = true) := ⟨by
  apply stairSealPages (l := 158) (u := 374) (j := 217)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_5_158_10205_10112_214305_p0.checked sc_5_158_10205_10112_214305_p155.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2144_139295_139264_195988065_p0 : Certificate (Covers (stairCandidates 4 139295 139264 4493 10387 195988065) (stairPoint 2 4493 10387 139295 139264 195988065 []) 0 113) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2144_139295_139264_195988065_p113 : Certificate (Covers (stairCandidates 4 139295 139264 4493 10387 195988065) (stairPoint 2 4493 10387 139295 139264 195988065 []) 113 269) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2144_139295_139264_195988065_p269 : Certificate (Covers (stairCandidates 4 139295 139264 4493 10387 195988065) (stairPoint 2 4493 10387 139295 139264 195988065 []) 269 501) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2144_139295_139264_195988065_p501 : Certificate (Covers (stairCandidates 4 139295 139264 4493 10387 195988065) (stairPoint 2 4493 10387 139295 139264 195988065 []) 501 731) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2144_139295_139264_195988065_p731 : Certificate (Covers (stairCandidates 4 139295 139264 4493 10387 195988065) (stairPoint 2 4493 10387 139295 139264 195988065 []) 731 821) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2144_139295_139264_195988065 : Certificate (stairSearch 4 2144 139295 139264 195988065 = true) := ⟨by
  apply stairSealPages (l := 4493) (u := 10387) (j := 821)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages sc_4_2144_139295_139264_195988065_p0.checked sc_4_2144_139295_139264_195988065_p113.checked) (combinePages sc_4_2144_139295_139264_195988065_p269.checked (combinePages sc_4_2144_139295_139264_195988065_p501.checked sc_4_2144_139295_139264_195988065_p731.checked)))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2210_148003_147968_202024095_p0 : Certificate (Covers (stairCandidates 4 148003 147968 4228 12946 202024095) (stairPoint 2 4228 12946 148003 147968 202024095 []) 0 104) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2210_148003_147968_202024095_p104 : Certificate (Covers (stairCandidates 4 148003 147968 4228 12946 202024095) (stairPoint 2 4228 12946 148003 147968 202024095 []) 104 201) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2210_148003_147968_202024095_p201 : Certificate (Covers (stairCandidates 4 148003 147968 4228 12946 202024095) (stairPoint 2 4228 12946 148003 147968 202024095 []) 201 287) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2210_148003_147968_202024095_p287 : Certificate (Covers (stairCandidates 4 148003 147968 4228 12946 202024095) (stairPoint 2 4228 12946 148003 147968 202024095 []) 287 407) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2210_148003_147968_202024095_p407 : Certificate (Covers (stairCandidates 4 148003 147968 4228 12946 202024095) (stairPoint 2 4228 12946 148003 147968 202024095 []) 407 620) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2210_148003_147968_202024095_p620 : Certificate (Covers (stairCandidates 4 148003 147968 4228 12946 202024095) (stairPoint 2 4228 12946 148003 147968 202024095 []) 620 868) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2210_148003_147968_202024095_p868 : Certificate (Covers (stairCandidates 4 148003 147968 4228 12946 202024095) (stairPoint 2 4228 12946 148003 147968 202024095 []) 868 905) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2210_148003_147968_202024095 : Certificate (stairSearch 4 2210 148003 147968 202024095 = true) := ⟨by
  apply stairSealPages (l := 4228) (u := 12946) (j := 905)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages sc_4_2210_148003_147968_202024095_p0.checked (combinePages sc_4_2210_148003_147968_202024095_p104.checked sc_4_2210_148003_147968_202024095_p201.checked)) (combinePages (combinePages sc_4_2210_148003_147968_202024095_p287.checked sc_4_2210_148003_147968_202024095_p407.checked) (combinePages sc_4_2210_148003_147968_202024095_p620.checked sc_4_2210_148003_147968_202024095_p868.checked)))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2720_2368249_2367488_248666145_p0 : Certificate (Covers (stairCandidates 4 2368249 2367488 3112 7193 248666145) (stairPoint 2 3112 7193 2368249 2367488 248666145 []) 0 92) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2720_2368249_2367488_248666145_p92 : Certificate (Covers (stairCandidates 4 2368249 2367488 3112 7193 248666145) (stairPoint 2 3112 7193 2368249 2367488 248666145 []) 92 176) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2720_2368249_2367488_248666145_p176 : Certificate (Covers (stairCandidates 4 2368249 2367488 3112 7193 248666145) (stairPoint 2 3112 7193 2368249 2367488 248666145 []) 176 338) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2720_2368249_2367488_248666145_p338 : Certificate (Covers (stairCandidates 4 2368249 2367488 3112 7193 248666145) (stairPoint 2 3112 7193 2368249 2367488 248666145 []) 338 439) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2720_2368249_2367488_248666145 : Certificate (stairSearch 4 2720 2368249 2367488 248666145 = true) := ⟨by
  apply stairSealPages (l := 3112) (u := 7193) (j := 439)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages sc_4_2720_2368249_2367488_248666145_p0.checked sc_4_2720_2368249_2367488_248666145_p92.checked) (combinePages sc_4_2720_2368249_2367488_248666145_p176.checked sc_4_2720_2368249_2367488_248666145_p338.checked))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p0 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 0 115) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p115 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 115 202) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p202 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 202 299) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p299 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 299 405) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p405 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 405 513) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p513 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 513 595) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p595 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 595 713) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p713 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 713 837) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p837 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 837 943) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p943 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 943 1056) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p1056 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 1056 1275) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p1275 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 1275 1520) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p1520 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 1520 1773) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p1773 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 1773 2031) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p2031 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 2031 2286) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p2286 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 2286 2543) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155_p2543 : Certificate (Covers (stairCandidates 4 8705 8704 8705 28288 159223155) (stairPoint 2 8705 28288 8705 8704 159223155 []) 2543 2644) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1742_8705_8704_159223155 : Certificate (stairSearch 4 1742 8705 8704 159223155 = true) := ⟨by
  apply stairSealPages (l := 8705) (u := 28288) (j := 2644)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages (combinePages (combinePages sc_4_1742_8705_8704_159223155_p0.checked sc_4_1742_8705_8704_159223155_p115.checked) (combinePages sc_4_1742_8705_8704_159223155_p202.checked sc_4_1742_8705_8704_159223155_p299.checked)) (combinePages (combinePages sc_4_1742_8705_8704_159223155_p405.checked sc_4_1742_8705_8704_159223155_p513.checked) (combinePages sc_4_1742_8705_8704_159223155_p595.checked sc_4_1742_8705_8704_159223155_p713.checked))) (combinePages (combinePages (combinePages sc_4_1742_8705_8704_159223155_p837.checked sc_4_1742_8705_8704_159223155_p943.checked) (combinePages sc_4_1742_8705_8704_159223155_p1056.checked sc_4_1742_8705_8704_159223155_p1275.checked)) (combinePages (combinePages sc_4_1742_8705_8704_159223155_p1520.checked sc_4_1742_8705_8704_159223155_p1773.checked) (combinePages sc_4_1742_8705_8704_159223155_p2031.checked (combinePages sc_4_1742_8705_8704_159223155_p2286.checked sc_4_1742_8705_8704_159223155_p2543.checked)))))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2312_10064405_10061824_211352505_p0 : Certificate (Covers (stairCandidates 4 10064405 10061824 3899 11207 211352505) (stairPoint 2 3899 11207 10064405 10061824 211352505 []) 0 96) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2312_10064405_10061824_211352505_p96 : Certificate (Covers (stairCandidates 4 10064405 10061824 3899 11207 211352505) (stairPoint 2 3899 11207 10064405 10061824 211352505 []) 96 158) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2312_10064405_10061824_211352505_p158 : Certificate (Covers (stairCandidates 4 10064405 10061824 3899 11207 211352505) (stairPoint 2 3899 11207 10064405 10061824 211352505 []) 158 268) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2312_10064405_10061824_211352505_p268 : Certificate (Covers (stairCandidates 4 10064405 10061824 3899 11207 211352505) (stairPoint 2 3899 11207 10064405 10061824 211352505 []) 268 468) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2312_10064405_10061824_211352505_p468 : Certificate (Covers (stairCandidates 4 10064405 10061824 3899 11207 211352505) (stairPoint 2 3899 11207 10064405 10061824 211352505 []) 468 698) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2312_10064405_10061824_211352505_p698 : Certificate (Covers (stairCandidates 4 10064405 10061824 3899 11207 211352505) (stairPoint 2 3899 11207 10064405 10061824 211352505 []) 698 944) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2312_10064405_10061824_211352505_p944 : Certificate (Covers (stairCandidates 4 10064405 10061824 3899 11207 211352505) (stairPoint 2 3899 11207 10064405 10061824 211352505 []) 944 1009) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_2312_10064405_10061824_211352505 : Certificate (stairSearch 4 2312 10064405 10061824 211352505 = true) := ⟨by
  apply stairSealPages (l := 3899) (u := 11207) (j := 1009)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages sc_4_2312_10064405_10061824_211352505_p0.checked (combinePages sc_4_2312_10064405_10061824_211352505_p96.checked sc_4_2312_10064405_10061824_211352505_p158.checked)) (combinePages (combinePages sc_4_2312_10064405_10061824_211352505_p268.checked sc_4_2312_10064405_10061824_211352505_p468.checked) (combinePages sc_4_2312_10064405_10061824_211352505_p698.checked sc_4_2312_10064405_10061824_211352505_p944.checked)))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p0 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 0 141) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p141 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 141 230) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p230 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 230 345) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p345 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 345 552) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p552 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 552 771) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p771 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 771 983) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p983 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 983 1218) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p1218 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 1218 1436) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p1436 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 1436 1694) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p1694 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 1694 1948) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p1948 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 1948 2209) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665_p2209 : Certificate (Covers (stairCandidates 4 557105 557056 11369 28420 152089665) (stairPoint 2 11369 28420 557105 557056 152089665 []) 2209 2312) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1664_557105_557056_152089665 : Certificate (stairSearch 4 1664 557105 557056 152089665 = true) := ⟨by
  apply stairSealPages (l := 11369) (u := 28420) (j := 2312)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages (combinePages sc_4_1664_557105_557056_152089665_p0.checked (combinePages sc_4_1664_557105_557056_152089665_p141.checked sc_4_1664_557105_557056_152089665_p230.checked)) (combinePages sc_4_1664_557105_557056_152089665_p345.checked (combinePages sc_4_1664_557105_557056_152089665_p552.checked sc_4_1664_557105_557056_152089665_p771.checked))) (combinePages (combinePages sc_4_1664_557105_557056_152089665_p983.checked (combinePages sc_4_1664_557105_557056_152089665_p1218.checked sc_4_1664_557105_557056_152089665_p1436.checked)) (combinePages sc_4_1664_557105_557056_152089665_p1694.checked (combinePages sc_4_1664_557105_557056_152089665_p1948.checked sc_4_1664_557105_557056_152089665_p2209.checked))))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p0 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 0 29) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p29 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 29 30) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p30 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 30 39) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p39 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 39 48) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p48 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 48 52) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p52 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 52 59) := ⟨by
  apply stairCertPage (holes := [(1664, 557105, 557056, 152089665)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_1664_557105_557056_152089665.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p59 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 59 68) := ⟨by
  apply stairCertPage (holes := [(1742, 8705, 8704, 159223155)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_1742_8705_8704_159223155.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p68 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 68 79) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p79 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 79 93) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p93 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 93 109) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p109 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 109 126) := ⟨by
  apply stairCertPage (holes := [(2144, 139295, 139264, 195988065)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_2144_139295_139264_195988065.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p126 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 126 147) := ⟨by
  apply stairCertPage (holes := [(2210, 148003, 147968, 202024095), (2312, 10064405, 10061824, 211352505)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_2210_148003_147968_202024095.checked, (List.forall_mem_cons.mpr ⟨sc_4_2312_10064405_10061824_211352505.checked, (by simp)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p147 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 147 154) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p154 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 154 171) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p171 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 171 182) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p182 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 182 199) := ⟨by
  apply stairCertPage (holes := [(2720, 2368249, 2367488, 248666145)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_2720_2368249_2367488_248666145.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p199 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 199 213) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p213 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 213 224) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p224 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 224 258) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p258 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 258 271) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p271 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 271 293) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p293 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 293 308) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p308 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 308 328) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p328 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 328 354) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p354 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 354 381) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p381 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 381 392) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p392 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 392 448) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455_p448 : Certificate (Covers (stairCandidates 5 4355 4352 1451 5439 91455) (stairPoint 3 1451 5439 4355 4352 91455 []) 448 563) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_68_4355_4352_91455 : Certificate (stairSearch 5 68 4355 4352 91455 = true) := ⟨by
  apply stairSealPages (l := 1451) (u := 5439) (j := 563)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages (combinePages (combinePages sc_5_68_4355_4352_91455_p0.checked (combinePages sc_5_68_4355_4352_91455_p29.checked sc_5_68_4355_4352_91455_p30.checked)) (combinePages (combinePages sc_5_68_4355_4352_91455_p39.checked sc_5_68_4355_4352_91455_p48.checked) (combinePages sc_5_68_4355_4352_91455_p52.checked sc_5_68_4355_4352_91455_p59.checked))) (combinePages (combinePages sc_5_68_4355_4352_91455_p68.checked (combinePages sc_5_68_4355_4352_91455_p79.checked sc_5_68_4355_4352_91455_p93.checked)) (combinePages (combinePages sc_5_68_4355_4352_91455_p109.checked sc_5_68_4355_4352_91455_p126.checked) (combinePages sc_5_68_4355_4352_91455_p147.checked sc_5_68_4355_4352_91455_p154.checked)))) (combinePages (combinePages (combinePages sc_5_68_4355_4352_91455_p171.checked (combinePages sc_5_68_4355_4352_91455_p182.checked sc_5_68_4355_4352_91455_p199.checked)) (combinePages (combinePages sc_5_68_4355_4352_91455_p213.checked sc_5_68_4355_4352_91455_p224.checked) (combinePages sc_5_68_4355_4352_91455_p258.checked sc_5_68_4355_4352_91455_p271.checked))) (combinePages (combinePages sc_5_68_4355_4352_91455_p293.checked (combinePages sc_5_68_4355_4352_91455_p308.checked sc_5_68_4355_4352_91455_p328.checked)) (combinePages (combinePages sc_5_68_4355_4352_91455_p354.checked sc_5_68_4355_4352_91455_p381.checked) (combinePages sc_5_68_4355_4352_91455_p392.checked sc_5_68_4355_4352_91455_p448.checked)))))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_122_7865_7808_165165_p0 : Certificate (Covers (stairCandidates 5 7865 7808 137 478 165165) (stairPoint 3 137 478 7865 7808 165165 []) 0 24) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_122_7865_7808_165165_p24 : Certificate (Covers (stairCandidates 5 7865 7808 137 478 165165) (stairPoint 3 137 478 7865 7808 165165 []) 24 29) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_122_7865_7808_165165_p29 : Certificate (Covers (stairCandidates 5 7865 7808 137 478 165165) (stairPoint 3 137 478 7865 7808 165165 []) 29 35) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_122_7865_7808_165165_p35 : Certificate (Covers (stairCandidates 5 7865 7808 137 478 165165) (stairPoint 3 137 478 7865 7808 165165 []) 35 42) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_122_7865_7808_165165_p42 : Certificate (Covers (stairCandidates 5 7865 7808 137 478 165165) (stairPoint 3 137 478 7865 7808 165165 []) 42 67) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_122_7865_7808_165165 : Certificate (stairSearch 5 122 7865 7808 165165 = true) := ⟨by
  apply stairSealPages (l := 137) (u := 478) (j := 67)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages sc_5_122_7865_7808_165165_p0.checked sc_5_122_7865_7808_165165_p24.checked) (combinePages sc_5_122_7865_7808_165165_p29.checked (combinePages sc_5_122_7865_7808_165165_p35.checked sc_5_122_7865_7808_165165_p42.checked)))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_242_124115_123904_33883395_p0 : Certificate (Covers (stairCandidates 4 124115 123904 588 1357 33883395) (stairPoint 2 588 1357 124115 123904 33883395 []) 0 82) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_242_124115_123904_33883395_p82 : Certificate (Covers (stairCandidates 4 124115 123904 588 1357 33883395) (stairPoint 2 588 1357 124115 123904 33883395 []) 82 131) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_242_124115_123904_33883395 : Certificate (stairSearch 4 242 124115 123904 33883395 = true) := ⟨by
  apply stairSealPages (l := 588) (u := 1357) (j := 131)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_242_124115_123904_33883395_p0.checked sc_4_242_124115_123904_33883395_p82.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_440_45217_45056_61721205_p0 : Certificate (Covers (stairCandidates 4 45217 45056 440 736 61721205) (stairPoint 2 440 736 45217 45056 61721205 []) 0 293) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_440_45217_45056_61721205_p293 : Certificate (Covers (stairCandidates 4 45217 45056 440 736 61721205) (stairPoint 2 440 736 45217 45056 61721205 []) 293 297) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_440_45217_45056_61721205 : Certificate (stairSearch 4 440 45217 45056 61721205 = true) := ⟨by
  apply stairSealPages (l := 440) (u := 736) (j := 297)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_440_45217_45056_61721205_p0.checked sc_4_440_45217_45056_61721205_p293.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_212_108665_108544_29665545_p0 : Certificate (Covers (stairCandidates 4 108665 108544 898 2915 29665545) (stairPoint 2 898 2915 108665 108544 29665545 []) 0 93) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_212_108665_108544_29665545_p93 : Certificate (Covers (stairCandidates 4 108665 108544 898 2915 29665545) (stairPoint 2 898 2915 108665 108544 29665545 []) 93 258) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_212_108665_108544_29665545_p258 : Certificate (Covers (stairCandidates 4 108665 108544 898 2915 29665545) (stairPoint 2 898 2915 108665 108544 29665545 []) 258 301) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_212_108665_108544_29665545 : Certificate (stairSearch 4 212 108665 108544 29665545 = true) := ⟨by
  apply stairSealPages (l := 898) (u := 2915) (j := 301)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_212_108665_108544_29665545_p0.checked (combinePages sc_4_212_108665_108544_29665545_p93.checked sc_4_212_108665_108544_29665545_p258.checked))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_194_99395_99328_27134835_p0 : Certificate (Covers (stairCandidates 4 99395 99328 1483 4540 27134835) (stairPoint 2 1483 4540 99395 99328 27134835 []) 0 97) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_194_99395_99328_27134835_p97 : Certificate (Covers (stairCandidates 4 99395 99328 1483 4540 27134835) (stairPoint 2 1483 4540 99395 99328 27134835 []) 97 274) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_194_99395_99328_27134835_p274 : Certificate (Covers (stairCandidates 4 99395 99328 1483 4540 27134835) (stairPoint 2 1483 4540 99395 99328 27134835 []) 274 439) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_194_99395_99328_27134835 : Certificate (stairSearch 4 194 99395 99328 27134835 = true) := ⟨by
  apply stairSealPages (l := 1483) (u := 4540) (j := 439)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_194_99395_99328_27134835_p0.checked (combinePages sc_4_194_99395_99328_27134835_p97.checked sc_4_194_99395_99328_27134835_p274.checked))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p0 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 0 37) := ⟨by
  apply stairCertPage (holes := [(194, 99395, 99328, 27134835), (212, 108665, 108544, 29665545), (242, 124115, 123904, 33883395)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_194_99395_99328_27134835.checked, (List.forall_mem_cons.mpr ⟨sc_4_212_108665_108544_29665545.checked, (List.forall_mem_cons.mpr ⟨sc_4_242_124115_123904_33883395.checked, (by simp)⟩)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p37 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 37 38) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p38 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 38 39) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p39 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 39 40) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p40 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 40 43) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p43 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 43 45) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p45 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 45 49) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p49 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 49 50) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p50 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 50 54) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p54 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 54 56) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p56 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 56 62) := ⟨by
  apply stairCertPage (holes := [(440, 45217, 45056, 61721205)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_440_45217_45056_61721205.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p62 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 62 66) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595_p66 : Certificate (Covers (stairCandidates 5 515 512 171 724 140595) (stairPoint 3 171 724 515 512 140595 []) 66 101) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_104_515_512_140595 : Certificate (stairSearch 5 104 515 512 140595 = true) := ⟨by
  apply stairSealPages (l := 171) (u := 724) (j := 101)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages (combinePages sc_5_104_515_512_140595_p0.checked (combinePages sc_5_104_515_512_140595_p37.checked sc_5_104_515_512_140595_p38.checked)) (combinePages sc_5_104_515_512_140595_p39.checked (combinePages sc_5_104_515_512_140595_p40.checked sc_5_104_515_512_140595_p43.checked))) (combinePages (combinePages sc_5_104_515_512_140595_p45.checked (combinePages sc_5_104_515_512_140595_p49.checked sc_5_104_515_512_140595_p50.checked)) (combinePages (combinePages sc_5_104_515_512_140595_p54.checked sc_5_104_515_512_140595_p56.checked) (combinePages sc_5_104_515_512_140595_p62.checked sc_5_104_515_512_140595_p66.checked))))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_962_350765_350464_95758845_p0 : Certificate (Covers (stairCandidates 4 350765 350464 1165 3564 95758845) (stairPoint 2 1165 3564 350765 350464 95758845 []) 0 91) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_962_350765_350464_95758845_p91 : Certificate (Covers (stairCandidates 4 350765 350464 1165 3564 95758845) (stairPoint 2 1165 3564 350765 350464 95758845 []) 91 245) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_962_350765_350464_95758845_p245 : Certificate (Covers (stairCandidates 4 350765 350464 1165 3564 95758845) (stairPoint 2 1165 3564 350765 350464 95758845 []) 245 350) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_962_350765_350464_95758845 : Certificate (stairSearch 4 962 350765 350464 95758845 = true) := ⟨by
  apply stairSealPages (l := 1165) (u := 3564) (j := 350)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_962_350765_350464_95758845_p0.checked (combinePages sc_4_962_350765_350464_95758845_p91.checked sc_4_962_350765_350464_95758845_p245.checked))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1040_75847_75776_103531155_p0 : Certificate (Covers (stairCandidates 4 75847 75776 1068 2467 103531155) (stairPoint 2 1068 2467 75847 75776 103531155 []) 0 169) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_1040_75847_75776_103531155 : Certificate (stairSearch 4 1040 75847 75776 103531155 = true) := ⟨by
  apply stairSealPages (l := 1068) (u := 2467) (j := 169)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_4_1040_75847_75776_103531155_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_740_701311_700928_73637655_p0 : Certificate (Covers (stairCandidates 4 701311 700928 1831 5261 73637655) (stairPoint 2 1831 5261 701311 700928 73637655 []) 0 92) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_740_701311_700928_73637655_p92 : Certificate (Covers (stairCandidates 4 701311 700928 1831 5261 73637655) (stairPoint 2 1831 5261 701311 700928 73637655 []) 92 196) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_740_701311_700928_73637655_p196 : Certificate (Covers (stairCandidates 4 701311 700928 1831 5261 73637655) (stairPoint 2 1831 5261 701311 700928 73637655 []) 196 372) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_740_701311_700928_73637655 : Certificate (stairSearch 4 740 701311 700928 73637655 = true) := ⟨by
  apply stairSealPages (l := 1831) (u := 5261) (j := 372)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_740_701311_700928_73637655_p0.checked (combinePages sc_4_740_701311_700928_73637655_p92.checked sc_4_740_701311_700928_73637655_p196.checked))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645_p0 : Certificate (Covers (stairCandidates 5 4745 4736 527 2104 99645) (stairPoint 3 527 2104 4745 4736 99645 []) 0 29) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645_p29 : Certificate (Covers (stairCandidates 5 4745 4736 527 2104 99645) (stairPoint 3 527 2104 4745 4736 99645 []) 29 36) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645_p36 : Certificate (Covers (stairCandidates 5 4745 4736 527 2104 99645) (stairPoint 3 527 2104 4745 4736 99645 []) 36 40) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645_p40 : Certificate (Covers (stairCandidates 5 4745 4736 527 2104 99645) (stairPoint 3 527 2104 4745 4736 99645 []) 40 56) := ⟨by
  apply stairCertPage (holes := [(740, 701311, 700928, 73637655)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_740_701311_700928_73637655.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645_p56 : Certificate (Covers (stairCandidates 5 4745 4736 527 2104 99645) (stairPoint 3 527 2104 4745 4736 99645 []) 56 74) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645_p74 : Certificate (Covers (stairCandidates 5 4745 4736 527 2104 99645) (stairPoint 3 527 2104 4745 4736 99645 []) 74 91) := ⟨by
  apply stairCertPage (holes := [(962, 350765, 350464, 95758845)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_962_350765_350464_95758845.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645_p91 : Certificate (Covers (stairCandidates 5 4745 4736 527 2104 99645) (stairPoint 3 527 2104 4745 4736 99645 []) 91 106) := ⟨by
  apply stairCertPage (holes := [(1040, 75847, 75776, 103531155)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_1040_75847_75776_103531155.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645_p106 : Certificate (Covers (stairCandidates 5 4745 4736 527 2104 99645) (stairPoint 3 527 2104 4745 4736 99645 []) 106 127) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645_p127 : Certificate (Covers (stairCandidates 5 4745 4736 527 2104 99645) (stairPoint 3 527 2104 4745 4736 99645 []) 127 139) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645_p139 : Certificate (Covers (stairCandidates 5 4745 4736 527 2104 99645) (stairPoint 3 527 2104 4745 4736 99645 []) 139 151) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645_p151 : Certificate (Covers (stairCandidates 5 4745 4736 527 2104 99645) (stairPoint 3 527 2104 4745 4736 99645 []) 151 240) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_74_4745_4736_99645 : Certificate (stairSearch 5 74 4745 4736 99645 = true) := ⟨by
  apply stairSealPages (l := 527) (u := 2104) (j := 240)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages (combinePages sc_5_74_4745_4736_99645_p0.checked sc_5_74_4745_4736_99645_p29.checked) (combinePages sc_5_74_4745_4736_99645_p36.checked (combinePages sc_5_74_4745_4736_99645_p40.checked sc_5_74_4745_4736_99645_p56.checked))) (combinePages (combinePages sc_5_74_4745_4736_99645_p74.checked (combinePages sc_5_74_4745_4736_99645_p91.checked sc_5_74_4745_4736_99645_p106.checked)) (combinePages sc_5_74_4745_4736_99645_p127.checked (combinePages sc_5_74_4745_4736_99645_p139.checked sc_5_74_4745_4736_99645_p151.checked))))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_488_500149_499712_52515645_p0 : Certificate (Covers (stairCandidates 4 500149 499712 1144 3501 52515645) (stairPoint 2 1144 3501 500149 499712 52515645 []) 0 107) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_488_500149_499712_52515645_p107 : Certificate (Covers (stairCandidates 4 500149 499712 1144 3501 52515645) (stairPoint 2 1144 3501 500149 499712 52515645 []) 107 263) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_488_500149_499712_52515645 : Certificate (stairSearch 4 488 500149 499712 52515645 = true) := ⟨by
  apply stairSealPages (l := 1144) (u := 3501) (j := 263)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_488_500149_499712_52515645_p0.checked sc_4_488_500149_499712_52515645_p107.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_368_376909_376832_39575445_p0 : Certificate (Covers (stairCandidates 4 376909 376832 4894 12234 39575445) (stairPoint 2 4894 12234 376909 376832 39575445 []) 0 110) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_368_376909_376832_39575445_p110 : Certificate (Covers (stairCandidates 4 376909 376832 4894 12234 39575445) (stairPoint 2 4894 12234 376909 376832 39575445 []) 110 195) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_368_376909_376832_39575445_p195 : Certificate (Covers (stairCandidates 4 376909 376832 4894 12234 39575445) (stairPoint 2 4894 12234 376909 376832 39575445 []) 195 294) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_368_376909_376832_39575445_p294 : Certificate (Covers (stairCandidates 4 376909 376832 4894 12234 39575445) (stairPoint 2 4894 12234 376909 376832 39575445 []) 294 388) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_368_376909_376832_39575445_p388 : Certificate (Covers (stairCandidates 4 376909 376832 4894 12234 39575445) (stairPoint 2 4894 12234 376909 376832 39575445 []) 388 551) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_368_376909_376832_39575445_p551 : Certificate (Covers (stairCandidates 4 376909 376832 4894 12234 39575445) (stairPoint 2 4894 12234 376909 376832 39575445 []) 551 753) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_368_376909_376832_39575445_p753 : Certificate (Covers (stairCandidates 4 376909 376832 4894 12234 39575445) (stairPoint 2 4894 12234 376909 376832 39575445 []) 753 764) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_368_376909_376832_39575445 : Certificate (stairSearch 4 368 376909 376832 39575445 = true) := ⟨by
  apply stairSealPages (l := 4894) (u := 12234) (j := 764)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages sc_4_368_376909_376832_39575445_p0.checked (combinePages sc_4_368_376909_376832_39575445_p110.checked sc_4_368_376909_376832_39575445_p195.checked)) (combinePages (combinePages sc_4_368_376909_376832_39575445_p294.checked sc_4_368_376909_376832_39575445_p388.checked) (combinePages sc_4_368_376909_376832_39575445_p551.checked sc_4_368_376909_376832_39575445_p753.checked)))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_422_432367_432128_45398535_p0 : Certificate (Covers (stairCandidates 4 432367 432128 1809 4520 45398535) (stairPoint 2 1809 4520 432367 432128 45398535 []) 0 151) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_422_432367_432128_45398535_p151 : Certificate (Covers (stairCandidates 4 432367 432128 1809 4520 45398535) (stairPoint 2 1809 4520 432367 432128 45398535 []) 151 300) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_422_432367_432128_45398535 : Certificate (stairSearch 4 422 432367 432128 45398535 = true) := ⟨by
  apply stairSealPages (l := 1809) (u := 4520) (j := 300)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_422_432367_432128_45398535_p0.checked sc_4_422_432367_432128_45398535_p151.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_578_592579_591872_62220795_p0 : Certificate (Covers (stairCandidates 4 592579 591872 838 2249 62220795) (stairPoint 2 838 2249 592579 591872 62220795 []) 0 118) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_578_592579_591872_62220795_p118 : Certificate (Covers (stairCandidates 4 592579 591872 838 2249 62220795) (stairPoint 2 838 2249 592579 591872 62220795 []) 118 169) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_578_592579_591872_62220795 : Certificate (stairSearch 4 578 592579 591872 62220795 = true) := ⟨by
  apply stairSealPages (l := 838) (u := 2249) (j := 169)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_578_592579_591872_62220795_p0.checked sc_4_578_592579_591872_62220795_p118.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_572_45109_45056_61573785_p0 : Certificate (Covers (stairCandidates 4 45109 45056 851 1965 61573785) (stairPoint 2 851 1965 45109 45056 61573785 []) 0 117) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_572_45109_45056_61573785_p117 : Certificate (Covers (stairCandidates 4 45109 45056 851 1965 61573785) (stairPoint 2 851 1965 45109 45056 61573785 []) 117 137) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_572_45109_45056_61573785 : Certificate (stairSearch 4 572 45109 45056 61573785 = true) := ⟨by
  apply stairSealPages (l := 851) (u := 1965) (j := 137)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_572_45109_45056_61573785_p0.checked sc_4_572_45109_45056_61573785_p117.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_632_8203_8192_68043885_p0 : Certificate (Covers (stairCandidates 4 8203 8192 745 2279 68043885) (stairPoint 2 745 2279 8203 8192 68043885 []) 0 75) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_632_8203_8192_68043885_p75 : Certificate (Covers (stairCandidates 4 8203 8192 745 2279 68043885) (stairPoint 2 745 2279 8203 8192 68043885 []) 75 120) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_632_8203_8192_68043885_p120 : Certificate (Covers (stairCandidates 4 8203 8192 745 2279 68043885) (stairPoint 2 745 2279 8203 8192 68043885 []) 120 181) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_632_8203_8192_68043885 : Certificate (stairSearch 4 632 8203 8192 68043885 = true) := ⟨by
  apply stairSealPages (l := 745) (u := 2279) (j := 181)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_632_8203_8192_68043885_p0.checked (combinePages sc_4_632_8203_8192_68043885_p75.checked sc_4_632_8203_8192_68043885_p120.checked))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_464_475501_475136_49927605_p0 : Certificate (Covers (stairCandidates 4 475501 475136 1302 3009 49927605) (stairPoint 2 1302 3009 475501 475136 49927605 []) 0 166) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_464_475501_475136_49927605_p166 : Certificate (Covers (stairCandidates 4 475501 475136 1302 3009 49927605) (stairPoint 2 1302 3009 475501 475136 49927605 []) 166 199) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_464_475501_475136_49927605 : Certificate (stairSearch 4 464 475501 475136 49927605 = true) := ⟨by
  apply stairSealPages (l := 1302) (u := 3009) (j := 199)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_464_475501_475136_49927605_p0.checked sc_4_464_475501_475136_49927605_p166.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_458_469339_468992_49280595_p0 : Certificate (Covers (stairCandidates 4 469339 468992 1352 3124 49280595) (stairPoint 2 1352 3124 469339 468992 49280595 []) 0 176) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_458_469339_468992_49280595_p176 : Certificate (Covers (stairCandidates 4 469339 468992 1352 3124 49280595) (stairPoint 2 1352 3124 469339 468992 49280595 []) 176 205) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_458_469339_468992_49280595 : Certificate (stairSearch 4 458 469339 468992 49280595 = true) := ⟨by
  apply stairSealPages (l := 1352) (u := 3124) (j := 205)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_458_469339_468992_49280595_p0.checked sc_4_458_469339_468992_49280595_p176.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_398_407719_407552_42810495_p0 : Certificate (Covers (stairCandidates 4 407719 407552 2441 6557 42810495) (stairPoint 2 2441 6557 407719 407552 42810495 []) 0 98) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_398_407719_407552_42810495_p98 : Certificate (Covers (stairCandidates 4 407719 407552 2441 6557 42810495) (stairPoint 2 2441 6557 407719 407552 42810495 []) 98 313) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_398_407719_407552_42810495_p313 : Certificate (Covers (stairCandidates 4 407719 407552 2441 6557 42810495) (stairPoint 2 2441 6557 407719 407552 42810495 []) 313 441) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_398_407719_407552_42810495 : Certificate (stairSearch 4 398 407719 407552 42810495 = true) := ⟨by
  apply stairSealPages (l := 2441) (u := 6557) (j := 441)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_398_407719_407552_42810495_p0.checked (combinePages sc_4_398_407719_407552_42810495_p98.checked sc_4_398_407719_407552_42810495_p313.checked))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435_p0 : Certificate (Covers (stairCandidates 4 370747 370688 6283 20418 38928435) (stairPoint 2 6283 20418 370747 370688 38928435 []) 0 108) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435_p108 : Certificate (Covers (stairCandidates 4 370747 370688 6283 20418 38928435) (stairPoint 2 6283 20418 370747 370688 38928435 []) 108 208) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435_p208 : Certificate (Covers (stairCandidates 4 370747 370688 6283 20418 38928435) (stairPoint 2 6283 20418 370747 370688 38928435 []) 208 294) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435_p294 : Certificate (Covers (stairCandidates 4 370747 370688 6283 20418 38928435) (stairPoint 2 6283 20418 370747 370688 38928435 []) 294 377) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435_p377 : Certificate (Covers (stairCandidates 4 370747 370688 6283 20418 38928435) (stairPoint 2 6283 20418 370747 370688 38928435 []) 377 481) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435_p481 : Certificate (Covers (stairCandidates 4 370747 370688 6283 20418 38928435) (stairPoint 2 6283 20418 370747 370688 38928435 []) 481 606) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435_p606 : Certificate (Covers (stairCandidates 4 370747 370688 6283 20418 38928435) (stairPoint 2 6283 20418 370747 370688 38928435 []) 606 694) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435_p694 : Certificate (Covers (stairCandidates 4 370747 370688 6283 20418 38928435) (stairPoint 2 6283 20418 370747 370688 38928435 []) 694 846) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435_p846 : Certificate (Covers (stairCandidates 4 370747 370688 6283 20418 38928435) (stairPoint 2 6283 20418 370747 370688 38928435 []) 846 1047) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435_p1047 : Certificate (Covers (stairCandidates 4 370747 370688 6283 20418 38928435) (stairPoint 2 6283 20418 370747 370688 38928435 []) 1047 1299) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435_p1299 : Certificate (Covers (stairCandidates 4 370747 370688 6283 20418 38928435) (stairPoint 2 6283 20418 370747 370688 38928435 []) 1299 1448) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_362_370747_370688_38928435 : Certificate (stairSearch 4 362 370747 370688 38928435 = true) := ⟨by
  apply stairSealPages (l := 6283) (u := 20418) (j := 1448)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages (combinePages sc_4_362_370747_370688_38928435_p0.checked sc_4_362_370747_370688_38928435_p108.checked) (combinePages sc_4_362_370747_370688_38928435_p208.checked (combinePages sc_4_362_370747_370688_38928435_p294.checked sc_4_362_370747_370688_38928435_p377.checked))) (combinePages (combinePages sc_4_362_370747_370688_38928435_p481.checked (combinePages sc_4_362_370747_370688_38928435_p606.checked sc_4_362_370747_370688_38928435_p694.checked)) (combinePages sc_4_362_370747_370688_38928435_p846.checked (combinePages sc_4_362_370747_370688_38928435_p1047.checked sc_4_362_370747_370688_38928435_p1299.checked))))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p0 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 0 43) := ⟨by
  apply stairCertPage (holes := [(362, 370747, 370688, 38928435), (368, 376909, 376832, 39575445), (398, 407719, 407552, 42810495), (422, 432367, 432128, 45398535), (458, 469339, 468992, 49280595), (464, 475501, 475136, 49927605), (488, 500149, 499712, 52515645)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_362_370747_370688_38928435.checked, (List.forall_mem_cons.mpr ⟨sc_4_368_376909_376832_39575445.checked, (List.forall_mem_cons.mpr ⟨sc_4_398_407719_407552_42810495.checked, (List.forall_mem_cons.mpr ⟨sc_4_422_432367_432128_45398535.checked, (List.forall_mem_cons.mpr ⟨sc_4_458_469339_468992_49280595.checked, (List.forall_mem_cons.mpr ⟨sc_4_464_475501_475136_49927605.checked, (List.forall_mem_cons.mpr ⟨sc_4_488_500149_499712_52515645.checked, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p43 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 43 44) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p44 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 44 45) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p45 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 45 51) := ⟨by
  apply stairCertPage (holes := [(572, 45109, 45056, 61573785), (578, 592579, 591872, 62220795)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_572_45109_45056_61573785.checked, (List.forall_mem_cons.mpr ⟨sc_4_578_592579_591872_62220795.checked, (by simp)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p51 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 51 52) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p52 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 52 56) := ⟨by
  apply stairCertPage (holes := [(632, 8203, 8192, 68043885)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_632_8203_8192_68043885.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p56 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 56 58) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p58 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 58 59) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p59 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 59 64) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p64 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 64 65) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p65 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 65 66) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p66 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 66 73) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p73 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 73 78) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p78 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 78 81) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p81 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 81 86) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p86 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 86 89) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p89 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 89 94) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835_p94 : Certificate (Covers (stairCandidates 5 1027 1024 342 1449 107835) (stairPoint 3 342 1449 1027 1024 107835 []) 94 137) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_80_1027_1024_107835 : Certificate (stairSearch 5 80 1027 1024 107835 = true) := ⟨by
  apply stairSealPages (l := 342) (u := 1449) (j := 137)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages (combinePages (combinePages sc_5_80_1027_1024_107835_p0.checked sc_5_80_1027_1024_107835_p43.checked) (combinePages sc_5_80_1027_1024_107835_p44.checked sc_5_80_1027_1024_107835_p45.checked)) (combinePages (combinePages sc_5_80_1027_1024_107835_p51.checked sc_5_80_1027_1024_107835_p52.checked) (combinePages sc_5_80_1027_1024_107835_p56.checked (combinePages sc_5_80_1027_1024_107835_p58.checked sc_5_80_1027_1024_107835_p59.checked)))) (combinePages (combinePages (combinePages sc_5_80_1027_1024_107835_p64.checked sc_5_80_1027_1024_107835_p65.checked) (combinePages sc_5_80_1027_1024_107835_p66.checked sc_5_80_1027_1024_107835_p73.checked)) (combinePages (combinePages sc_5_80_1027_1024_107835_p78.checked sc_5_80_1027_1024_107835_p81.checked) (combinePages sc_5_80_1027_1024_107835_p86.checked (combinePages sc_5_80_1027_1024_107835_p89.checked sc_5_80_1027_1024_107835_p94.checked)))))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_152_1246505_1245184_26176605_p0 : Certificate (Covers (stairCandidates 4 1246505 1245184 943 2356 26176605) (stairPoint 2 943 2356 1246505 1245184 26176605 []) 0 126) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_152_1246505_1245184_26176605_p126 : Certificate (Covers (stairCandidates 4 1246505 1245184 943 2356 26176605) (stairPoint 2 943 2356 1246505 1245184 26176605 []) 126 217) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_152_1246505_1245184_26176605 : Certificate (stairSearch 4 152 1246505 1245184 26176605 = true) := ⟨by
  apply stairSealPages (l := 943) (u := 2356) (j := 217)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_152_1246505_1245184_26176605_p0.checked sc_4_152_1246505_1245184_26176605_p126.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_272_2237105_2228224_46979205_p0 : Certificate (Covers (stairCandidates 4 2237105 2228224 272 545 46979205) (stairPoint 2 272 545 2237105 2228224 46979205 []) 0 266) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_272_2237105_2228224_46979205_p266 : Certificate (Covers (stairCandidates 4 2237105 2228224 272 545 46979205) (stairPoint 2 272 545 2237105 2228224 46979205 []) 266 274) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_272_2237105_2228224_46979205 : Certificate (stairSearch 4 272 2237105 2228224 46979205 = true) := ⟨by
  apply stairSealPages (l := 272) (u := 545) (j := 274)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_272_2237105_2228224_46979205_p0.checked sc_4_272_2237105_2228224_46979205_p266.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_164_1345565_1343488_28256865_p0 : Certificate (Covers (stairCandidates 4 1345565 1343488 647 1737 28256865) (stairPoint 2 647 1737 1345565 1343488 28256865 []) 0 84) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_164_1345565_1343488_28256865_p84 : Certificate (Covers (stairCandidates 4 1345565 1343488 647 1737 28256865) (stairPoint 2 647 1737 1345565 1343488 28256865 []) 84 171) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_164_1345565_1343488_28256865 : Certificate (stairSearch 4 164 1345565 1343488 28256865 = true) := ⟨by
  apply stairSealPages (l := 647) (u := 1737) (j := 171)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_164_1345565_1343488_28256865_p0.checked sc_4_164_1345565_1343488_28256865_p84.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_158_1296035_1294336_27216735_p0 : Certificate (Covers (stairCandidates 4 1296035 1294336 762 1761 27216735) (stairPoint 2 762 1761 1296035 1294336 27216735 []) 0 138) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_158_1296035_1294336_27216735_p138 : Certificate (Covers (stairCandidates 4 1296035 1294336 762 1761 27216735) (stairPoint 2 762 1761 1296035 1294336 27216735 []) 138 159) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_158_1296035_1294336_27216735 : Certificate (stairSearch 4 158 1296035 1294336 27216735 = true) := ⟨by
  apply stairSealPages (l := 762) (u := 1761) (j := 159)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_158_1296035_1294336_27216735_p0.checked sc_4_158_1296035_1294336_27216735_p138.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355_p0 : Certificate (Covers (stairCandidates 5 8255 8192 131 552 173355) (stairPoint 3 131 552 8255 8192 173355 []) 0 32) := ⟨by
  apply stairCertPage (holes := [(152, 1246505, 1245184, 26176605), (158, 1296035, 1294336, 27216735), (164, 1345565, 1343488, 28256865)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_152_1246505_1245184_26176605.checked, (List.forall_mem_cons.mpr ⟨sc_4_158_1296035_1294336_27216735.checked, (List.forall_mem_cons.mpr ⟨sc_4_164_1345565_1343488_28256865.checked, (by simp)⟩)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355_p32 : Certificate (Covers (stairCandidates 5 8255 8192 131 552 173355) (stairPoint 3 131 552 8255 8192 173355 []) 32 35) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355_p35 : Certificate (Covers (stairCandidates 5 8255 8192 131 552 173355) (stairPoint 3 131 552 8255 8192 173355 []) 35 36) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355_p36 : Certificate (Covers (stairCandidates 5 8255 8192 131 552 173355) (stairPoint 3 131 552 8255 8192 173355 []) 36 41) := ⟨by
  apply stairCertPage (holes := [(272, 2237105, 2228224, 46979205)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_272_2237105_2228224_46979205.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355_p41 : Certificate (Covers (stairCandidates 5 8255 8192 131 552 173355) (stairPoint 3 131 552 8255 8192 173355 []) 41 42) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355_p42 : Certificate (Covers (stairCandidates 5 8255 8192 131 552 173355) (stairPoint 3 131 552 8255 8192 173355 []) 42 43) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355_p43 : Certificate (Covers (stairCandidates 5 8255 8192 131 552 173355) (stairPoint 3 131 552 8255 8192 173355 []) 43 46) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355_p46 : Certificate (Covers (stairCandidates 5 8255 8192 131 552 173355) (stairPoint 3 131 552 8255 8192 173355 []) 46 48) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355_p48 : Certificate (Covers (stairCandidates 5 8255 8192 131 552 173355) (stairPoint 3 131 552 8255 8192 173355 []) 48 53) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355_p53 : Certificate (Covers (stairCandidates 5 8255 8192 131 552 173355) (stairPoint 3 131 552 8255 8192 173355 []) 53 59) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355_p59 : Certificate (Covers (stairCandidates 5 8255 8192 131 552 173355) (stairPoint 3 131 552 8255 8192 173355 []) 59 80) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_128_8255_8192_173355 : Certificate (stairSearch 5 128 8255 8192 173355 = true) := ⟨by
  apply stairSealPages (l := 131) (u := 552) (j := 80)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages (combinePages sc_5_128_8255_8192_173355_p0.checked sc_5_128_8255_8192_173355_p32.checked) (combinePages sc_5_128_8255_8192_173355_p35.checked (combinePages sc_5_128_8255_8192_173355_p36.checked sc_5_128_8255_8192_173355_p41.checked))) (combinePages (combinePages sc_5_128_8255_8192_173355_p42.checked (combinePages sc_5_128_8255_8192_173355_p43.checked sc_5_128_8255_8192_173355_p46.checked)) (combinePages sc_5_128_8255_8192_173355_p48.checked (combinePages sc_5_128_8255_8192_173355_p53.checked sc_5_128_8255_8192_173355_p59.checked))))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_14_65_64_1365_p0 : Certificate (Covers (stairCandidates 6 65 64 65 344 1365) (stairPoint 4 65 344 65 64 1365 []) 0 98) := ⟨by
  apply stairCertPage (holes := [(68, 4355, 4352, 91455), (74, 4745, 4736, 99645), (80, 1027, 1024, 107835), (104, 515, 512, 140595), (110, 1417, 1408, 148785), (122, 7865, 7808, 165165), (128, 8255, 8192, 173355), (152, 9815, 9728, 206115), (158, 10205, 10112, 214305)])
  · exact (List.forall_mem_cons.mpr ⟨sc_5_68_4355_4352_91455.checked, (List.forall_mem_cons.mpr ⟨sc_5_74_4745_4736_99645.checked, (List.forall_mem_cons.mpr ⟨sc_5_80_1027_1024_107835.checked, (List.forall_mem_cons.mpr ⟨sc_5_104_515_512_140595.checked, (List.forall_mem_cons.mpr ⟨sc_5_110_1417_1408_148785.checked, (List.forall_mem_cons.mpr ⟨sc_5_122_7865_7808_165165.checked, (List.forall_mem_cons.mpr ⟨sc_5_128_8255_8192_173355.checked, (List.forall_mem_cons.mpr ⟨sc_5_152_9815_9728_206115.checked, (List.forall_mem_cons.mpr ⟨sc_5_158_10205_10112_214305.checked, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_14_65_64_1365_p98 : Certificate (Covers (stairCandidates 6 65 64 65 344 1365) (stairPoint 4 65 344 65 64 1365 []) 98 109) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_14_65_64_1365_p109 : Certificate (Covers (stairCandidates 6 65 64 65 344 1365) (stairPoint 4 65 344 65 64 1365 []) 109 146) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_14_65_64_1365_p146 : Certificate (Covers (stairCandidates 6 65 64 65 344 1365) (stairPoint 4 65 344 65 64 1365 []) 146 176) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_14_65_64_1365_p176 : Certificate (Covers (stairCandidates 6 65 64 65 344 1365) (stairPoint 4 65 344 65 64 1365 []) 176 280) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_14_65_64_1365 : Certificate (stairSearch 6 14 65 64 1365 = true) := ⟨by
  apply stairSealPages (l := 65) (u := 344) (j := 280)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages (combinePages sc_6_14_65_64_1365_p0.checked sc_6_14_65_64_1365_p98.checked) (combinePages sc_6_14_65_64_1365_p109.checked (combinePages sc_6_14_65_64_1365_p146.checked sc_6_14_65_64_1365_p176.checked)))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_7_8_35_32_105_p0 : Certificate (Covers (stairCandidates 7 35 32 11 66 105) (stairPoint 5 11 66 35 32 105 []) 0 56) := ⟨by
  apply stairCertPage (holes := [(14, 65, 64, 1365), (20, 133, 128, 1995), (32, 1085, 1024, 3255)])
  · exact (List.forall_mem_cons.mpr ⟨sc_6_14_65_64_1365.checked, (List.forall_mem_cons.mpr ⟨sc_6_20_133_128_1995.checked, (List.forall_mem_cons.mpr ⟨sc_6_32_1085_1024_3255.checked, (by simp)⟩)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_7_8_35_32_105 : Certificate (stairSearch 7 8 35 32 105 = true) := ⟨by
  apply stairSealPages (l := 11) (u := 66) (j := 56)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_7_8_35_32_105_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_8_6_5_4_15_p0 : Certificate (Covers (stairCandidates 8 5 4 6 32 15) (stairPoint 6 6 32 5 4 15 []) 0 27) := ⟨by
  apply stairCertPage (holes := [(8, 35, 32, 105)])
  · exact (List.forall_mem_cons.mpr ⟨sc_7_8_35_32_105.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_8_6_5_4_15 : Certificate (stairSearch 8 6 5 4 15 = true) := ⟨by
  apply stairSealPages (l := 6) (u := 32) (j := 27)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_8_6_5_4_15_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_7_14_39_32_273_p0 : Certificate (Covers (stairCandidates 7 39 32 14 29 273) (stairPoint 5 14 29 39 32 273 []) 0 9) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_7_14_39_32_273_p9 : Certificate (Covers (stairCandidates 7 39 32 14 29 273) (stairPoint 5 14 29 39 32 273 []) 9 16) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_7_14_39_32_273 : Certificate (stairSearch 7 14 39 32 273 = true) := ⟨by
  apply stairSealPages (l := 14) (u := 29) (j := 16)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_7_14_39_32_273_p0.checked sc_7_14_39_32_273_p9.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_26_275_256_75075_p0 : Certificate (Covers (stairCandidates 5 275 256 26 56 75075) (stairPoint 3 26 56 275 256 75075 []) 0 31) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_26_275_256_75075 : Certificate (stairSearch 5 26 275 256 75075 = true) := ⟨by
  apply stairSealPages (l := 26) (u := 56) (j := 31)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_5_26_275_256_75075_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_26_1045_1024_1426425_p0 : Certificate (Covers (stairCandidates 4 1045 1024 49 148 1426425) (stairPoint 2 49 148 1045 1024 1426425 []) 0 60) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_26_1045_1024_1426425_p60 : Certificate (Covers (stairCandidates 4 1045 1024 49 148 1426425) (stairPoint 2 49 148 1045 1024 1426425 []) 60 100) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_4_26_1045_1024_1426425 : Certificate (stairSearch 4 26 1045 1024 1426425 = true) := ⟨by
  apply stairSealPages (l := 49) (u := 148) (j := 100)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_4_26_1045_1024_1426425_p0.checked sc_4_26_1045_1024_1426425_p60.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_20_2717_2560_57057_p0 : Certificate (Covers (stairCandidates 5 2717 2560 20 57 57057) (stairPoint 3 20 57 2717 2560 57057 []) 0 23) := ⟨by
  apply stairCertPage (holes := [(26, 1045, 1024, 1426425)])
  · exact (List.forall_mem_cons.mpr ⟨sc_4_26_1045_1024_1426425.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_20_2717_2560_57057_p23 : Certificate (Covers (stairCandidates 5 2717 2560 20 57 57057) (stairPoint 3 20 57 2717 2560 57057 []) 23 38) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_5_20_2717_2560_57057 : Certificate (stairSearch 5 20 2717 2560 57057 = true) := ⟨by
  apply stairSealPages (l := 20) (u := 57) (j := 38)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (combinePages sc_5_20_2717_2560_57057_p0.checked sc_5_20_2717_2560_57057_p23.checked)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_14_143_128_3003_p0 : Certificate (Covers (stairCandidates 6 143 128 14 46 3003) (stairPoint 4 14 46 143 128 3003 []) 0 33) := ⟨by
  apply stairCertPage (holes := [(20, 2717, 2560, 57057), (26, 275, 256, 75075)])
  · exact (List.forall_mem_cons.mpr ⟨sc_5_20_2717_2560_57057.checked, (List.forall_mem_cons.mpr ⟨sc_5_26_275_256_75075.checked, (by simp)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_6_14_143_128_3003 : Certificate (stairSearch 6 14 143 128 3003 = true) := ⟨by
  apply stairSealPages (l := 14) (u := 46) (j := 33)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_6_14_143_128_3003_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_7_12_77_64_231_p0 : Certificate (Covers (stairCandidates 7 77 64 12 31 231) (stairPoint 5 12 31 77 64 231 []) 0 20) := ⟨by
  apply stairCertPage (holes := [(14, 143, 128, 3003)])
  · exact (List.forall_mem_cons.mpr ⟨sc_6_14_143_128_3003.checked, (by simp)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_7_12_77_64_231 : Certificate (stairSearch 7 12 77 64 231 = true) := ⟨by
  apply stairSealPages (l := 12) (u := 31) (j := 20)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_7_12_77_64_231_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_8_8_21_16_21_p0 : Certificate (Covers (stairCandidates 8 21 16 8 25 21) (stairPoint 6 8 25 21 16 21 []) 0 18) := ⟨by
  apply stairCertPage (holes := [(12, 77, 64, 231), (14, 39, 32, 273)])
  · exact (List.forall_mem_cons.mpr ⟨sc_7_12_77_64_231.checked, (List.forall_mem_cons.mpr ⟨sc_7_14_39_32_273.checked, (by simp)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_8_8_21_16_21 : Certificate (stairSearch 8 8 21 16 21 = true) := ⟨by
  apply stairSealPages (l := 8) (u := 25) (j := 18)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_8_8_21_16_21_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_9_4_3_2_3_p0 : Certificate (Covers (stairCandidates 9 3 2 4 18 3) (stairPoint 7 4 18 3 2 3 []) 0 15) := ⟨by
  apply stairCertPage (holes := [(6, 5, 4, 15), (8, 21, 16, 21)])
  · exact (List.forall_mem_cons.mpr ⟨sc_8_6_5_4_15.checked, (List.forall_mem_cons.mpr ⟨sc_8_8_21_16_21.checked, (by simp)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_9_4_3_2_3 : Certificate (stairSearch 9 4 3 2 3 = true) := ⟨by
  apply stairSealPages (l := 4) (u := 18) (j := 15)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_9_4_3_2_3_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_9_6_5_3_5_p0 : Certificate (Covers (stairCandidates 9 5 3 6 13 5) (stairPoint 7 6 13 5 3 5 []) 0 8) := ⟨by
  apply stairCertPage (holes := [])
  · exact (by simp)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_9_6_5_3_5 : Certificate (stairSearch 9 6 5 3 5 = true) := ⟨by
  apply stairSealPages (l := 6) (u := 13) (j := 8)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_9_6_5_3_5_p0.checked⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_10_2_2_1_1_p0 : Certificate (Covers (stairCandidates 10 2 1 2 10 1) (stairPoint 8 2 10 2 1 1 []) 0 9) := ⟨by
  apply stairCertPage (holes := [(4, 3, 2, 3), (6, 5, 3, 5)])
  · exact (List.forall_mem_cons.mpr ⟨sc_9_4_3_2_3.checked, (List.forall_mem_cons.mpr ⟨sc_9_6_5_3_5.checked, (by simp)⟩)⟩)
  · decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def sc_10_2_2_1_1 : Certificate (stairSearch 10 2 2 1 1 = true) := ⟨by
  apply stairSealPages (l := 2) (u := 10) (j := 9)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact sc_10_2_2_1_1_p0.checked⟩
end UnitarySearch

/-- A unitary perfect number cannot have exactly ten distinct prime factors. -/
theorem Erdos1052.unitaryPerfect_primeFactors_card_ne_ten {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) : n.primeFactors.card ≠ 10 := by
  intro hten
  obtain ⟨X, hcard, state⟩ := UnitarySearch.initial_state hn
  exact UnitarySearch.stairSearch_sound 10 state (hcard.trans hten)
    UnitarySearch.sc_10_2_2_1_1.checked

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  exact Erdos1052.unitaryPerfect_primeFactors_card_ne_ten hn
