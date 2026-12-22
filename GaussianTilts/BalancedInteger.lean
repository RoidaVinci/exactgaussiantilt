module
public import GaussianTilts.BalancedBinomial

@[expose] public section

/-! Integer recurrence for exact Gaussian averages. All coefficients share a
decimal denominator. The kth moment is multiplied by the kth power of D. -/

open Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Moments

def accumulate (m v d : ℤ) : ℕ → ℤ → ℤ → List ℤ → ℤ
  | _,_,_,[] => 0
  | k,t,u,a::cs => a * t * d^(cs.length+1) +
      accumulate m v d (k+1) u (m*u+(k+1:ℤ)*v*t) cs

def realPoly (C : ℝ) (cs : List ℤ) := cs.map (fun a : ℤ => (a:ℝ)/C)

theorem accumulate_eq {m v d t u : ℤ} {C a b x y : ℝ} (hC : 0 < C)
    (hm : (m:ℝ) = d*a) (hv : (v:ℝ) = (d:ℝ)^2*b)
    (cs : List ℤ) {k : ℕ} (ht : (t:ℝ) = (d:ℝ)^k*x) (hu : (u:ℝ) = (d:ℝ)^(k+1)*y) :
    (accumulate m v d k t u cs : ℝ) =
      C*(d:ℝ)^(k+cs.length)*average a b k x y (realPoly C cs) := by
  induction cs generalizing k t u x y with
  | nil => simp [accumulate,realPoly,average]
  | cons p cs ih =>
    have hi : ((m*u+(k+1:ℤ)*v*t:ℤ):ℝ) =
        (d:ℝ)^(k+1+1)*(a*y+(k+1:ℝ)*b*x) := by
      push_cast
      rw [hm,hv,ht,hu,pow_succ,pow_succ]
      ring
    rw [accumulate,Int.cast_add,ih hu hi]
    simp only [realPoly,List.map_cons,List.length_cons,average]
    push_cast
    rw [ht]
    simp only [pow_add,pow_one]
    field_simp

def test (cs : List ℤ) (m v Y : ℤ) : Prop :=
  accumulate m v 48000 0 1 m cs ≤ 10^48 * 48000^cs.length * Y

instance decTest (cs : List ℤ) (m v Y : ℤ) : Decidable (test cs m v Y) := by
  unfold test
  infer_instance

theorem predicted_le {cs : List ℤ} {P : List ℝ} {m v Y : ℤ} {l u r : ℝ}
    (he : P = realPoly (10^54) cs)
    (hm : (m:ℝ) = 48000*(l*u/48)) (hv : (v:ℝ) = 48000^2*(l^2/48))
    (hY : (Y:ℝ) = 10^6*r) (ht : test cs m v Y) :
    predicted l u P ≤ r := by
  have h := accumulate_eq (m := m) (v := v) (d := 48000) (t := 1) (u := m)
    (C := 10^54) (a := l*u/48) (b := l^2/48) (x := 1) (y := l*u/48) (k := 0)
    (by positivity) (by simpa using hm) (by simpa using hv) cs (by simp) (by simpa using hm)
  rw [← he,zero_add] at h
  have hc := Int.cast_le (R := ℝ) |>.mpr (show accumulate m v 48000 0 1 m cs ≤ _ from ht)
  rw [h] at hc
  push_cast at hc
  rw [hY] at hc
  apply le_of_mul_le_mul_left _ (show 0 < (10:ℝ)^54 * 48000^cs.length by positivity)
  exact hc.trans_eq (by ring)

def qE1 : List ℤ :=
  [0,
   0,
   500003000000000000000000000000000000000000000000000000,
   0,
   -83319294953960909639620310040353250442471297240000000,
   0,
   22128062185893489912149724200335163120713370579084156,
   0,
   -6495378342019961290958321714283632607062672410329220,
   0,
   1829389382897943293091513781052655757714512542608605,
   0,
   -425321497121606817429476561487975025913576008463754,
   0,
   70009109226012104969215625613921247769973504527123,
   0,
   -6883395614892130612726789970382269776114640047822,
   0,
   296495556648492853993687134137299221221901532649]

theorem coeffsE1 : pE1 = realPoly (10^54) qE1 := by
  norm_num [pE1,realPoly,qE1]

def qO1 : List ℤ :=
  [0,
   1000002000000000000000000000000000000000000000000000000,
   0,
   -333221509766812732110702459739352686860502805592000000,
   0,
   132485781109500766649049483790682570401289041441689054,
   0,
   -51395931582942556878134478656105141275982218509907956,
   0,
   17729604675151447172892690697750349137562883286943550,
   0,
   -4800859125190645209534919840033913557405059846533292,
   0,
   891535368872410729371698087424246869892643098971124,
   0,
   -96953899939644701601485253200292915690922995262032,
   0,
   4560852817890572340390818768186129674055985004506]

theorem coeffsO1 : pO1 = realPoly (10^54) qO1 := by
  norm_num [pO1,realPoly,qO1]

def qE2 : List ℤ :=
  [0,
   0,
   500003000000000000000000000000000000000000000000000000,
   0,
   -81897654036501887755658821137502342198851056871000000,
   0,
   19313111136143138209262100245645000433280588337296277,
   0,
   -4098184276087017472666879120515496217285537123349338,
   0,
   671889155025223107694651828149734121453572526105639,
   0,
   -80060435371392580328130278073958261340363100547380,
   0,
   6773066085124026270765940181558061528446859633051,
   0,
   -401678966066318712352075559538425070180715900150,
   0,
   16445082056923766127110811664326484724495515337,
   0,
   -452324329071740935898881202250182415691246828,
   0,
   7938353124495894513640529297417651902170288,
   0,
   -79963932914341979786318082069822228711808,
   0,
   350519236282350943282344699281623178028]

theorem coeffsE2 : pE2 = realPoly (10^54) qE2 := by
  norm_num [pE2,realPoly,qE2]

def qO2 : List ℤ :=
  [0,
   1000002000000000000000000000000000000000000000000000000,
   0,
   -316234306189488009381882174650775761115035182698000000,
   0,
   99046869582538408654338802693257001225381770973507956,
   0,
   -22782252020417013527387648401846401609115678025512848,
   0,
   3572041905194405439870238176283354429186325847795000,
   0,
   -372464685433080811124955749362437262162839570558840,
   0,
   25485325258412144951686713701322522210890303187906,
   0,
   -1120108786877804446378362837752487824226141146112,
   0,
   30223358948006003626143574585294504055097768516,
   0,
   -452944749354536349768266263733153658514460952,
   0,
   2873276093310883260616574857554518630104974]

theorem coeffsO2 : pO2 = realPoly (10^54) qO2 := by
  norm_num [pO2,realPoly,qO2]

end GaussianTilts.Paper.Balanced.Moments
