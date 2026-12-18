import EftGrav4DStripped1Loop.Kernel
import EftGrav4DStripped1Loop.AlgebraicTools
import EftGrav4DStripped1Loop.AnalyticCore4D
import EftGrav4DStripped1Loop.AnalyticCoreSTU

/-! # EftGrav4DStripped1Loop.StrippedScalarSTUBase — Core Constants, Moments & Region II Gates -/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace EftGrav4DStripped1Loop

def scSTULII : Nat := 64
def scSTUL0 : Nat := 580
def scSTUB0 : Nat := 109
def scSTUCPhiExact : Q := ⟨10651644, 163001⟩
def scSTUW0Exact : Q := ⟨859519269090, 19534528843⟩
def scSTUGU : List Q := [⟨0, 1⟩, ⟨3550548, 163001⟩, ⟨-429759634545, 19534528843⟩, ⟨-134629379350830983, 1095125221467423⟩, ⟨338503845985484251, 1076078221738218⟩, ⟨-37000851686996761, 87272033211657⟩, ⟨101459166111655693, 248286529334004⟩, ⟨-55133979513518639, 288099866327406⟩, ⟨-82736785697, 29641428708⟩, ⟨5861675166038265356351594727938938543, 324254973914742499821683122810425093⟩, ⟨-5968505518275758304660688258363446389, 235821799210721818052133180225763704⟩, ⟨228758050712269333816103854625622269, 4519233085919756095075722965998956⟩, ⟨-951500876892037941399128764580755819, 37594779584317970993818333079469576⟩]
def scSTUGDen : Nat := 2594039791317939998573464982483400744
def scSTUGNums : List Int := [0, 56504333059210245495763945906015751712, -57068875408861887424083091933645626360, -318898661331654980230583207324574568424, 816011725041790548580081594931666526508, -1099798847999140816207908699076411487912, 1060021720846240710920555574385594025898, -496424168934681899157195549605434726836, -7240626503466683130079482063758523546, 46893401328306122850812757823511508344, -65653560701033341351267570841997910279, 131307121108842597610443612555107182406, -65653560505550617956539884756072151511]
def scSTUMomLcm : Nat := 12252240

def scSTUMomentScaled (ns : List Int) (m : Nat) : Int :=
  let rec go (idx : Nat) : List Int → Int
    | [] => 0
    | c :: cs => c * ((scSTUMomLcm / (idx + m + 1)) : Int) + go (idx + 1) cs
  go 0 ns

def scSTUEvalAt1DerivInt (ns : List Int) (k : Nat) : Int :=
  let rec fall (n : Nat) : Nat → Nat
    | 0 => 1
    | r + 1 => if n < r + 1 then 0 else (n - r) * fall n r
  let rec go (idx : Nat) : List Int → Int
    | [] => 0
    | c :: cs => c * ((fall idx k) : Int) + go (idx + 1) cs
  go 0 ns

def scSTUGUMatchesCleared : Bool :=
  (scSTUGU.zip scSTUGNums).all (fun p => Q.eqB p.1 ⟨p.2, scSTUGDen⟩) && (scSTUGU.length == scSTUGNums.length)

theorem scSTU_moments_and_bc_exact :
    (Nat.blt 0 scSTUGDen) &&
    (Nat.blt 0 scSTUMomLcm) &&
    scSTUGU.all Q.validB &&
    scSTUCPhiExact.validB &&
    Q.ltB (Q.ofNat 0) scSTUCPhiExact &&
    (List.range scSTUGNums.length).all (fun i => scSTUMomLcm % (i + 1) == 0) &&
    (List.range scSTUGNums.length).all (fun i => scSTUMomLcm % (i + 3) == 0) &&
    scSTUGUMatchesCleared &&
    (scSTUGNums.getD 0 1 == 0) &&
    (scSTUMomentScaled scSTUGNums 0 == (scSTUGDen : Int) * (scSTUMomLcm : Int)) &&
    (scSTUMomentScaled scSTUGNums 2 == 0) &&
    Q.eqB (Q.mul (Q.ofNat 3) (scSTUGU.getD 1 (Q.ofNat 0))) scSTUCPhiExact &&
    Q.ltB scSTUCPhiExact ⟨657, 10⟩ &&
    (scSTUEvalAt1DerivInt scSTUGNums 0 == 0) &&
    (scSTUEvalAt1DerivInt scSTUGNums 1 == 0) = true := by
  decide

structure scSTUIntCert where
  a : Q
  b : Q
  extra : Nat
  poly : Poly1

def scSTUCheckContiguous (xTop : Q) (cs : List scSTUIntCert) : Bool :=
  xTop.validB &&
  match cs with
  | [] => false
  | c0 :: rest =>
    c0.a.validB && c0.b.validB &&
    Q.eqB c0.a (Q.ofNat 0) &&
    let rec go (prevB : Q) : List scSTUIntCert → Bool
      | [] => Q.eqB prevB xTop
      | c :: cs => c.a.validB && c.b.validB && Q.eqB c.a prevB && Q.ltB c.a c.b && go c.b cs
    Q.ltB c0.a c0.b && go c0.b rest

def scSTUCheckSpinCert (l : Nat) (xTop : Q) (cs : List scSTUIntCert) : Bool :=
  xTop.validB &&
  (if l < scSTULII then Q.eqB xTop (Q.ofNat 1)
   else Q.leB xTop (Q.ofNat 1) && (Q.eqB xTop (Q.ofNat 1) || Q.leB (Q.ofNat (3 * scSTUB0 * scSTUB0)) (Q.mul xTop (Q.ofNat ((2 * l + 1) * (2 * l + 1)))))) &&
  scSTUCheckContiguous xTop cs && cs.all (fun c => checkScaledBernstein1D c.poly c.extra)

def scSTUReg2CHalfUb : Q := ⟨6491111, 1000000⟩
def scSTUReg2C32Ub : Q := ⟨365263051, 1000000⟩
def scSTUReg2SqrtB0Lo : Q := ⟨10440, 1000⟩
def scSTUReg2B0Pow32Lo : Q := ⟨1137993, 1000⟩
theorem scSTU_reg2_exact_gates_ok :
    scSTUReg2CHalfUb.validB && scSTUReg2C32Ub.validB &&
    scSTUReg2SqrtB0Lo.validB && scSTUReg2B0Pow32Lo.validB &&
    Q.ltB (Q.ofNat 0) scSTUReg2CHalfUb && Q.ltB (Q.ofNat 0) scSTUReg2C32Ub &&
    Q.ltB (Q.ofNat 0) scSTUReg2SqrtB0Lo && Q.ltB (Q.ofNat 0) scSTUReg2B0Pow32Lo &&
    (Nat.ble 20 scSTUB0) &&
    Q.leB (Q.mul scSTUReg2SqrtB0Lo scSTUReg2SqrtB0Lo) (Q.ofNat scSTUB0) &&
    Q.leB (Q.mul scSTUReg2B0Pow32Lo scSTUReg2B0Pow32Lo) (Q.ofNat (scSTUB0 * scSTUB0 * scSTUB0)) &&
    Q.leB ⟨1, 20⟩ (Q.sub (Q.ofNat 1) (Q.add (Q.div scSTUReg2CHalfUb scSTUReg2SqrtB0Lo) (Q.div scSTUReg2C32Ub scSTUReg2B0Pow32Lo))) = true := by
  decide

end EftGrav4DStripped1Loop
