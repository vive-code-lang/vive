import Vive.Core.Optimize.FixedGroups

/-! Word expressions established by an ordinary straight-line preheader. -/
namespace Vive.Core.FixedGroups.Preflight

inductive Word where
  | literal (value : UInt64)
  | input (slot : Nat)
  | length (view : Nat)
  | shift (base : Word) (bits : UInt64)
  | quotient (base : Word) (divisor : UInt64)
  | remainder (base : Word) (divisor : UInt64)
  deriving DecidableEq, Inhabited, Repr

inductive Test where
  | equal (a b : Word)
  | below (a b : Word)
  | atMost (a b : Word)
  deriving DecidableEq, Inhabited, Repr

def Test.ofCmp (cmp : Cmp) : Word → Word → Test :=
  match cmp with | .eq => .equal | .lt => .below | .le => .atMost

structure Cell where
  word : Option Word
  original : Bool
  deriving Inhabited

structure Env where
  cells : Array Cell
  tests : List Test := []

def initial (slots : Nat) : Env :=
  ⟨(List.range slots).toArray.map fun i => ⟨some (.input i),true⟩,[]⟩

def Env.arg (env : Env) : Arg → Option Word
  | .lit v => some (.literal v)
  | .reg i => env.cells[i]?.bind (·.word)

def Env.original (env : Env) (i : Nat) := env.cells[i]?.any (·.original)

def Env.put (env : Env) (i : Nat) (term : Option Word) : Env :=
  {env with cells := env.cells.set! i ⟨term,false⟩}

def Env.test (env : Env) (cmp : Cmp) (a b : Arg) : Env :=
  match env.arg a, env.arg b with
  | some x,some y => {env with tests := Test.ofCmp cmp x y :: env.tests}
  | _,_ => env

/-- Only a comparison with a distinct failure target contributes a new fact. -/
def advance? (env : Env) (op : Op) (observed : Bool) : Option Env :=
  match op with
  | .set d a => some (env.put d (env.arg a))
  | .len d view =>
    some (env.put d (if env.original view then some (.length view) else none))
  | .bin .shl d a (.lit bits) =>
    if bits < 64 then some (env.put d ((env.arg a).map fun v => .shift v bits)) else none
  | .divmod q r a (.lit divisor) =>
    if divisor = 0 then none else
      let base := env.arg a
      some ((env.put q (base.map fun v => .quotient v divisor)).put r (base.map fun v => .remainder v divisor))
  | .cmp cmp a b => some (if observed then env.test cmp a b else env)
  | _ => none

/-- Only the immediately preceding prefix PC can enter another prefix PC.
    The suffix cannot reenter a loop after the preflight has ceased to hold. -/
def orderedEdge (head finish pc dst : Nat) : Bool :=
  if dst < head then pc < head && pc+1 == dst
  else if dst == head then (pc < head && pc+1 == head) || (head < pc && pc < finish)
  else if inside head finish dst then head ≤ pc && pc < finish
  else true

def ordered (proc : CheckedProc) (head finish : Nat) :=
  (List.range proc.code.size).all fun pc => (targets proc pc).all fun e => orderedEdge head finish pc e.1

def next? (proc : CheckedProc) (pc : Nat) (env : Env) : Option Env :=
  match proc.code[pc]? with
  | some (.step op yes no) =>
    if yes == pc+1 then advance? env op (yes != no) else none
  | some (.jump dst) => if dst == pc+1 then some env else none
  | _ => none

def run? (proc : CheckedProc) : Nat → Option Env
  | 0 => some (initial proc.decl.slots.length)
  | pc+1 => do next? proc pc (← run? proc pc)

def capFits (n : Word) (stride : Nat) : Test → Bool
  | .atMost a (.literal cap) => a == n && cap.toNat * stride < 2^64
  | _ => false

/-- A word shift denotes a natural product only after an actual unsigned
    comparison has ruled out wrap for the source word and this stride. -/
def product (tests : List Test) (count : Word) (stride : Nat) : Word → Bool
  | .shift a bits => a == count && bits.toNat < 64 && 2^bits.toNat == stride && tests.any (capFits count stride)
  | _ => false

def whole (tests : List Test) (stop : Word) (stride : Nat) : Bool :=
  0 < stride && stride < 2^64 && tests.contains (.equal (.remainder stop (UInt64.ofNat stride)) (.literal 0))

def count? (tests : List Test) (stop : Word) (stride : Nat) : Option Word :=
  match stop with
  | .shift a _ => if product tests a stride stop then some a else none
  | _ => if whole tests stop stride then some (.quotient stop (UInt64.ofNat stride)) else none

def measuredProduct (tests : List Test) (count : Word) (view stride : Nat) : Test → Bool
  | .atMost scaled (.length v) => v == view && product tests count stride scaled
  | _ => false

def storageFits (tests : List Test) (stop count : Word) (controlStride view stride : Nat) : Bool :=
  (stride == controlStride && (stop == .length view || tests.contains (.atMost stop (.length view)))) ||
  (0 < stride && stride < 2^64 && tests.contains (.atMost count (.quotient (.length view) (UInt64.ofNat stride)))) ||
  tests.any (measuredProduct tests count view stride)

structure Header (p : CheckedProc) (head finish control stop : Nat) where
  source : p.code[head]? = some (.step (.cmp .lt (.reg control) (.reg stop)) (head+1) finish)
  room : 0 < head ∧ head+1 < finish
  ordered : Preflight.ordered p head finish = true
  stopFrame : stable p head finish stop = true
  counter : Lap p head finish control
  env : Env
  computed : run? p head = some env
  zero : env.arg (.reg control) = some (.literal 0)
  limit : Word
  limitAt : env.arg (.reg stop) = some limit
  count : Word
  resolved : count? env.tests limit counter.stride = some count

structure Field (p : CheckedProc) where
  head : Nat
  finish : Nat
  control : Nat
  stop : Nat
  index : Nat
  view : Nat
  setup : Header p head finish control stop
  address : Lap p head finish index
  zero : setup.env.arg (.reg index) = some (.literal 0)
  original : setup.env.original view = true
  viewFrame : stable p head finish view = true
  room : storageFits setup.env.tests setup.limit setup.count setup.counter.stride view address.stride = true

def header? (p : CheckedProc) (head finish control stop : Nat)
    (source : p.code[head]? = some (.step (.cmp .lt (.reg control) (.reg stop)) (head+1) finish)) :
    Option (Header p head finish control stop) := do
  if room : 0 < head ∧ head+1 < finish then
    let counter ← readLap? p head finish control
    match computed : run? p head with
    | some env =>
      match limitAt : env.arg (.reg stop) with
      | some limit =>
        match resolved : count? env.tests limit counter.stride with
        | some count =>
          if good : env.arg (.reg control) = some (.literal 0) ∧ ordered p head finish = true ∧
              stable p head finish stop = true then
            return ⟨source,room,good.2.1,good.2.2,counter,env,computed,good.1,limit,limitAt,count,resolved⟩
        | none => pure ()
      | none => pure ()
    | none => pure ()
  none

def field? {control : Nat} (setup : Header p head finish control stop) (view index : Nat) (address : Lap p head finish index) :
    Option (Field p) :=
  if good : setup.env.arg (.reg index) = some (.literal 0) ∧ setup.env.original view = true ∧
      stable p head finish view = true ∧
      storageFits setup.env.tests setup.limit setup.count setup.counter.stride view address.stride = true then
    some ⟨head,finish,control,stop,index,view,setup,address,good.1,good.2.1,good.2.2.1,good.2.2.2⟩
  else none

def Field.admits (field : Field p) (pc view index width : Nat) :=
  view == field.view && index == field.index && inside field.head field.finish pc &&
    (field.address.phases[pc]?).join.any fun phase => phase + width ≤ field.address.stride

private def bytePair : Instr → Option (Nat × Nat)
  | .step (.byteLoad _ view (.reg index) _) .. | .step (.byteStore view (.reg index) _ _) .. => some (view,index)
  | _ => none

private def fromHeader? (p : CheckedProc) (head : Nat) : Option (List (Field p)) := do
  match hit : p.code[head]? with
  | some (.step (.cmp .lt (.reg control) (.reg stop)) yes finish) =>
    if next : yes = head+1 then
      guard (head ≤ 64 && finish ≤ p.code.size && finish-head ≤ 128)
      let pairs := ((List.range' (head+1) (finish-(head+1))).filterMap fun pc => p.code[pc]?.bind bytePair).eraseDups
      guard (!pairs.isEmpty)
      let setup ← header? p head finish control stop (next ▸ hit)
      let mut fields := []
      for index in (pairs.map Prod.snd).eraseDups do
        let address ← if same : control = index then some (same ▸ setup.counter) else readLap? p head finish index
        for (view,i) in pairs do
          if i == index then
            if let some field := field? setup view index address then fields := field :: fields
      return fields
    else none
  | _ => none

/-- Consider a checked strict header reached by an actual backward jump.
    Unsupported preheaders and disagreeing cursor joins retain ordinary checks. -/
def analyze (p : CheckedProc) : List (Field p) := Id.run do
  if !p.decl.args.any (·.ty.isByteView) then return []
  let mut heads := []
  for h : pc in [:p.code.size] do
    if let .jump head := p.code[pc] then
      if head < pc then heads := heads.insert head
  return heads.flatMap fun head => (fromHeader? p head).getD []

end Vive.Core.FixedGroups.Preflight
