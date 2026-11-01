import Vive.Values.WindowTransfer
import Vive.Optimize.Flow

namespace Vive.Values.Window

def Config.write (p : Config) (d : Nat) (e : Expr) : Action :=
  if d != p.span && d < p.slots then .write d e else .reset

def Expr.bin : Bin → Arg → Arg → Expr
  | .add,a,b => .add a b
  | .sub,a,b => .sub a b
  | .shr,a,.lit w => if w = 1 then .half a else .unknown
  | _,_,_ => .unknown

theorem Expr.bin_sound (fn : Bin) (a b : Arg) :
    (Expr.bin fn a b).means x (fn.eval (x.arg a) (x.arg b)) := by
  cases fn <;> try trivial <;> try rfl
  cases b with
  | reg => trivial
  | lit w => by_cases h : w = 1 <;> simp [Expr.bin, h, Expr.means, State.arg, IR.Bin.eval]

def compare : Cmp → Arg → Arg → Bool → Action
  | .lt,.lit _,a,true | .le,a,.lit _,false => .positive a
  | _,_,_,_ => .keep

theorem compare_sound (fn : Cmp) (a b : Arg) :
    (compare fn a b (fn.eval (x.arg a) (x.arg b))).permits x x := by
  generalize h : fn.eval (x.arg a) (x.arg b) = ok
  cases fn <;> cases a <;> cases b <;> cases ok <;>
    simp_all [compare, Action.permits, State.arg, IR.Cmp.eval, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] <;> omega

def Config.action (p : Config) (op : Op) (ok : Bool) : Action :=
  match op with
  | .set d a => p.write d (.copy a)
  | .bin fn d a b => p.write d (Expr.bin fn a b)
  | .select _ d _ _ a b => p.write d (.choose a b)
  | .len d s => p.write d (if s == p.span then .length else .unknown)
  | .load d .. => if ok then p.write d .unknown else .keep
  | .cmp fn a b => compare fn a b ok
  | _ => .reset

def Config.edges (p : Config) : Instr → List (Nat × Action)
  | .jump target => [(target,.keep)]
  | .step op yes no => [(yes,p.action op true), (no,p.action op false)]
  | .ret _ | .fault => []

def Config.graph (p : Config) (proc : CheckedProc) := proc.code.map p.edges

def Step (g : Array (List (Nat × Action))) (pc : Nat) (x : State) (dst : Nat) (y : State) :=
  ∃ a, (dst,a) ∈ g[pc]?.getD [] ∧ a.permits x y

private def advance (p : Config) (g : Array (List (Nat × Action))) (pc : Nat) (f : Facts) :=
  (g[pc]?.getD []).map fun (dst,a) =>
    let next := a.apply p.slots f
    (dst, if dst == p.header then p.rebase next else next)

private def solve (p : Config) (g : Array (List (Nat × Action))) :=
  Optimize.forward g.size (empty p.slots) join (advance p g)

private theorem advance_sound {p : Config} (valid : Valid f x) (step : Step g pc x dst y) :
    ∃ out, (dst,out) ∈ advance p g pc f ∧ Valid out y := by
  obtain ⟨a,member,permitted⟩ := step
  refine ⟨_,List.mem_map.mpr ⟨(dst,a),member,rfl⟩,?_⟩
  split
  · exact p.rebase_sound (Action.apply_sound valid permitted)
  · exact Action.apply_sound valid permitted

def supported : Instr → Bool
  | .step op .. => match op with
    | .set .. | .bin .. | .cmp .. | .select .. | .load .. | .len ..
    | .openSpan .. | .drop .. | .move .. => true
    | _ => false
  | _ => true

structure Plan (proc : CheckedProc) where
  config : Config
  supportedProc : proc.code.all supported = true
  frameSize : config.slots = proc.decl.slots.length
  table : Array (Option Facts)
  closed : solve config (config.graph proc) = some table

/-- Only interior probes that carry the upper bound from a positive window
    qualify. A final access after the loop keeps its ordinary checked path. -/
def Plan.admits (plan : Plan proc) (pc owner : Nat) (idx : Arg) :=
  owner == plan.config.span && (match idx with | .reg i => i == plan.config.probe | _ => false) &&
    (plan.table[pc]?).join.any fun f => f.positive && role f idx == .upper

theorem Plan.in_bounds {plan : Plan proc} (visit : Optimize.Visit (Step (plan.config.graph proc)) start pc x)
    (admitted : plan.admits pc owner idx = true) : (x.arg idx).toNat < x.length := by
  obtain ⟨f,found,b,n,fit⟩ := Optimize.facts_on_visit plan.closed (empty_sound (x := start))
    (fun joined valid => beq_iff_eq.mp joined ▸ join_right valid) advance_sound visit
  change (plan.table[pc]?).join = some f at found
  have evidence := (Bool.and_eq_true_iff.mp admitted).2
  simp only [found,Option.any_some] at evidence
  obtain ⟨positive,tag⟩ := Bool.and_eq_true_iff.mp evidence
  have index := role_sound fit idx
  rw [beq_iff_eq.mp tag] at index
  change (x.arg idx).toNat ≤ b + n / 2 at index
  have nonempty := fit.2.1 positive
  have total := fit.1
  omega

private def addBase (half : Nat) : Instr → Option (Nat × Nat)
  | .step (.bin .add dst (.reg l) (.reg r)) .. =>
    if r == half then some (dst,l) else if l == half then some (dst,r) else none
  | _ => none

private def guardCount (size : Nat) : Instr → Bool
  | .step (.cmp .lt (.lit _) (.reg i)) .. | .step (.cmp .le (.reg i) (.lit _)) .. => size == i
  | _ => false

private def candidate (proc : CheckedProc) (supportedCode : proc.code.all supported = true) (half size : Nat) : Option (Plan proc) := do
  let code := proc.code.toList
  code.findSome? fun ins => do
    let (probe,base) ← addBase half ins
    let span ← code.findSome? fun stmt => do
      let .step (.load _ s (.reg i)) .. := stmt | none
      guard (i == probe && (proc.decl.slots[s]?).any (·.ty == .span))
      return s
    let (_,header) ← code.zipIdx.find? fun (ins,_) => guardCount size ins
    let p : Config := ⟨span,base,size,probe,header,proc.decl.slots.length⟩
    match hit : solve p (p.graph proc) with
    | some table =>
      let plan : Plan proc := ⟨p,supportedCode,rfl,table,hit⟩
      guard (code.zipIdx.any fun (stmt,pc) => match stmt with
        | .step (.load _ s idx) .. => plan.admits pc s idx | _ => false)
      return plan
    | none => none

/-- Demand a halved word count, an addition and a load into a read-only span
    before building any proof tables. Register names and lexical adjacency
    play no role in the proof. -/
def select (proc : CheckedProc) : Option (Plan proc) := do
  guard (proc.code.size ≤ 96 && proc.decl.slots.length ≤ 32)
  proc.code.toList.findSome? fun stmt => do
    let .step (.bin .shr half (.reg size) (.lit 1)) .. := stmt | none
    if supportedCode : proc.code.all supported = true then candidate proc supportedCode half size else none

end Vive.Values.Window
