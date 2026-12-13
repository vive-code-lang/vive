-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ExitMasks
import Vive.Core.Optimize.IndexedAccess
import Vive.Core.Optimize.Loops.Work

/-! Classify checked callees for package placement and individual call sites. -/
namespace Vive.Core.Optimizer.ImportBody

/-- A package already has a procedure index. Share its recheck context across
    units, constructing it only when a call actually changes. -/
structure Sources where
  records : List Record
  procs : Std.HashMap String CheckedProc
  never : Thunk (Std.HashSet String)

def Sources.build (p : Checked) (byName : Std.HashMap String CheckedProc) : Sources :=
  ⟨p.records, byName, Thunk.mk fun _ => Std.HashSet.ofList <| p.procs.filterMap fun q =>
    if !q.code.isEmpty && !q.code.any (· matches .ret false) then some q.decl.name else none⟩

/-- Substitute a checked insertion when it consumes its item on success
    and returns all inputs on refusal. There is no fresh output, local
    cleanup or independent computation to move into the caller. -/
def insertion? (q : CheckedProc) : Option Op := do
  guard (q.code.size == 3 && !q.decl.cold && q.decl.nativeLeaf.isNone &&
    q.decl.locals.isEmpty && q.implicitForgets.isEmpty)
  let .step op yes no ← q.code[0]? | none
  guard ((q.code[yes]? matches some (.ret true)) && (q.code[no]? matches some (.ret false)))
  let item ← match op with
    | .put _ i | .sput _ _ i => some i
    | _ => none
  guard (q.decl.withExitMasks q.decl.args.length fun kept restored =>
    Analysis.Indexed.all q.decl.args fun i s => s.live && restored s.name && kept s.name == (i != item))
  return op

/-- A pure result expression may inspect fields and lengths or compute an integer.
    A scalar field supplies an operand in either body. Like returning a
    register, selecting the field adds no calculation. -/
private def scalarCost? (args : Array Slot) (op : Op) (allowRefusal : Bool) : Option Nat := do
  if op matches .cmp .. | .boolEq .. then return 1
  let dst ← match op with
    | .divmod q r .. => if allowRefusal && !(args[r]?).any (·.live) then some q else none
    | .len d _ | .set d _ | .bin _ d .. | .select _ d .. | .countZeros _ d _
    | .scalar d (.boolSet _) | .scalar d (.boolXor ..) | .scalar d (.wordOfBool _)
    | .scalar d (.integer ..) | .scalar d (.octetOfWord _)
    | .scalar d (.copy _) | .scalar d (.project ..) => some d
    | _ => none
  let formal := args[dst]?
  guard (!formal.any (·.live))
  if op.mayFail then
    guard allowRefusal
    match op with
    | .scalar _ (.integer f ..) => guard (f.fn matches .cast | .add | .sub | .mul | .neg)
    | .divmod .. | .scalar _ (.octetOfWord _) => pure ()
    | _ => none
    return Loops.Work.units {arithmetic := 1, branches := 1}
  -- A literal in a fresh slot is available directly to the later
  -- comparison or result. Its placement adds no arithmetic.
  if op matches .scalar _ (.project ..) | .scalar _ (.boolSet _) | .set _ (.lit _) then return 0
  if formal.isSome && (op matches .set _ (.reg _) | .scalar _ (.copy _)) then return 0
  return 1

/-- The indirect caller passes each word or record in a slot. An additional
    result needs an address, a store and a load. Compare the longest
    scalar path with this cost. Including the callee's input loads and
    first result store gives a budget for all copied work across arms.
    Forward edges let us count each reachable step once at a join. -/
private def scalarBody (p : CheckedProc) (allowRefusal : Bool) (sites : Nat := 1) : Bool := Id.run do
  if p.decl.cold || p.decl.nativeLeaf.isSome || p.code.isEmpty then return false
  let args := p.decl.args.toArray
  let count := args.countP (!·.live)
  if count == 0 && !allowRefusal then return false
  let extra := count - 1
  let recordInput := fun (s : Slot) => s.live && (s.ty.referent matches .named ..)
  let inputs := args.countP (fun s => (s.live && s.ty == .word) || recordInput s)
  let budget := sites * Loops.Work.units {calls := 1, arithmetic := extra, loads := extra, stores := extra + inputs}
  -- A native caller receives the first result through a slot. Only a
  -- successful path can eliminate that store. Keep the total budget.
  let firstStore := Loops.Work.units {stores := if allowRefusal then min 1 count else 0}
  let mut space := budget + Loops.Work.units {loads := args.size - count, stores := min 1 count}
  -- Zero denotes an unreachable instruction. Other entries hold cost + 1.
  let mut costs := (Array.replicate p.code.size 0).set! 0 1
  let mut succeeds := false
  let mut refuses := false
  let mut needsStore := false
  for h : pc in [:p.code.size] do
    let spent := costs[pc]!
    if spent == 0 then continue
    let mut cost := 0
    let mut targets := []
    match p.code[pc] with
    | .ret true =>
      succeeds := true
      continue
    | .ret false =>
      if !allowRefusal || spent > budget + 1 then return false
      refuses := true
      continue
    | .jump target => targets := [target]
    | .step op yes no =>
      let some charge := scalarCost? args op allowRefusal | return false
      cost := charge
      targets := if op.mayFail then [yes,no] else [yes]
    | _ => return false
    let next := spent + cost
    if cost > space then return false
    if next > budget + 1 then
      if next > budget + 1 + firstStore then return false
      needsStore := true
    space := space - cost
    for target in targets do
      if target ≤ pc then return false
      costs := costs.modify target (max next)
  if !succeeds || (count == 0 && !refuses) then return false
  let direct (s : Slot) := s.ty.isScalar || (s.live && (s.ty.isWindow || s.ty matches .slice _))
  let publishAll := refuses || !allowRefusal
  let slots := p.decl.slots
  -- A total worker can often be priced without reading either exit.
  if !needsStore && !publishAll && slots.all direct then return true
  return p.decl.withExitMask true args.size fun kept =>
    (!needsStore || args.any (fun s => !s.live && kept s.name)) &&
    (!publishAll || args.all (fun s => kept s.name)) &&
    (!refuses || p.decl.withExitMask false args.size fun restored =>
      args.all fun s => restored s.name == s.live) &&
    slots.all (fun s => direct s || (recordInput s && kept s.name))

/-- In a shared native unit the caller can also use the success or refusal
    of a small calculation. Its inputs survive both outcomes and its fresh
    results are available on success. No operand or call edge is rewritten. -/
def scalarWorker (p : CheckedProc) : Bool := scalarBody p true

/-- A caller can share one pure word expression across its references.
    Compare the body size with the total cost of passing the call frames. -/
def sharedExpression (p : CheckedProc) (sites : Nat) : Bool :=
  p.decl.args.countP (!·.live) == 1 && p.decl.slots.all (·.ty == .word) &&
    scalarBody p false sites

inductive Leaf where
  | table (data : WordTable)
  | insertion (op : Op)
  | body (work : Nat) (accesses : Array Access)

/-- A qualifying leaf uses scalar temporaries and caller-owned views. A new
    frame introduces no cleanup, address identity or grant transfer. -/
private def portable (q : CheckedProc) : Bool :=
  q.decl.nativeLeaf.isNone && q.decl.locals.all (fun s => s.ty.isScalar && s.placeHome.isNone && s.byteSource.isNone) &&
    q.decl.args.all (fun a => a.ty.isScalar || a.ty.isByteView) && q.code.all fun
      | .ret _ | .jump _ => true
      | .step op .. => match op with
        | .byteLoad .. | .byteStore .. | .set .. | .len .. | .cmp .. | .bin .. | .select .. => true
        | _ => false
      | _ => false

/-- Keep only accesses whose index is a literal or an original input.
    Register indices name the original formal slots. -/
private def accessedInputs (q : CheckedProc) : Array Access := Id.run do
  let mut accesses := #[]
  for h : i in [:q.code.size] do
    let some a := Access.atInstr q.code[i] | continue
    match a.index with
    | .lit _ => accesses := accesses.push a
    | .reg j =>
      let some (.input formal) := q.graph.valueAt? i j | continue
      accesses := accesses.push {a with index := .reg formal}
  return accesses

/-- Classify a body independently of the caller's argument slots and access proofs. -/
def leaf? (q : CheckedProc) (table? : CheckedProc → Option WordTable) : Option Leaf := do
  if let some table := table? q then return .table table
  if let some op := insertion? q then return .insertion op
  guard (portable q)
  let accesses := accessedInputs q
  if accesses.isEmpty then
    guard (q.code.size ≤ ({} : Loops.Prices).call + 1 && scalarBody q false)
  return .body (q.code.countP fun ins => ins matches .step ..) accesses

end Vive.Core.Optimizer.ImportBody
