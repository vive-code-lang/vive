import Vive.Values.Optimize.WordCircuit
import Vive.Values.Optimize.WordCircuit.Normalize
import Vive.Values.CallSlots

/-! Trace a checked worker on symbolic 32-bit inputs in a bounded mutable
    view. Only concrete branches and offsets can advance. Unsupported effects,
    data-dependent control and unknown high bits leave the original worker. -/
namespace Vive.Values.WordCircuit

structure View where
  start : Nat
  size : Nat
  deriving BEq, Inhabited

inductive Value where
  | vacant
  | word (value : Word)
  | view (value : View)
  deriving Inhabited

abbrev Slots := Array Value

private def wordArg (slots : Slots) : Arg → Option Word
  | .lit n => some (.constant n)
  | .reg i => do
    let .word w := slots[i]! | failure
    return w

private def natural (slots : Slots) (arg : Arg) : Option Nat := do
  let some n := (← wordArg slots arg).exact | failure
  return n.toNat

private def childView (view : View) (start size : Nat) : Option View := do
  guard (start + size ≤ view.size)
  return ⟨if size == 0 then view.start else view.start + start, size⟩

private def cell (slots : Slots) (slot : Nat) (index : Arg) : Option Nat := do
  let .view view := slots[slot]! | failure
  let offset ← natural slots index
  guard (offset + 4 ≤ view.size && (view.start + offset) % 4 == 0)
  return (view.start + offset) / 4

structure Output where
  memory : Array Word
  tableSize : Nat
  table : Option (Array UInt64) := none

private structure Frame where
  proc : CheckedProc
  pc : Nat
  slots : Slots

private structure Caller where
  frame : Frame
  args : List Nat
  parents : List (Nat × View)
  yes : Nat
  no : Nat

private def enter (p : CheckedProc) (args : Slots) : Frame :=
  ⟨p, 0, args ++ Array.replicate p.decl.locals.length .vacant⟩

private def ordinary (p : CheckedProc) : Bool :=
  p.decl.foreignSymbol.isNone && p.decl.tabulate.isNone && p.decl.byteMap.isNone &&
    p.decl.locals.all (·.byteLiteral.isNone)

private def arguments (slots : Slots) (args : List Nat) (windows : List CallWindow) :
    Option (Slots × List (Nat × View)) := do
  let mut values := CallSlots.gather slots args
  let mut parents := []
  for w in windows do
    let .view v := slots[args[w.position]!]! | failure
    let child ← childView v (← natural slots w.start) (← natural slots w.count)
    values := values.set! w.position (.view child)
    parents := (w.position,v) :: parents
  return (values,parents)

private def restore (caller : Caller) (slots : Slots) (ok : Bool) : Frame :=
  let slots := caller.parents.foldl (fun s (i,v) => s.set! i (.view v)) slots
  let saved := CallSlots.restore caller.frame.slots caller.args slots
  {caller.frame with slots := saved, pc := if ok then caller.yes else caller.no}

private def step (data : Output) (slots : Slots) (op : Op) : Build (Bool × Slots × Output) := do
  match op with
  | .set dst arg => return (true,slots.set! dst (.word (← wordArg slots arg)),data)
  | .bin op dst a b =>
    let w ← binary op (← wordArg slots a) (← wordArg slots b)
    return (true,slots.set! dst (.word w),data)
  | .cmp cmp a b =>
    let some x := (← wordArg slots a).exact | failure
    let some y := (← wordArg slots b).exact | failure
    return (cmp.eval x y,slots,data)
  | .byteLoad dst view index .u32be =>
    let i ← cell slots view index
    return (true,slots.set! dst (.word data.memory[i]!),data)
  | .byteStore view index arg .u32be =>
    let i ← cell slots view index
    let w ← wordArg slots arg
    guard w.narrow
    return (true,slots,{data with memory := data.memory.set! i w})
  | .lookup index table =>
    let j ← natural slots (.reg index)
    guard (j < table.words.size)
    let tableData ← match data.table with
      | some first => do
        guard (table.words.size == first.size && first[j]! == table.words[j]!)
        pure data
      | none => do
        guard (table.words.size == data.tableSize && table.words.all (·.toNat < 2^32))
        pure {data with table := some table.words}
    let w ← input (data.memory.size + j)
    return (true,slots.set! index (.word w),tableData)
  | _ => failure

private def trace (p : Std.HashMap String CheckedProc) (root : View) :
    Nat → Frame → List Caller → Output → Build Output
  | 0, _, _, _ => failure
  | fuel+1, f, callers, data => do
    let some op := f.proc.code[f.pc]? | failure
    match op with
    | .fault => failure
    | .ret ok =>
      match callers with
      | [] =>
        guard ok
        let .view result := f.slots[0]! | failure
        guard (result == root)
        return data
      | c :: rest => trace p root fuel (restore c f.slots ok) rest data
    | .jump pc => trace p root fuel {f with pc} callers data
    | .step (.call name [] args windows) yes no =>
      let some callee := p[name]? | failure
      guard (ordinary callee)
      let (values,parents) ← arguments f.slots args windows
      trace p root fuel (enter callee values) (⟨f,args,parents,yes,no⟩ :: callers) data
    | .step op yes no =>
      let (ok,slots,data) ← step data f.slots op
      trace p root fuel {f with pc := if ok then yes else no,slots} callers data

/-- The caller establishes the minimum size of the root view. The trace cannot
    read its length or access any byte outside that prefix. Callees see the
    original view on return even when their argument was a subwindow. -/
private def execute (program : Checked) (proc : CheckedProc) (memory : Array Word)
    (tableSize fuel : Nat) : Build Output := do
  let [arg] := proc.decl.args | failure
  guard (arg.live && arg.ty == .mutbytes)
  guard (ordinary proc)
  let dictionary := program.procs.foldr (fun p m => m.insert p.decl.name p) ({} : Std.HashMap String CheckedProc)
  let root := View.mk 0 (4 * memory.size)
  trace dictionary root fuel (enter proc #[.view root]) [] ⟨memory,tableSize,none⟩

/-- The trace must account for the entire view, including words which the
    library operation leaves alone. Node IDs are shared with the specification. -/
def agrees (actual expected : Array Word) : Bool :=
  actual.all Word.narrow && decide (actual.map Word.low = expected.map Word.low)

/-- Cheaply classify possible word workers before tracing them. The trace
    still checks every operation and compares the entire observable view. -/
def initialWordLoads (proc : CheckedProc) : Nat := Id.run do
  let [arg] := proc.decl.args | return 0
  unless arg.ty == .mutbytes && arg.live && proc.decl.foreignSymbol.isNone do return 0
  let first := proc.code.findIdx fun ins => match ins with
    | .step (.set _ (.lit _)) .. => false
    | _ => true
  let mut words := 0
  for pc in [first:proc.code.size] do
    let .step (.byteLoad _ 0 (.lit pos) .u32be) .. := proc.code[pc]! | break
    unless pos.toNat == 4 * words do break
    words := words + 1
  return words

/-- Match a complete state transformation with an optional table of word
    parameters. A zero table size admits only workers without lookups. -/
private def matchKernel? (program : Checked) (proc : CheckedProc) (cells tableSize fuel : Nat)
    (spec : Array Word → Build (Array Word)) : Option (Option (Array UInt64)) := do
  let build : Build (Option (Array UInt64)) := do
    let mut initial := #[]
    for i in [:cells] do initial := initial.push (← input i)
    let actual ← execute program proc initial tableSize fuel
    guard (tableSize == 0 || actual.table.isSome)
    let expected ← spec initial
    unless agrees actual.memory expected do
      guard (Normalize.equivalent (← get) actual.memory expected)
    return actual.table
  let (table,_) ← build.run {}
  return table

def matchTableKernel? (program : Checked) (proc : CheckedProc) (cells tableSize fuel : Nat)
    (spec : Array Word → Build (Array Word)) : Option (Array UInt64) :=
  (matchKernel? program proc cells tableSize fuel spec).join

def matchesFixedKernel (program : Checked) (proc : CheckedProc) (cells fuel : Nat)
    (spec : Array Word → Build (Array Word)) : Bool :=
  (matchKernel? program proc cells 0 fuel spec).isSome

end Vive.Values.WordCircuit

