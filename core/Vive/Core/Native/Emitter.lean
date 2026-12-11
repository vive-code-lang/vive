import Vive.Core.SSA.FloatFacts
import Vive.Core.Optimize.BooleanMasks
import Vive.Core.Optimize.RecordFields.Exchange
import Vive.Core.Optimize.RecordFields.Transfers
import Vive.Core.Optimize.ZeroConstruction
import Vive.Core.Optimize.Initialization.Prefix
import Vive.Core.Optimize.ResultTables
import Vive.Core.Native.Module
import Vive.Core.Native.ByteTable
import Vive.Core.Optimize.FixedScalars
import Vive.Core.Optimize.Workers

/-! Inputs used to render a specialized C worker. -/
namespace Vive.Core.Native

/-- A descriptor issued for a call needs an address only for that call.
    User-opened windows may be reused. A fork needs stable storage through
    the join, beyond the expression that initializes the child frame. -/
def callViews (q : CheckedProc) : Thunk (Std.HashSet Nat) := Thunk.mk fun _ => Id.run do
  let mut views := {}
  for ins in q.code do
    match ins with
    | .step (.host (.shareBytes i _)) .. | .step (.lendOctets i _) .. | .step (.object (.lend i ..)) .. =>
      views := views.insert i
    | .step .joinStart .. => return {}
    | _ => pure ()
  return views

/-- A worker can prepare one private argument frame per repeated call.
    Forwarders carry the frame to the linked call in their second entry. -/
structure BoundCalls where
  forwarding? : Option String := none
  fixed : List Nat := []
  atCall : Std.HashMap Nat String := {}
  parameters : List String := []
  addresses : Std.HashSet Nat := {}
  locals : List String := []

/-- Indexed membership tied to the ordered roles of the selected variant. -/
abbrev SlotIndex (ids : List Nat) := { s : Std.HashSet Nat // s = Std.HashSet.ofList ids }

/-- An initialized local with just its definition and consumer cannot
    have lent its address in between. Implicit frame effects defeat this count. -/
private def operandCounts (p : CheckedProc) : Option (Array Nat) := do
  let mut counts := Array.replicate p.decl.slots.length 0
  for ins in p.code do
    let .step op .. := ins | continue
    guard (!op.implicitFrame)
    counts := op.foldOperands counts (fun ns _ i => ns.modify i (· + 1)) fun ns a =>
      match a with | .reg i => ns.modify i (· + 1) | .lit _ => ns
  return counts

structure Emitter extends Optimizer.Workers.Frame, Module where
  literalBytes : String → Option (String × Nat) := fun _ => none
  borrowedRows : Thunk (Std.HashSet Nat) := Thunk.mk fun _ =>
    if debugInfo.isSome then {} else
      FixedScalars.borrowedRows proc fun name =>
        (rowImage? name).any (fun image => image.complete && image.width?.isNone)
  resultTables : Thunk (ResultTables.Index proc) := Thunk.mk fun _ => ResultTables.plan proc
  bound : BoundCalls := {}
  supplied : SlotIndex valueInputs := ⟨_,rfl⟩
  unchangedFields : Thunk (Std.HashMap Nat (Std.HashSet Nat)) := Thunk.mk fun _ =>
    RecordFields.exchanges proc
  domainRoots : Thunk (Std.HashSet Nat) := Thunk.mk fun _ => SSA.FloatFacts.roots proc.graph
  /-- Index the limits once if a typed access checks the last element. -/
  traversalLimits : Thunk (Std.HashSet SSA.Value) := Thunk.mk fun _ => Id.run do
    let mut limits := {}
    for fact in loops.facts do
      let some trip := fact.trip | continue
      if trip.step > 0 then
        let .reg limit := trip.limit | continue
        if let some v := proc.graph.valueAt? trip.test limit then
          limits := limits.insert v
    return limits
  /-- Producers used by a 32-bit bitwise operation in the same natural loop. -/
  maskProducers : Thunk (Std.HashSet Nat × BooleanMasks.Wanted) := Thunk.mk fun _ => Id.run do
    let mut producers := {}
    let mut joins := {}
    for h : pc in [:proc.code.size] do
      let .step (.bin op _ a b) .. := proc.code[pc] | continue
      let fits := fun x => (storedWords.upper? pc x).any (· < UInt32.size)
      unless LowWord.bitwise32 fits op a b do continue
      let some loop := loops.info.directOwners[pc]?.bind (loops.info.regions[·]?) | continue
      for operand in [a,b] do
        let .reg i := operand | continue
        match proc.graph.valueAt? pc i with
        | some (.result source _ true) => if loop.contains source then producers := producers.insert source
        | some v@(.param source _) => if loop.contains source then joins := joins.insert v
        | _ => pure ()
    return (producers,joins)
  masks : Thunk BooleanMasks.Table := Thunk.mk fun _ => BooleanMasks.choices proc maskProducers.get.2
  operandCounts : Thunk (Option (Array Nat)) := Thunk.mk fun _ => operandCounts proc
  zeroConstructions : Thunk (Std.HashSet Nat) := Thunk.mk fun _ => ZeroConstruction.sites proc
  callViews : Thunk (Std.HashSet Nat) := Native.callViews proc
  writtenPrefixes : Thunk (Std.HashSet Nat) := Thunk.mk fun _ => Initialization.Prefix.sites proc graph.records
  transferReads : Thunk RecordFields.ArraySites := Thunk.mk fun _ => RecordFields.transferReads proc.graph
  slots : Array Slot := proc.decl.slots.toArray
  argumentCount : Nat := proc.decl.args.length
  /-- The saved-slot closure connects both sides of every move and call. -/
  savedBanks : Std.HashSet Nat :=
    if banked then .ofList (frames.saved.getD proc.decl.name []) else {}
  /-- Resolve partitions in parent-before-child slot order. Paths run from
      leaf to root so siblings can share their enclosing path. -/
  fieldHomes : Std.HashMap Nat (Nat × List Nat) := Id.run do
    let mut homes : Std.HashMap Nat (Nat × List Nat) := {}
    for (root,fields) in recordFields do
      for (slot,j) in fields.zipIdx do
        homes := homes.insert slot (root,[j])
    unless proc.decl.locals.any (·.placeHome.isSome) do return homes
    for (s,i) in proc.decl.locals.zipIdx argumentCount do
      if let some (parent,field) := s.placeHome then
        let (root,path) := homes.getD parent (parent,[])
        homes := homes.insert i (root,field :: path)
    return homes
  /-- Fresh partitions publish on their declared exit. A result proven
      safe to forward already occupies the caller's storage. -/
  placeResults : List Nat := Id.run do
    if fieldHomes.isEmpty then return []
    let mut roots : Std.HashSet Nat := {}
    for (_,(root,_)) in fieldHomes do roots := roots.insert root
    return proc.decl.args.zipIdx.filterMap fun (s,i) =>
      if !s.live && roots.contains i && !recordFields.contains i then some i else none
  staged : SlotIndex placeResults := ⟨_,rfl⟩
  /-- Library kernels bottom out in primitive operations and the source loop. -/
  libraryScans : Bool := true
  discardedDivResults : List Nat := []
  copySymbol : String := layout.namePrefix ++ "copy_bounded"
  byteTables : Thunk (Std.HashMap Nat Nat) := Thunk.mk fun _ => ByteTable.plan proc effects.procedure?

def Emitter.tableSize? (e : Emitter) (i : Nat) : Option Nat :=
  if i < e.argumentCount || e.debugInfo.isSome || e.fieldHomes.contains i then none
  else e.byteTables.get[i]?

/-- A capture names the same immutable descriptor as its incoming argument. -/
def Emitter.sharedInput? (e : Emitter) (i : Nat) :=
  if i < e.argumentCount then none else
    match e.slots[i]?.bind (·.byteSource) with
    | some (.input src) => some src
    | _ => none

/-- A composite release is one host operation. Its children share changes,
    and a protected continuation recovers the enclosing controls once. -/
def Emitter.protectDrop (e : Emitter) (ty : Ty) (body : String) : String :=
  if e.fpEnvironment && e.effectfulDrops.any (· ty) then
    "{ vv_ieee_control saved_drop = vv_ieee_save(); " ++ body ++ " vv_ieee_restore(saved_drop); }"
  else body

def Emitter.disposeValue (e : Emitter) (ty : Ty) (place : String) : String :=
  e.protectDrop ty (e.layout.drop ty place)

def Module.protectsWorker (m : Module) (name : String) : Bool :=
  m.controls.elim m.fpEnvironment (·.protectedOnly.contains name)

def Module.controlSymbols (m : Module) : Array String :=
  match m.controls with
  | none => m.localSymbols
  | some c => if c.shared.isEmpty then m.localSymbols else
      m.graph.procs.toArray.map fun q =>
        let name := m.symbol q.decl.name
        if c.shared.contains q.decl.name then protectedSymbol name else name

/-- Each worker is rendered with the module that selected its ABI. -/
structure Lowering extends Module where
  protectedNames : Array String := toModule.controlSymbols
  workerFrames : List Optimizer.Workers.Frame
  copySymbol : String := toModule.helperSymbols "copy_bounded"
  libraryScans : Bool := true

/-- Construct into the next consumer's place. Walk backwards so a pack
    can supply the final field address to its own payload constructor.
    No write crosses an effect. Moves still exchange their slot banks. -/
private def Emitter.constructorHomes (e : Emitter) : Std.HashMap Nat (Nat × List Nat) := Id.run do
  let mut homes := e.fieldHomes
  if e.debugInfo.any (·.stepping) then return homes
  let code := e.proc.code
  unless e.proc.decl.locals.any (fun s => s.ty matches .named .. | .array ..) do return homes
  let mut candidates := []
  for h : pc in [:code.size] do
    let .step op next no := code[pc] | continue
    let some (tmp,fields) := (match op with
      | .inject i _ fs | .pack i fs => some (i,fs)
      | .move src i => some (i,[src])
      | .call _ _ args _ => do
        let some (.step (Operation.move tmp dst) ..) := code[next]? | none
        guard (pc < next && dst ≥ e.argumentCount && e.slots[dst]!.origins.isNone &&
          e.proc.occupancy.size == code.size && !e.proc.occupiedAt pc tmp &&
          (no == next || !e.proc.occupiedAt no tmp) && args.contains tmp)
        return (tmp,args)
      | _ => none) | continue
    unless tmp ≥ e.argumentCount && !e.slots[tmp]!.live &&
      (e.slots[tmp]!.ty matches .named .. | .array ..) do continue
    match code[next]? with
    | some (.step (.move src dst) ..) =>
      if src == tmp && !e.slots[dst]!.live && e.slots[tmp]!.ty == e.slots[dst]!.ty then
        candidates := (pc,tmp,fields,dst,none) :: candidates
    | some (.step (.pack dst fs) ..) =>
      if next == pc+1 && (e.slots[dst]!.ty matches .named ..) then
        if let some field := fs.findIdx? (· == tmp) then
          candidates := (pc,tmp,fields,dst,some field) :: candidates
    | _ => pure ()
  if candidates.isEmpty then return homes
  let mut shared : Std.HashSet Nat := {}
  for (field,(root,_)) in homes do shared := (shared.insert root).insert field
  let some uses := e.operandCounts.get | return homes
  for (pc,tmp,fields,dst,field) in candidates do
    unless uses[tmp]! == 2 && !shared.contains tmp && !shared.contains dst do continue
    -- A callee can write bytes before refusing. Its output can use a
    -- vacant local, but cannot follow a constructor into a published result.
    if code[pc]! matches .step (.call ..) .. then
      if homes.contains dst then continue
    else if field.isNone && dst ≥ e.argumentCount && !homes.contains dst then continue
    let (root,path) := homes.getD dst (dst,[])
    if root == tmp || e.proc.occupiedAt pc root || fields.contains root then continue
    homes := homes.insert tmp (root,field.elim path (· :: path))
  return homes

namespace PrefixHome

abbrev Pairs := Std.HashMap Nat Nat

def handoff (op : Op) (a c : Nat) : Bool :=
  match op with
  | .object (.openPrefix dst src _) | .object (.closePrefix src dst _) => dst == c && src == a
  | _ => false

def touched (op : Op) : List Nat :=
  op.foldOperands [] (fun xs _ i => i :: xs) (fun xs _ => xs)

/-- Require the other home to be vacant, even when a callee is writing
    an output that will remain vacant after refusal. -/
def conflicts (q : CheckedProc) (pairs : Pairs) (pc : Nat) : List Nat :=
  match q.code[pc]? with
  | some (.step op ..) =>
    let ids := (touched op).filter pairs.contains
    let used := Std.HashSet.ofList ids
    ids.filter fun i => pairs[i]?.any fun j =>
      (q.occupiedAt pc j || used.contains j) && !handoff op i j && !handoff op j i
  | _ => []

def blocked (q : CheckedProc) (pairs : Pairs) : Std.HashSet Nat :=
  .ofList ((List.range q.code.size).flatMap (conflicts q pairs))

def compatible (blocked : Std.HashSet Nat) (pairs : Pairs) (a c : Nat) : Bool :=
  pairs[a]? == some c && pairs[c]? == some a && !blocked.contains a && !blocked.contains c

abbrev Homes := Std.HashMap Nat (Nat × List Nat)

def install (q : CheckedProc) (pairs : Pairs) (homes : Homes) (candidates : List (Nat × Nat)) :=
  let exclude := blocked q pairs
  candidates.foldl (fun (map : Homes) (a,c) => if compatible exclude pairs a c then map.insert a (c,[0]) else map) homes

def reserved (homes : Homes) : Std.HashSet Nat :=
  .ofList (homes.toList.flatMap fun (field,(root,_)) => [field,root])

/-- An occupied bit is definite for a non-forgettable unpartitioned local. -/
def fresh (e : Emitter) (used : Std.HashSet Nat) (i : Nat) : Bool :=
  i ≥ e.argumentCount && !used.contains i && !e.slots[i]!.canForget

def candidate? (e : Emitter) (used : Std.HashSet Nat) : Instr → Option (Nat × Nat)
  | .step (.object (.closePrefix dst src _)) .. =>
    if fresh e used dst && fresh e used src then some (dst,src) else none
  | _ => none

def implicitAccess : Instr → Bool
  | .step op .. => op.implicitFrame
  | _ => false

def plan (e : Emitter) (homes : Homes) : Homes :=
  let code := e.proc.code
  if e.debugInfo.isSome || e.proc.occupancy.size != code.size ||
      !e.proc.decl.locals.any (fun s => s.ty matches .arrayPrefix ..) || code.any implicitAccess then homes
  else
    let candidates := (code.filterMap (candidate? e (reserved homes))).toList
    if candidates.isEmpty then homes else
      let pairs := candidates.foldl (fun (map : Pairs) (a,c) => (map.insert a c).insert c a) {}
      install e.proc pairs homes candidates

end PrefixHome

def Lowering.emitter (l : Lowering) (frame : Optimizer.Workers.Frame) : Emitter :=
  let strict := l.protectsWorker frame.proc.decl.name
  let symbols := if strict then l.protectedNames else l.localSymbols
  let m := {l.toModule with fpEnvironment := strict, admittedFP := strict && l.admittedFP, localSymbols := symbols}
  let e : Emitter := {toModule := m, toFrame := frame, libraryScans := l.libraryScans, copySymbol := l.copySymbol}
  {e with fieldHomes := PrefixHome.plan e e.constructorHomes}

end Vive.Core.Native
