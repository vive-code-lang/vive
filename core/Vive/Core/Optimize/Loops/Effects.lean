-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Inputs
import Vive.Core.Check.CallAccess

namespace Vive.Core.Loops

/-- Payload observations name storage slots. Descriptor changes are separate:
    writing a byte cannot change the extent of its view. Masks in a call
    summary name formal positions, and masks at an instruction name actuals. -/
structure Footprint where
  reads : Nat := 0
  writes : Nat := 0
  descriptors : Nat := 0
  allocation : Bool := false
  release : Bool := false
  ownership : Bool := false
  fpEnvironment : Bool := false
  external : Bool := false
  deriving BEq, Inhabited, Repr

def Footprint.join (a b : Footprint) : Footprint :=
  ⟨a.reads ||| b.reads, a.writes ||| b.writes, a.descriptors ||| b.descriptors,
   a.allocation || b.allocation, a.release || b.release, a.ownership || b.ownership,
   a.fpEnvironment || b.fpEnvironment, a.external || b.external⟩

def Footprint.observable (e : Footprint) :=
  e.allocation || e.release || e.ownership || e.fpEnvironment || e.external

def Footprint.stableExtent (e : Footprint) (slot : Nat) : Bool :=
  !e.external && !e.descriptors.testBit slot

private def bit (i : Nat) : Nat := 1 <<< i

/-- The effects accumulated up to an ordinary return include earlier writes
    even if the final operation refuses. Effects on a faulting or divergent
    prefix also appear in `during`. -/
structure CallSummary where
  success : Option Footprint := none
  refusal : Option Footprint := none
  during : Footprint := {}
  mayFault : Bool := false
  mayDiverge : Bool := false
  deriving Inhabited, Repr

def CallSummary.pure (s : CallSummary) : Bool :=
  !s.during.observable && s.during.reads == 0 && s.during.writes == 0 && s.during.descriptors == 0

def CallSummary.total (s : CallSummary) : Bool :=
  s.success.isSome && s.refusal.isNone && !s.mayFault && !s.mayDiverge

private def unknown (arity : Nat) : CallSummary :=
  let all := bit arity - 1
  let e : Footprint := ⟨all,all,all,true,true,true,true,true⟩
  ⟨some e, some e, e, true, true⟩

/-- Updates to existing payload cells leave the receiver descriptor intact.
    Other operands of an exchange, for example, can receive new descriptors. -/
private def payloadOnly (op : Op) (i : Nat) : Bool := match op with
  | .store s .. | .byteStore s .. | .exchange s .. | .swap s .. | .copyWithin s ..
  | .reverseRange s .. | .copyFromSlice s .. | .smoveWithin s .. | .srotate s ..
  | .bank (.copy s ..) => i == s
  | _ => false

private def primitive (slots : Array Slot) (op : Op) (ok : Bool) : Footprint := Id.run do
  let mut e : Footprint := match op with
    | .alloc .. | .fromWords .. | .init .. | .sinit .. | .reserve .. => { allocation := true }
    | .shrinkTo .. => { allocation := true, release := ok }
    | .releaseEmpty .. => { release := ok }
    | .drop i => { release := ok && slots[i]!.ty.owns }
    | .scalar _ s => { fpEnvironment := s.arithmetic }
    | .protocol .. | .bank .. | .choice | .joinStart | .host ..
    | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => { external := true }
    | _ => {}
  e := op.foldOperands e (fun state role i => Id.run do
    let t := slots[i]!.ty
    if t.isScalar then return state
    let m := bit i
    let mut f := state
    -- Borrowed reads and updates can inspect payload. Treat descriptor-only
    -- reads conservatively here; scalar expressions remain completely pure.
    if role matches .read | .update | .address | .take then f := {f with reads := f.reads ||| m}
    if ok then
      if role == .update then f := {f with writes := f.writes ||| m}
      if (role matches .write | .take | .clear) || (role == .update && !payloadOnly op i) then
        f := {f with descriptors := f.descriptors ||| m}
      if t.owns && ((role matches .take | .clear | .write) ||
          (role == .update && !payloadOnly op i)) then f := {f with ownership := true}
    return f) fun state _ => state
  return e

private def instantiate (e : Footprint) (args : List Nat) (ws : List CallWindow)
    (retained : List Nat) : Footprint := Id.run do
  let mut r := {e with reads := 0, writes := 0, descriptors := 0}
  for (a,j) in args.zipIdx do
    let m := bit a
    if e.reads.testBit j then r := {r with reads := r.reads ||| m}
    if e.writes.testBit j then r := {r with writes := r.writes ||| m}
    if e.descriptors.testBit j && !retained.contains j && !ws.any (·.position == j) then
      r := {r with descriptors := r.descriptors ||| m}
  return r

private abbrev Lookup := String → Nat → CallSummary

private def atOp (lookup : Lookup) (inputs : InputPlan) (slots : Array Slot)
    (op : Op) (exit : SSA.Exit) : Option Footprint :=
  match exit, op with
  | .preflight, .call _ _ _ (_ :: _) => some {}
  | .preflight, _ => none
  | _, .call name _ args ws =>
    let callee := lookup name args.length
    (if exit == .success then callee.success else callee.refusal).map
      (instantiate · args ws (inputs.getD name []))
  | .refusal, _ => if op.canTakeFailure then some (primitive slots op false) else none
  | .success, _ => some (primitive slots op true)

private structure Transfer where
  next : List (Nat × Footprint) := []
  prefixEffects : Footprint := {}
  mayFault : Bool := false
  mayDiverge : Bool := false
  deriving Inhabited

private def transfer (lookup : Lookup) (inputs : InputPlan) (slots : Array Slot) : Instr → Transfer
  | .jump dst => {next := [(dst,{})]}
  | .ret _ => {}
  | .fault => {mayFault := true, prefixEffects := {release := true}}
  | .step op yes no => Id.run do
    let mut next := []
    if let some e := atOp lookup inputs slots op .success then next := (yes,e) :: next
    if let some e := atOp lookup inputs slots op .refusal then next := (no,e) :: next
    if let some e := atOp lookup inputs slots op .preflight then next := (no,e) :: next
    if let .call name _ args ws := op then
      let s := lookup name args.length
      return ⟨next,instantiate s.during args ws (inputs.getD name []),s.mayFault,s.mayDiverge⟩
    let barrier := next.any (·.2.external)
    return {next, mayFault := barrier, mayDiverge := barrier}

/-- Conservative backing origins through moves, projections, aggregation and
    calls. A join retains every possible input allocation; local slot numbers
    are never treated as allocation identities. -/
private def inputRoots (p : CheckedProc) (slots : Array Slot) : Array Nat := Id.run do
  let mut roots := slots.mapIdx fun i s =>
    if i < p.decl.args.length && !s.ty.isScalar && s.live then bit i else
      match s.byteSource with | some (.input j) => bit j | _ => 0
  let mut successors : Array (List Nat) := Array.replicate slots.size []
  for ins in p.code do
    let .step op .. := ins | continue
    let (sources,targets) := op.foldOperands (([],[]) : List Nat × List Nat) (fun (src,dst) role i =>
      if slots[i]!.ty.isScalar then (src,dst) else
        (if role matches .read | .take | .update | .address | .actual then i :: src else src,
         if role matches .write | .update | .actual then i :: dst else dst)) fun acc _ => acc
    for i in sources do
      for j in targets do
        if i != j then successors := successors.modify i (j :: ·)
  let mut work := (List.range slots.size).filter fun i => roots[i]! != 0
  while true do
    let i :: rest := work | break
    work := rest
    for j in successors[i]! do
      let joined := roots[j]! ||| roots[i]!
      if joined != roots[j]! then
        roots := roots.set! j joined
        work := j :: work
  return roots

private def exportFootprint (e : Footprint) (roots : Array Nat) (arity : Nat) : Footprint := Id.run do
  let mut r := {e with reads := 0, writes := 0, descriptors := e.descriptors &&& (bit arity - 1)}
  for h : i in [:roots.size] do
    if e.reads.testBit i then r := {r with reads := r.reads ||| roots[i]}
    if e.writes.testBit i then r := {r with writes := r.writes ||| roots[i]}
  return r

/-- A syntactic cycle can diverge. DFS colors avoid classifying a backwards
    edge in an acyclic source layout as divergence. -/
private def reachable (rows : Array Transfer) : Array Nat × Bool := Id.run do
  let mut colors := Array.replicate rows.size (0 : Nat)
  let mut live := #[]
  let mut cycle := false
  let mut stack := [(0,false)]
  while true do
    let (i,leaving) :: rest := stack | break
    stack := rest
    if leaving then colors := colors.set! i 2
    else if colors[i]! == 1 then cycle := true
    else if colors[i]! == 0 then
      live := live.push i
      colors := colors.set! i 1
      stack := rows[i]!.next.foldl (fun s (j,_) => (j,false) :: s) ((i,true) :: stack)
  return (live,cycle)

/-- A reachable edge contributes to a return if its destination can reach
    that return. Propagating two exit bits visits a block at most twice and
    avoids repeatedly propagating growing memory footprints around a cycle. -/
private def returning (p : CheckedProc) (rows : Array Transfer) (live : Array Nat) : Array Nat := Id.run do
  let mut preds : Array (List Nat) := Array.replicate rows.size []
  let mut ends := Array.replicate rows.size 0
  let mut work := []
  for pc in live do
    for (dst,_) in rows[pc]!.next do preds := preds.modify dst (pc :: ·)
    if let .ret ok := p.code[pc]! then
      ends := ends.set! pc (if ok then 1 else 2)
      work := pc :: work
  while true do
    let pc :: rest := work | break
    work := rest
    for src in preds[pc]! do
      let joined := ends[src]! ||| ends[pc]!
      if joined != ends[src]! then
        ends := ends.set! src joined
        work := src :: work
  return ends

private def summarize (p : CheckedProc) (inputs : InputPlan) (lookup : Lookup) : CallSummary := Id.run do
  if p.decl.foreignSymbol.isSome || p.code.isEmpty then return unknown p.decl.args.length
  let slots := p.decl.slots.toArray
  let rows := p.code.map (transfer lookup inputs slots)
  let (live,cycle) := reachable rows
  let ends := returning p rows live
  let mut yes : Footprint := {}
  let mut no : Footprint := {}
  let mut result : CallSummary := {mayDiverge := cycle}
  for pc in live do
    let row := rows[pc]!
    result := {result with
      during := result.during.join row.prefixEffects
      mayFault := result.mayFault || row.mayFault
      mayDiverge := result.mayDiverge || row.mayDiverge}
    for (dst,e) in row.next do
      result := {result with during := result.during.join e}
      if ends[dst]!.testBit 0 then yes := yes.join e
      if ends[dst]!.testBit 1 then no := no.join e
  let roots := if result.during.reads == 0 && result.during.writes == 0 then #[] else inputRoots p slots
  let formal := (exportFootprint · roots p.decl.args.length)
  return {result with
    success := if ends[0]!.testBit 0 then some (formal yes) else none
    refusal := if ends[0]!.testBit 1 then some (formal no) else none
    during := formal result.during}

private abbrev Summaries := Std.HashMap String (Thunk CallSummary)

/-- Resolve the call graph once. Each thunk holds only its direct callees.
    A recursive dependency gets the conservative summary. -/
private partial def visit (graph : Std.HashMap String CheckedProc) (inputs : InputPlan)
    (active : List String) (name : String) (known : Summaries) : Summaries := Id.run do
  if known.contains name || active.contains name then return known
  let some p := graph[name]? | return known
  let calls := (p.graph.flow.get.toOption.map (·.calls.map Prod.fst)).getD []
  let mut known := known
  let mut deps : List (String × Thunk CallSummary) := []
  for n in calls.eraseDups do
    known := visit graph inputs (name :: active) n known
    if let some callee := known[n]? then deps := (n,callee) :: deps
  let result := Thunk.mk fun _ => summarize p inputs fun n arity =>
    (deps.lookup n).elim (unknown arity) (·.get)
  return known.insert name result

structure EffectPlan where
  private summaries : Thunk Summaries
  private inputs : InputPlan

def EffectPlan.build (graph : Checked) (inputs : InputPlan) : EffectPlan :=
  ⟨Thunk.mk (fun _ =>
    let byName := graph.proceduresByName
    graph.procs.foldl (fun known p => visit byName inputs [] p.decl.name known) {}), inputs⟩

def EffectPlan.summary (plan : EffectPlan) (name : String) (arity := 0) : CallSummary :=
  (plan.summaries.get[name]?).elim (unknown arity) (·.get)

def EffectPlan.onEdge (plan : EffectPlan) (p : CheckedProc) (pc : Nat) (exit : SSA.Exit) : Footprint :=
  match p.code[pc]? with
  | some (.step op ..) => (atOp (fun n k => plan.summary n k) plan.inputs p.decl.slots.toArray op exit).getD {}
  | some .fault => {release := true}
  | _ => {}

/-- Merge the continuing edges once when several views of one loop need a
    stability or interference query. The preflight contributes no changes. -/
def EffectPlan.region (plan : EffectPlan) (p : CheckedProc) (pcs : Array Nat) : Footprint :=
  let slots := p.decl.slots.toArray
  pcs.foldl (init := ({} : Footprint)) fun row (pc : Nat) => match (p.code[pc]? : Option Instr) with
    | some (.step op ..) =>
      [SSA.Exit.success, SSA.Exit.refusal].foldl (init := row) fun found exit =>
        (atOp (fun n k => plan.summary n k) plan.inputs slots op exit).elim found found.join
    | _ => row

def EffectPlan.stableExtent (plan : EffectPlan) (p : CheckedProc) (pcs : Array Nat) (slot : Nat) : Bool :=
  (plan.region p pcs).stableExtent slot

inductive Separation where
  | proved
  | guard (left right : Nat)
  | unknown
  deriving BEq, Inhabited, Repr

structure Window where
  slot : Nat
  range : Option CallWindow := none

/-- A stable formal or an immutable local entry copy names the argument's
    original backing. A projected call restores the saved parent on both exits. -/
private def entryByteRoot (p : CheckedProc) (i : Nat) : Option Nat := do
  let slots := p.decl.slots.toArray
  let slot ← slots[i]?
  guard slot.ty.isByteView
  guard <| p.code.all fun ins => match ins with
    | .step (.call _ _ args ws) .. => args.zipIdx.all fun (a,j) => a != i || ws.any (·.position == j)
    | .step op .. => (primitive slots op true).stableExtent i
    | _ => true
  if i < p.decl.args.length then return i
  let some (.input j) := slot.byteSource | none
  return j

def windowSeparation (p : CheckedProc) (admittedByteLoans : Bool) (a b : Window) : Separation := Id.run do
  unless (p.decl.slots[a.slot]?).any (·.ty.isByteView) && (p.decl.slots[b.slot]?).any (·.ty.isByteView) do
    return .unknown
  if a.slot == b.slot then return if windowsApart a.range b.range then .proved else .unknown
  if let some x := entryByteRoot p a.slot then
    if let some y := entryByteRoot p b.slot then
      if x == y then return if windowsApart a.range b.range then .proved else .unknown
      if admittedByteLoans && (ByteRanges.separateArgs p.decl x y || ByteRanges.separateArgs p.decl y x) then
        return .proved
  return .guard a.slot b.slot

def byteSeparation (p : CheckedProc) (admittedByteLoans : Bool) (left right : Nat) : Separation :=
  windowSeparation p admittedByteLoans ⟨left,none⟩ ⟨right,none⟩

end Vive.Core.Loops
