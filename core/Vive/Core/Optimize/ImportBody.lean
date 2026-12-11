-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Callees
import Vive.Core.SSA.Build
import Vive.Core.Difference.Plan
import Vive.Core.Check.Flow
import Vive.Core.ValueInputs
import Vive.Core.DeferredIndex
import Vive.Core.StoredWord.Transfer
import Vive.Core.Optimize.Loops.Work
import Vive.Core.Optimize.TableScans.Lookup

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
  guard (q.decl.args.zipIdx.all fun (s,i) =>
    s.live && q.decl.liveOnExit false s && q.decl.liveOnExit true s == (i != item))
  return op

/-- A pure result expression may inspect fields and lengths or compute an integer.
    A scalar field supplies an operand in either body. Like returning a
    register, selecting the field adds no calculation. -/
private def scalarCost? (args : Array Slot) (op : Op) (allowRefusal : Bool) : Option Nat := do
  if op matches .cmp .. | .boolEq .. then return 1
  let dst ← match op with
    | .divmod q r .. => if allowRefusal && !(args[r]?).any (·.live) then some q else none
    | .len d _ | .set d _ | .bin _ d .. | .select _ d .. | .countZeros _ d _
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
  if op matches .scalar _ (.project ..) | .set _ (.lit _) then return 0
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
  let retained := Thunk.mk fun _ => Std.HashSet.ofList p.decl.yes
  if needsStore then
    let names := retained.get
    unless args.any (fun s => !s.live && names.contains s.name) do return false
  if refuses || !allowRefusal then
    let returned := retained.get
    unless args.all (fun s => returned.contains s.name) do return false
  if refuses then
    let restored := Std.HashSet.ofList p.decl.no
    unless args.all (fun s => restored.contains s.name == s.live) do return false
  return p.decl.slots.all fun s =>
    s.ty.isScalar || (s.live && (s.ty.isWindow || s.ty matches .slice _)) ||
      (recordInput s && retained.get.contains s.name)

private def scalarExpression (p : CheckedProc) : Bool := scalarBody p false

/-- In a shared native unit the caller can also use the success or refusal
    of a small calculation. Its inputs survive both outcomes and its fresh
    results are available on success. No operand or call edge is rewritten. -/
def scalarWorker (p : CheckedProc) : Bool := scalarBody p true

/-- A caller can share one pure word expression across its references.
    Compare the body size with the total cost of passing the call frames. -/
def sharedExpression (p : CheckedProc) (sites : Nat) : Bool :=
  p.decl.args.countP (!·.live) == 1 && p.decl.slots.all (·.ty == .word) &&
    scalarBody p false sites

/-- Follow the inputs of narrow stores and collect words tested directly.
    The usual analyses must still prove any check on the composed graph. -/
private def scalarUses (q : CheckedProc) : Std.HashSet Nat × Std.HashSet SSA.Value := Id.run do
  let mut tests := {}
  let mut work := []
  for site in q.graph.sites do
    match site.instruction with
    | .step (.cmp _ a b) .. | .step (.select _ _ a b ..) .. =>
      for operand in [a,b] do
        if let .use value := operand then tests := tests.insert value
    | _ => pure ()
    if let .step (.byteStore _ _ value layout) .. := site.instruction then
      if layout.bytes == 8 then continue
      -- A truncated word can fit independently of the producer.
      let .use (.result pc _ true) := value | continue
      if let .step op .. := q.code[pc]! then
        if (StoredWord.learned (.unknown 0) op true).any (·.2 ≤ layout.maxValue.toNat) then continue
      work := value :: work
  let mut seen : Std.HashSet Nat := {}
  let mut result := {}
  while !work.isEmpty do
    let value :: rest := work | break
    work := rest
    let .use (.result pc _ true) := value | continue
    if seen.contains pc then continue
    seen := seen.insert pc
    match q.graph.sites[pc]!.instruction with
    | .step (.call ..) .. => result := result.insert pc
    | .step (.set _ a) .. => work := a :: work
    | .step (.bin _ _ a b) .. | .step (.select _ _ _ _ a b) .. =>
      work := a :: b :: work
    | _ => pure ()
  return (result,tests)

private def remap (op : Op) (homes : Array Nat) : Op :=
  op.mapOperands (fun _ i => homes[i]!) fun
    | .lit n => .lit n | .reg i => .reg homes[i]!

private inductive Leaf where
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

private def leaf? (q : CheckedProc) (table? : CheckedProc → Option WordTable) : Option Leaf := do
  if let some table := table? q then return .table table
  if let some op := insertion? q then return .insertion op
  guard (portable q)
  let accesses := accessedInputs q
  if accesses.isEmpty then
    guard (q.code.size ≤ ({} : Loops.Prices).call + 1 && scalarExpression q)
  return .body (q.code.countP fun ins => ins matches .step ..) accesses

/-- A projection selects imports only. The optimizer must establish bounds
    again on the composed checked graph before omitting a test. -/
private def demands (accesses : Array Access) (pc : Nat) (args : Array Nat) : Array GapPlan.Demand :=
  accesses.filterMap fun a => do
    let view ← args[a.owner]?
    let index ← match a.index with
      | .lit n => some (.lit n : Arg)
      | .reg j => args[j]?.map (.reg ·)
    return .indexed pc view index a.width

private structure Site where
  pc : Nat
  callee : CheckedProc
  args : Array Nat
  yes : Nat
  no : Nat
  queries : Array GapPlan.Demand
  work : Nat

/-- The caller immediately publishes and clears a fresh temporary.
    Reuse the destination only when every write to the result ends the
    callee. Earlier steps then see the original arguments even if they
    name that destination. Leave both continuations intact for other edges. -/
private def Site.publish? (site : Site) (caller : CheckedProc) (slots : Array Slot) : Option Site := do
  let .step (.set dst (.reg tmp)) clear _ ← caller.code[site.yes]? | none
  let .step (.clear discarded) .. ← caller.code[clear]? | none
  let formal ← site.callee.decl.args.findIdx? (!·.live)
  guard (tmp == discarded && site.args[formal]? == some tmp &&
    slots[dst]!.ty == .word)
  guard (site.callee.code.all fun
    | .step op yes _ => Range.preservesSlot formal op ||
      (site.callee.code[yes]? matches some (.ret true))
    | _ => true)
  return {site with args := site.args.set! formal dst, yes := clear}

private def collect (p : Sources) (caller : CheckedProc) (slots : Thunk (Array Slot)) (external : CheckedProc → Bool)
    (table? : CheckedProc → Option WordTable) : Array Instr × List String × Array Site := Id.run do
  let uses := deferredIndex fun _ => scalarUses caller
  let mut leaves : Std.HashMap String (Option (CheckedProc × Leaf)) := {}
  let mut sites := #[]
  let mut code := caller.code
  let mut imported := []
  for h : pc in [:caller.code.size] do
    let .step (.call n [] args []) yes no := caller.code[pc] | continue
    let candidate ← match leaves[n]? with
      | some known => pure known
      | none => do
        let found := p.procs[n]?.bind fun q =>
          if external q then none else (leaf? q table?).map (q,·)
        leaves := leaves.insert n found
        pure found
    let some (q,leaf) := candidate | continue
    let accepts (lengths : Bool) := args.Nodup && (args.zip q.decl.args).all fun (i,s) =>
      let ty := slots.get[i]!.ty
      ty == s.ty || (lengths && s.live && ty == .mutbytes && s.ty == .bytes)
    match leaf with
    | .table table =>
      if let some read := TableScans.constantRead? caller table pc args yes no then
        code := code.set! pc read
        imported := n :: imported
    | .insertion op =>
      unless accepts false do continue
      code := code.set! pc (.step (remap op args.toArray) yes no)
      imported := n :: imported
    | .body work accesses =>
      let actuals := args.toArray
      let queries := demands accesses pc actuals
      -- Only the total scalar-expression path can borrow a writable byte
      -- view for a retained length input. Access imports keep exact types.
      unless accepts queries.isEmpty do continue
      -- An interior byte access can pay for a larger leaf. Without one,
      -- only a small total expression used by a check or comparison is eligible.
      if queries.isEmpty then
        unless !caller.decl.cold && accesses.isEmpty do continue
        let (stores,tests) := uses.get
        unless stores.contains pc do
          -- A fresh result can join vacancy at a common exit block.
          let tested := (args.zip q.decl.args).any fun (slot,formal) =>
            !formal.live && (tests.contains (.result pc slot true) ||
              (yes == no && tests.contains (.param yes slot)))
          unless tested do continue
      sites := sites.push (⟨pc,q,actuals,yes,no,queries,work⟩ : Site)
  return (code,imported,sites)

/-- Keep failure and success continuations separate. Rechecking the composed
    frame also accounts for partial writes and independently live caller owners. -/
def atCalls (p : Sources) (caller : CheckedProc) (external : CheckedProc → Bool := fun _ => false)
    (table? : CheckedProc → Option WordTable := fun _ => none) : CheckedProc × List String := Id.run do
  let slots := caller.decl.indexedSlots
  let (initial,replaced,sites) := collect p caller slots external table?
  let mut code := initial
  let mut imported := replaced
  if sites.isEmpty && imported.isEmpty then return (caller,[])
  let proof := GapPlan.analyze caller (sites.flatMap (·.queries))
  let mut lines := #[]
  let mut locals := caller.decl.locals.toArray
  for site in sites do
    let saved := site.queries.countP proof.proves
    -- Price one shared call and each removed guard against the leaf's work.
    unless site.queries.isEmpty || (saved > 0 && site.work ≤ site.args.size + saved) do continue
    let site := if site.queries.isEmpty then (site.publish? caller slots.get).getD site else site
    let start := code.size
    let base := caller.decl.args.length + locals.size
    let homes := site.args ++ (List.range' base site.callee.decl.locals.length).toArray
    for (s,i) in site.callee.decl.locals.zipIdx do
      locals := locals.push {s with name := s!"(import {base+i})", binding := none}
    code := code.set! site.pc (.jump start)
    for ins in site.callee.code do
      let next := match ins with
        | .step op yes no => .step (remap op homes) (yes+start) (no+start)
        | .ret yes => .jump (if yes then site.yes else site.no)
        | .jump j => .jump (start+j)
        | .fault => .fault
      code := code.push next
    for l in site.callee.decl.body do
      lines := lines.push ({location := l.location, content := .text []} : Line)
    imported := site.callee.decl.name :: imported
  if imported.isEmpty then return (caller,[])
  let decl := {caller.decl with body := caller.decl.body ++ lines.toList, locals := locals.toList}
  -- Imported leaves introduce no calls. A frame needs only its direct
  -- signatures for occupancy and loans, even in a large package.
  let .ok calls := caller.callSites | return (caller,[])
  let program : Program := {records := p.records, procs := calls.filterMap fun (n,_) => p.procs[n]?.map (·.decl)}
  let .ok (unwind,occupied,forgets) := Check.flow program (ValueInputs.bodyScope decl) code p.never.get | return (caller,[])
  return ({CheckedProc.ofFrame decl code unwind occupied caller.graph.calls with implicitForgets := forgets}, imported.eraseDups)

end Vive.Core.Optimizer.ImportBody
