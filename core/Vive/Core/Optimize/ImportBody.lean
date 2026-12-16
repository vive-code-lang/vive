-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unique
import Vive.Analysis.Zipped
import Vive.Core.IR.BodyFlow
import Vive.Core.SSA.Build
import Vive.Core.Difference.Plan
import Vive.Core.Check.Flow
import Vive.Core.ValueInputs
import Vive.Core.DeferredIndex
import Vive.Core.Parallel.Site
import Vive.Core.StoredWord.Transfer
import Vive.Core.Optimize.ImportBody.Callees
import Vive.Core.Optimize.TableScans.Lookup

/-! Select imports at each call site and recheck the combined frame. -/
namespace Vive.Core.Optimizer.ImportBody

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
    let (known,next) := seen.containsThenInsert pc
    seen := next
    if known then continue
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

private def collect (p : Sources) (caller : CheckedProc) (first : Nat) (slots : Thunk (Array Slot))
    (external : CheckedProc → Bool) (table? : CheckedProc → Option WordTable) :
    Array Instr × List String × Array Site := Id.run do
  let arms := deferredIndex fun _ => Parallel.workerCalls caller
  let uses := deferredIndex fun _ => scalarUses caller
  let mut leaves : Std.HashMap String (Option (CheckedProc × Leaf)) := {}
  let mut sites := #[]
  let mut code := caller.code
  let mut imported := []
  for h : pc in [first:caller.code.size] do
    let .step (.call n [] args []) yes no := caller.code[pc] | continue
    let candidate ← match leaves[n]? with
      | some known => pure known
      | none => do
        let found := p.procs[n]?.bind fun q =>
          if external q then none else (leaf? q table?).map (q,·)
        leaves := leaves.insert n found
        pure found
    let some (q,leaf) := candidate | continue
    if arms.get.contains pc then continue
    let accepts (lengths : Bool) := allDistinct args && Analysis.Zipped.all args q.decl.args fun i s =>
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
          let untested := Analysis.Zipped.all args q.decl.args fun slot formal =>
            formal.live || !(tests.contains (.result pc slot true) ||
              (yes == no && tests.contains (.param yes slot)))
          if untested then continue
      sites := sites.push (⟨pc,q,actuals,yes,no,queries,work⟩ : Site)
  return (code,imported,sites)

/-- Keep failure and success continuations separate. Rechecking the composed
    frame also accounts for partial writes and independently live caller owners. -/
def atCalls (p : Sources) (caller : CheckedProc) (external : CheckedProc → Bool := fun _ => false)
    (table? : CheckedProc → Option WordTable := fun _ => none) : CheckedProc × List String := Id.run do
  let some first := caller.code.findIdx? (· matches .step (.call ..) ..) | return (caller,[])
  let slots := caller.decl.indexedSlots
  let (initial,replaced,sites) := collect p caller first slots external table?
  let mut code := initial
  let mut imported := replaced
  if sites.isEmpty && imported.isEmpty then return (caller,[])
  let proof := GapPlan.analyze caller (sites.flatMap (·.queries))
  let mut lines := #[]
  let count := caller.decl.args.length
  let mut locals := caller.decl.locals.toArray
  for site in sites do
    let saved := site.queries.countP proof.proves
    -- Price one shared call and each removed guard against the leaf's work.
    unless site.queries.isEmpty || (saved > 0 && site.work ≤ site.args.size + saved) do continue
    let site := if site.queries.isEmpty then (site.publish? caller slots.get).getD site else site
    let start := code.size
    let mut homes := site.args
    for s in site.callee.decl.locals do
      let home := count + locals.size
      homes := homes.push home
      locals := locals.push {s with name := s!"(import {home})", binding := none}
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
  return ({CheckedProc.ofFrame decl code unwind occupied caller.graph.calls with implicitForgets := forgets}, Analysis.unique imported)

end Vive.Core.Optimizer.ImportBody
