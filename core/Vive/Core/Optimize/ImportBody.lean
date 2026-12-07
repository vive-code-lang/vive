-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Callees
import Vive.Core.SSA.Build
import Vive.Core.Difference.Plan
import Vive.Core.Check.Flow
import Vive.Core.ValueInputs
import Vive.Core.StoredWordPlan
import Vive.Core.Optimize.Loops.Pricing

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

/-- A total scalar step can write scratch or a fresh result. -/
private def publishes (p : CheckedProc) (op : Op) : Bool :=
  match op with
  | .len d _ | .set d _ | .bin _ d .. | .select _ d .. | .countZeros _ d _
  | .scalar d (.integer ..) | .scalar d (.copy _) =>
    !op.mayFail && !p.decl.args[d]?.any (·.live)
  | _ => false

/-- Charge along each reachable path. Both comparison arms must fit
    the remaining budget. A forward jump issues no scalar operation. -/
private def scalarPath (p : CheckedProc) (pc budget : Nat) : Bool :=
  if h : pc < p.code.size then
    match p.code[pc] with
    | .ret ok => ok
    | .jump target => if pc < target then scalarPath p target budget else false
    | .step op yes no =>
      match budget with
      | 0 => false
      | rest+1 => match op with
        | .cmp .. | .boolEq .. => scalarPath p yes rest && scalarPath p no rest
        | _ => publishes p op && scalarPath p yes rest
    | _ => false
  else false
termination_by (budget,p.code.size - pc)
decreasing_by all_goals simp_wf <;> omega

/-- Exporting a single scalar expression can cost as much as computing it.
    Reading the length of a live view charges one scalar operation. -/
def scalarExpression (p : CheckedProc) : Bool :=
  !p.decl.cold && p.decl.nativeLeaf.isNone &&
  scalarPath p 0 ({} : Loops.Prices).call &&
  p.decl.args.countP (!·.live) == 1 && p.decl.slots.all fun s =>
    s.ty.isScalar || (s.live && (s.ty.isWindow || s.ty matches .slice _))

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

/-- Project an accessed formal's extent and its incoming index onto a caller.
    This query only selects imports. The ordinary optimizer must establish
    bounds again on the composed checked graph before omitting a test. -/
private def demands (q : CheckedProc) (pc : Nat) (args : Array Nat) : Array GapPlan.Demand := Id.run do
  let mut out := #[]
  for h : i in [:q.code.size] do
    let some a := Access.atInstr q.code[i] | continue
    let some view := args[a.owner]? | continue
    let index ← match a.index with
      | .lit n => pure (.lit n : Core.Arg)
      | .reg j => do
        let some (.input f) := q.graph.valueAt? i j | continue
        let some actual := args[f]? | continue
        pure (.reg actual)
    out := out.push (.indexed pc view index a.width)
  return out

private structure Site where
  pc : Nat
  callee : CheckedProc
  args : Array Nat
  yes : Nat
  no : Nat
  queries : Array GapPlan.Demand

/-- The caller immediately publishes and clears a fresh temporary.
    Reuse the destination only when every write to the result ends the
    callee. Earlier steps then see the original arguments even if they
    name that destination. Leave both continuations intact for other edges. -/
private def Site.publish? (site : Site) (caller : CheckedProc) : Option Site := do
  let .step (.set dst (.reg tmp)) clear _ ← caller.code[site.yes]? | none
  let .step (.clear discarded) .. ← caller.code[clear]? | none
  let formal ← site.callee.decl.args.findIdx? (!·.live)
  guard (tmp == discarded && site.args[formal]? == some tmp &&
    (Check.slotAt caller.decl dst).ty == .word)
  guard (site.callee.code.all fun
    | .step op yes _ => Range.preservesSlot formal op ||
      (site.callee.code[yes]? matches some (.ret true))
    | _ => true)
  return {site with args := site.args.set! formal dst, yes := clear}

/-- Fold a pure in-place table read when the caller already knows its
    input. Refusal preserves the slot, just as the checked lookup does. -/
def constantRead? (p : CheckedProc) (table : WordTable) (pc : Nat)
    (args : List Nat) (yes no : Nat) : Option Instr := do
  let [dst] := args | none
  let .literal index ← p.graph.valueAt? pc dst | none
  return match table.words[index.toNat]? with
    | some value => .step (.set dst (.lit value)) yes yes
    | none => .jump no

private def collect (p : Sources) (caller : CheckedProc) (external : CheckedProc → Bool)
    (table? : CheckedProc → Option WordTable) : Array Instr × List String × Array Site := Id.run do
  let uses := Thunk.mk fun _ => scalarUses caller
  let mut sites := #[]
  let mut code := caller.code
  let mut imported := []
  for h : pc in [:caller.code.size] do
    let .step (.call n [] args []) yes no := caller.code[pc] | continue
    let some q := p.procs[n]? | continue
    if external q then continue
    if let some table := table? q then
      if let some read := constantRead? caller table pc args yes no then
        code := code.set! pc read
        imported := n :: imported
      continue
    let insert := insertion? q
    unless insert.isSome || portable q do continue
    unless args.Nodup && (args.zip q.decl.args).all (fun (i,s) => (Check.slotAt caller.decl i).ty == s.ty) do continue
    if let some op := insert then
      code := code.set! pc (.step (remap op args.toArray) yes no)
      imported := n :: imported
      continue
    let queries := demands q pc args.toArray
    -- An interior byte access can pay for a larger leaf. Without one,
    -- only a small total expression used by a check or comparison is eligible.
    if queries.isEmpty then
      unless !caller.decl.cold && q.code.size ≤ ({} : Loops.Prices).call + 1 &&
        scalarExpression q && q.decl.args.all (q.decl.liveOnExit true) do continue
      let (stores,tests) := uses.get
      unless stores.contains pc do
        let some output := q.decl.args.findIdx? (!·.live) | continue
        let slot := args[output]!
        -- A total call can send both exits to the same block. Its fresh
        -- output then appears as a parameter joining success with vacancy.
        unless tests.contains (.result pc slot true) ||
          (yes == no && tests.contains (.param yes slot)) do continue
    sites := sites.push (⟨pc,q,args.toArray,yes,no,queries⟩ : Site)
  return (code,imported,sites)

/-- Keep failure and success continuations separate. Rechecking the composed
    frame also accounts for partial writes and independently live caller owners. -/
def atCalls (p : Sources) (caller : CheckedProc) (external : CheckedProc → Bool := fun _ => false)
    (table? : CheckedProc → Option WordTable := fun _ => none) : CheckedProc × List String := Id.run do
  let (initial,replaced,sites) := collect p caller external table?
  let mut code := initial
  let mut imported := replaced
  if sites.isEmpty && imported.isEmpty then return (caller,[])
  let proof := GapPlan.analyze caller (sites.flatMap (·.queries))
  let mut lines := #[]
  let mut locals := caller.decl.locals.toArray
  for site in sites do
    let saved := site.queries.countP proof.proves
    -- Price one shared call and each removed guard against the leaf's work.
    let work := site.callee.code.countP fun ins => ins matches .step ..
    unless site.queries.isEmpty || (saved > 0 && work ≤ site.args.size + saved) do continue
    let site := if site.queries.isEmpty then (site.publish? caller).getD site else site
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
