-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Info
import Vive.Analysis.Flow
import Vive.Core.Optimize.Inputs
import Vive.Core.Optimize.Constants
import Vive.Core.SSA.Substitution

namespace Vive.Core.Loops

private abbrev Words := Array (Option UInt64)

/-- A checked helper may compute several word results from one set of
    constant actuals. The caller supplies the evaluator used by its pipeline. -/
abbrev WordCalls := String → Option (Array (Option UInt64) → Option (Array (Option UInt64)))

/-- A word remains known only when both incoming executions agree. -/
def agreeWord (a b : Option UInt64) := if a == b then a else none

theorem agreeWord_some {a b : Option UInt64} {n : UInt64} :
    agreeWord a b = some n ↔ a = some n ∧ b = some n := by
  by_cases h : a = b
  · subst b; simp [agreeWord]
  · simp [agreeWord, beq_eq_false_iff_ne.mpr h]
    intro ha hb
    exact h (ha.trans hb.symm)

private def mergeWords (before incoming : Words) : Words :=
  if before.isEmpty || incoming.isEmpty then #[]
  else before.mapIdx fun i w => agreeWord w incoming[i]?.join

private theorem mergeWords_some {a b : Words} {i : Nat} {n : UInt64}
    (known : (mergeWords a b)[i]?.join = some n) :
    a[i]?.join = some n ∧ b[i]?.join = some n := by
  unfold mergeWords at known
  split at known
  · simp at known
  · simp only [Array.getElem?_mapIdx] at known
    cases found : a[i]? with
    | none => simp [found] at known
    | some word =>
      simp [found] at known ⊢
      exact agreeWord_some.mp known

/-- Only retained descriptors have a length that is valid throughout a worker.
    A successful window preflight establishes its count even if the callee
    later refuses. Different incoming counts share their shorter prefix. -/
abbrev Extents := List (Nat × Nat)

private def meetExtents (a b : Extents) : Extents :=
  a.filterMap fun (i,n) => (b.lookup i).map fun m => (i,min n m)

private def extend (known : Extents) (i bytes : Nat) : Extents :=
  if bytes ≤ (known.lookup i).getD 0 then known
  else (i,bytes) :: known.filter (fun entry => entry.1 != i)

/-- A caller that already accessed a field has established the entire
    prefix through that field. Keep the old state on a refused access. -/
private def observed (p : CheckedProc) (retained : List Nat) : Array (Option Extents) := Id.run do
  let field := fun (op : Op) => match op with
    | .byteLoad _ i (.lit at_) fmt | .byteStore i (.lit at_) _ fmt =>
      if retained.contains i then some (i,at_.toNat + fmt.bytes) else none
    | _ => none
  unless p.code.any (fun | .step op .. => (field op).isSome | _ => false) do return #[]
  let step := fun (pc : Nat) (known : Extents) =>
    p.code[pc]!.edges known fun op ok =>
      if ok then (field op).elim known (fun (i,n) => extend known i n) else known
  return (Analysis.forward p.code.size [] meetExtents step).getD #[]

private structure Call where
  target : String
  actuals : Array SSA.Binding
  windows : List (CallRange SSA.Word)
  reached : Extents

private structure Names where
  aliases : Thunk SSA.Substitution
  parameters : Thunk (Std.HashMap SSA.Value (List SSA.Value))
  joinWord : Nat → Nat → Option UInt64 := fun _ _ => none
  wordCalls : WordCalls

private structure Body extends Names where
  calls : Array Call

private def Body.prepare (p : CheckedProc) (retained : InputPlan) (wordCalls : WordCalls) : Option Body := do
  let live ← p.graph.flow.get.toOption.map (·.live)
  let prefixes := Thunk.mk fun _ => observed p (retained.getD p.decl.name [])
  let mut calls := #[]
  for h : pc in [:p.graph.sites.size] do
    unless live[pc]! do continue
    let .step (.call name types args windows) .. := p.graph.sites[pc].instruction | continue
    guard types.isEmpty
    calls := calls.push ⟨name,args.toArray,windows,(prefixes.get[pc]?).join.getD []⟩
  let hasAliases := !calls.isEmpty && !retained.isEmpty
  let aliases := Thunk.mk fun _ => if hasAliases then p.graph.retainedValues (retained.getD · []) else {}
  let params := Thunk.mk fun _ => p.graph.parameters.foldl (init := {}) fun ps param =>
    ps.insert param.value param.inputs
  return { aliases, parameters := params, wordCalls, calls }

/-- Different incoming constants may meet on a branch whose direction is
    fixed by the caller. Share the ordinary executable-edge analysis across
    all such joins in this procedure and defer it until a query needs it. -/
private def Body.specialize (body : Body) (p : CheckedProc) (retained : InputPlan) (words : Words) : Body :=
  let analysis := Thunk.mk fun _ => do
    guard (!words.isEmpty)
    let mut entry : SSA.Environment := {}
    for h : i in [:words.size] do
      if let some n := words[i] then entry := entry.insert (.input i) n
    Optimizer.WordPropagation.analyze p retained entry
  {body with joinWord := fun pc home => do
    let plan ← analysis.get
    let .lit n := plan.valueAt pc (.reg home) | none
    return n}

private abbrev Cache := Std.HashMap SSA.Value (Option UInt64)

/-- Evaluate only the SSA definitions demanded by a call operand or header.
    A provisional unknown cuts cyclic parameters. A parameter's own unchanged
    backedge carries its previous value, so the other edges determine it. -/
private partial def Names.value (b : Names) (p : CheckedProc) (inputs : Words)
    (source : SSA.Value) : StateM Cache (Option UInt64) := do
  let v := match source with
    | .result .. | .param .. => b.aliases.get.resolve source
    | _ => source
  match v with
  | .input i => return inputs[i]?.join
  | .literal n => return some n
  | _ => pure ()
  if let some known := (← get)[v]? then return known
  modify (·.insert v none)
  let read := fun (w : SSA.Word) => match w with
    | .literal n => pure (some n)
    | .use x => Names.value b p inputs x
    | .load _ => pure none
  let result ← match v with
    | .param pc home => do
      let first :: rest := (b.parameters.get.getD v []).filter (fun x => b.aliases.get.resolve x != v)
        | pure none
      let mut n ← Names.value b p inputs first
      for x in rest do
        if n.isNone then break
        let incoming ← Names.value b p inputs x
        if incoming.isSome && n != incoming then return b.joinWord pc home
        n := agreeWord n incoming
      pure n
    | .result pc home true => do
      match p.graph.sites[pc]!.instruction with
      | .step (.bin op d a c) .. =>
        let x ← read a
        let y ← read c
        pure (do guard (d.home == home); return op.eval (← x) (← y))
      | .step (.select cmp d a c yes no) .. =>
        if d.home != home then pure none else
        match ← read a, ← read c with
        | some x, some y => read (if cmp.eval x y then yes else no)
        | _, _ => pure (agreeWord (← read yes) (← read no))
      | .step (.countZeros side d a) .. =>
        let n ← read a
        pure (if d.home == home then n.map side.count else none)
      | .step (.call name [] args []) .. => do
        let some evaluate := b.wordCalls name | return none
        if !(args.map SSA.Binding.home).Nodup then return none
        let mut actuals := #[]
        for arg in args do
          let .value _ input .. := arg | return none
          actuals := actuals.push (← input.elim (pure none) (Names.value b p inputs))
        let outputs := (evaluate actuals).getD #[]
        for (arg,i) in args.zipIdx do
          if let .value slot _ (some out) _ := arg then
            if out == .result pc slot true then modify (·.insert out (outputs[i]?.join))
        return (← get)[v]?.join
      | _ => pure none
    | _ => pure none
  modify (·.insert v result)
  return result

private def Call.extents (call : Call) (known : Extents) (retained : List Nat)
    (eval : SSA.Value → StateM Cache (Option UInt64)) : StateM Cache Extents := do
  if call.windows.isEmpty && call.reached.isEmpty && known.isEmpty then return []
  let known := call.reached.foldl (fun out (i,n) => extend out i n) known
  let mut out := []
  for i in retained do
    let n ← match call.windows.find? (·.position == i) with
      | none => pure (known.lookup call.actuals[i]!.home)
      | some w =>
        match w.count with
        | .literal n => pure (some n.toNat)
        | .use v => (·.map UInt64.toNat) <$> eval v
        | .load _ => pure none
    if let some count := n then
      if count > 0 then out := (i,count) :: out
  return out

structure Inputs where
  private workers : Std.HashMap String (Words × Names) := {}
  extents : Std.HashMap String Extents := {}
  deriving Inhabited

abbrev ExtentIndex := Std.HashMap String Extents

/-- Validate the proposed minima on the final frame instructions. A forward
    uses the caller's own minimum only if that position survives validation.
    Every call must justify the bound, including calls on recursive paths. -/
def validateExtents (graph : Checked) (root : String) (inputs : InputPlan) (proposed : ExtentIndex) :
    ExtentIndex := Id.run do
  if proposed.isEmpty then return {}
  let roots := Std.HashSet.ofList (root :: graph.residentEdits.map (·.2.target) ++
    graph.procs.filterMap fun p => p.decl.callback.map (·.1))
  let mut needs : Std.HashMap FormalPlan.Edge (List FormalPlan.Edge) := {}
  for (name,row) in proposed do
    unless roots.contains name do
      for (slot,_) in row do
        if (inputs.getD name []).contains slot then needs := needs.insert (name,slot) []
  for p in graph.procs do
    let name := p.decl.name
    let prefixes := Thunk.mk fun _ => observed p (inputs.getD name [])
    let words := Thunk.mk fun _ => Optimizer.WordPropagation.analyze p inputs
    for h : pc in [:p.code.size] do
      let .step (.call callee _ args windows) .. := p.code[pc] | continue
      for (i,size) in proposed.getD callee [] do
        let key := (callee,i)
        let some prior := needs[key]? | continue
        if let some window := windows.find? (·.position == i) then
          let count : Core.Arg := match window.count with
            | .lit n => .lit n
            | x => words.get.elim x (·.valueAt pc x)
          if let .lit n := count then
            if size ≤ n.toNat then continue
        else if let some view := args[i]? then
          if size ≤ ((prefixes.get[pc]?.join.getD []).lookup view).getD 0 then continue
          if size ≤ ((proposed.getD name []).lookup view).getD 0 then
            needs := needs.insert key ((name,view) :: prior)
            continue
        needs := needs.erase key
  let rules := proposed.toList.map fun (name,row) =>
    (name,row.filterMap fun (i,_) => (needs[(name,i)]?).map (i,·))
  let verified := FormalPlan.index (FormalPlan.solve rules)
  return proposed.map fun name row => row.filter fun (i,_) => (verified.getD name []).contains i

/-- All ordinary calls in one concrete, single-root export. The host root and
    generated resident callbacks start with unknown formals. Other reachable
    procedures are internal workers in this export, independent of their
    visibility in the source module. Re-exporting one as root starts afresh.
    Once reached, a row only loses constants; recursion uses the same meet. -/
def Inputs.build (graph : Checked) (root : String) (retained? : Option InputPlan := none)
    (wordCalls : WordCalls := fun _ => none) : Inputs := Id.run do
  let procs := graph.proceduresByName
  let seeds := (root :: graph.residentEdits.map (·.2.target)).eraseDups
  let mut pending := seeds
  let mut queued := Std.HashSet.ofList seeds
  let mut rows : Std.HashMap String Words := Std.HashMap.ofList (seeds.map (·, #[]))
  let mut bodies : Std.HashMap String Body := {}
  let mut extents : Std.HashMap String Extents := {}
  let retained := match retained? with | some kept => kept | none => InputPlan.analyze graph
  while true do
    let name :: rest := pending | break
    pending := rest
    queued := queued.erase name
    let some proc := procs[name]? | return {}
    if proc.decl.nativeLeaf.isSome then continue
    if proc.decl.isMethod || !proc.decl.params.isEmpty then return {}
    let words := rows.get! name
    if words.isEmpty && proc.graph.flow.get.toOption.any (·.calls.isEmpty) then continue
    let priorBody := bodies[name]?
    let some body := priorBody.orElse (fun _ => Body.prepare proc retained wordCalls) | return {}
    let body := body.specialize proc retained words
    bodies := bodies.insert name body
    let mut cache : Cache := {}
    for call in body.calls do
      if (graph.methods.lookup call.target).isSome then return {}
      let prior := rows[call.target]?
      let old := extents.getD call.target []
      if prior.any (·.isEmpty) && old.isEmpty then continue
      let value := body.toNames.value proc words
      let eval := call.actuals.mapM fun actual => (actual.input?).elim (pure none) value
      let (incoming, next) := eval.run cache
      cache := next
      let joined := prior.elim incoming (mergeWords · incoming)
      let updated := if joined.any (·.isSome) then joined else #[]
      let infer := call.extents (extents.getD name []) (retained.getD call.target []) value
      let (bounds,next) := infer.run cache
      cache := next
      let common := if prior.isNone then bounds else meetExtents old bounds
      if prior != some updated || common != old then
        if common != old then extents := extents.insert call.target common
        rows := rows.insert call.target updated
        unless queued.contains call.target do
          queued := queued.insert call.target
          pending := call.target :: pending
  let workers := rows.fold (init := {}) fun known name words =>
    (bodies[name]?).elim known fun body =>
      let closedCall := fun (c : Call) =>
        c.actuals.all (fun v => !(v.input?).any (· matches .input _)) && (wordCalls c.target).isSome
      if !words.isEmpty || body.calls.any closedCall then known.insert name (words,body.toNames) else known
  return ⟨workers,extents⟩

/-- Scalar arguments common to every invocation in this concrete export.
    These facts apply to SSA inputs, independently of later writes to their homes. -/
def Inputs.arguments (inputs : Inputs) (name : String) : Array (Option UInt64) :=
  (inputs.workers[name]?).map Prod.fst |>.getD #[]

/-- Read the SSA name *currently* in each demanded frame home. A formal's
    entry constant cannot justify a use of a later definition in that home. -/
def Inputs.atHeader (inputs : Inputs) (p : CheckedProc) (region : Region) : List (Nat × UInt64) := Id.run do
  let some (words,names) := inputs.workers[p.decl.name]? | return []
  let homes := p.graph.bindingsAt region.header
  let collect : StateM Cache (List (Nat × UInt64)) := homes.toList.filterMapM fun (home,v) => do
    return (← names.value p words v).map (home, ·)
  return collect.run' {}

end Vive.Core.Loops
