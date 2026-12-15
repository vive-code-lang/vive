-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer.Identity
import Vive.Core.DeferredIndex
import Vive.Core.Optimize.Loops.Query
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Incoming.Certificate
import Vive.Core.Optimize.Inputs
import Vive.Core.Optimize.Constants
import Vive.Core.SSA.Retained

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

private structure Call where
  pc : Nat
  target : String
  actuals : Array SSA.Binding
  windows : List (CallRange SSA.Word)
  reached : Extents

@[inline] private def literalTest? : SSA.Instr → Option (Cmp × SSA.Value)
  | .step (.cmp cmp (.use v) (.literal _)) ..
  | .step (.cmp cmp (.literal _) (.use v)) .. => some (cmp,v)
  | _ => none

private def compares (q : CheckedProc) (i : Nat) : Bool :=
  q.graph.sites.any fun site => (literalTest? site.instruction).any (·.2 == .input i)

private structure Names where
  localOnly : Bool := false
  aliases : Thunk SSA.Substitution
  parameters : Thunk SSA.Parameter.Index
  atSite : Nat → Nat → Option UInt64 := fun _ _ => none
  wordCalls : WordCalls

private structure Body extends Names where
  calls : Array Call
  tested : Std.HashSet SSA.Value

private def Body.prepare (p : CheckedProc) (retained : InputPlan) (wordCalls : WordCalls) : Option Body := do
  let flow ← p.graph.flow.get.toOption
  let prefixes := deferredIndex fun _ => Incoming.observed p (retained.getD p.decl.name [])
  let mut calls := #[]
  let mut tested : Std.HashSet SSA.Value := {}
  unless flow.calls.isEmpty do
    for h : pc in [:p.graph.sites.size] do
      unless flow.live[pc]! do continue
      let ins := p.graph.sites[pc].instruction
      if let some (.eq,v) := literalTest? ins then tested := tested.insert v
      let .step (.call name types args windows) .. := ins | continue
      guard types.isEmpty
      calls := calls.push ⟨pc,name,args.toArray,windows,(prefixes.get[pc]?).join.getD []⟩
  let hasAliases := !calls.isEmpty && !retained.isEmpty
  let aliases := Thunk.mk fun _ => if hasAliases then p.graph.retainedValues (retained.getD · []) else {}
  return { aliases, parameters := p.graph.joins, wordCalls, calls, tested }

/-- Share one executable-edge analysis across joins and guarded call
    operands. A literal comparison in the callee and an equality test
    in the caller trigger a lookup. The solution at the call site
    determines whether the argument is constant. -/
private def Body.specialize (body : Body) (p : CheckedProc) (retained : InputPlan) (words : Words) : Body :=
  let analysis := deferredIndex fun _ => do
    let mut entry : SSA.Environment := {}
    for h : i in [:words.size] do
      if let some n := words[i] then entry := entry.insert (.input i) n
    Optimizer.WordPropagation.analyze p retained entry
  {body with atSite := fun pc home => do
    let plan ← analysis.get
    let .lit n := plan.valueAt pc (.reg home) | none
    return n}

private abbrev Cache := Query.Cache SSA.Value UInt64

private def read : SSA.Word → Query.Ask Cache UInt64
  | .literal n => pure (some n)
  | .use x => Query.read x
  | .load _ => pure none

/-- Evaluate only the SSA definitions demanded by a call operand or header.
    A provisional unknown cuts cyclic parameters. A parameter's own unchanged
    backedge carries its previous value, so the other edges determine it. -/
private def Names.ask (b : Names) (p : CheckedProc) (inputs : Words) :
    Query.Lookup Cache UInt64 := fun source => do
  let v := match source with
    | .result .. | .param .. => b.aliases.get.resolve source
    | _ => source
  match v with
  | .input i => return .answer (inputs[i]?.join)
  | .literal n => return .answer (some n)
  | _ => pure ()
  Query.memo v do
    match v with
    | .param pc home => do
      let some param := b.parameters.get.byValue[v]? | pure none
      let first :: rest := param.inputs.filter (fun x => b.aliases.get.resolve x != v)
        | pure none
      let mut n ← Query.read first
      for x in rest do
        if n.isNone then break
        let incoming ← Query.read x
        if incoming.isSome && n != incoming then
          return if inputs.isEmpty then none else b.atSite pc home
        n := agreeWord n incoming
      pure n
    | .result pc home true => do
      match p.graph.sites[pc]!.instruction with
      | .step (.scalar d (.integer f a _)) .. =>
        if d.home == home && f.keepsWord then read a else pure none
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
          actuals := actuals.push (← input.elim (pure none) Query.read)
        let outputs := (evaluate actuals).getD #[]
        Query.perform do
          for (arg,i) in args.zipIdx do
            if let .value slot _ (some out) _ := arg then
              if out == .result pc slot true then modify (·.insert out (outputs[i]?.join))
          return (← get)[v]?.join
      | _ => pure none
    | _ => pure none

private def Names.value (b : Names) (p : CheckedProc) (inputs : Words)
    (source : SSA.Value) : StateM Cache (Option UInt64) :=
  Query.run (b.ask p inputs) (fun v => Query.save (b.aliases.get.resolve v))
    (.input source .answer) (strict := false)

private def Call.extents (call : Call) (known : Extents) (retained : List Nat)
    (eval : SSA.Value → StateM Cache (Option UInt64)) : StateM Cache Extents := do
  if call.windows.isEmpty && call.reached.isEmpty && known.isEmpty then return []
  let known := call.reached.foldl (fun out (i,n) => Incoming.extend out i n) known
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

/-- All ordinary calls in one concrete, single-root export. The host root and
    generated resident callbacks start with unknown formals. Other reachable
    procedures are internal workers in this export, independent of their
    visibility in the source module. Re-exporting one as root starts afresh.
    Once reached, a row only loses constants; recursion uses the same meet. -/
def Inputs.build (graph : Checked) (root : String) (retained? : Option InputPlan := none)
    (wordCalls : WordCalls := fun _ => none) (procs := graph.proceduresByName) : Inputs := Id.run do
  let mut pending : List String := []
  let mut queued : Std.HashSet String := {}
  let mut rows : Std.HashMap String Words := {}
  for name in graph.openEntries root do
    if queued.contains name then continue
    queued := queued.insert name
    rows := rows.insert name #[]
    pending := name :: pending
  pending := pending.reverse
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
      let eval := call.actuals.mapIdxM fun i actual => do
        let some v := actual.input? | return none
        let known ← value v
        if known.isSome || !body.tested.contains v then return known
        let some target := procs[call.target]? | return none
        unless compares target i do return none
        return body.atSite call.pc actual.home
      let (incoming, next) := eval.run cache
      cache := next
      let joined := prior.elim incoming (mergeWords · incoming)
      let updated := if joined.any (·.isSome) then joined else #[]
      let infer := call.extents (extents.getD name []) (retained.getD call.target []) value
      let (bounds,next) := infer.run cache
      cache := next
      let common := if prior.isNone then bounds else Incoming.meet old bounds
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
      let localOnly := words.isEmpty && !body.calls.any closedCall
      if localOnly && body.calls.isEmpty then known
      else known.insert name (words,{body.toNames with localOnly})
  return ⟨workers,extents⟩

/-- Scalar arguments common to every invocation in this concrete export.
    These facts apply to SSA inputs, independently of later writes to their homes. -/
def Inputs.arguments (inputs : Inputs) (name : String) : Array (Option UInt64) :=
  (inputs.workers[name]?).map Prod.fst |>.getD #[]

/-- Read the SSA name *currently* in each demanded frame home. A formal's
    entry constant cannot justify a use of a later definition in that home. -/
def Inputs.atHeader (inputs : Inputs) (p : CheckedProc) (region : Region)
    (localOnly := false) : List (Nat × UInt64) := Id.run do
  let some (words,names) := inputs.workers[p.decl.name]? | return []
  -- A single-instruction retry has no separate loop body to specialize.
  if names.localOnly != localOnly || region.first + 1 == region.stop then return []
  if localOnly && !(region.members.any fun pc => p.code[pc]! matches .step (.call ..) ..) then return []
  -- Unwritten formals have no known value without caller inputs.
  let homes := if words.isEmpty then p.graph.values[region.header]! else p.graph.bindingsAt region.header
  let collect : StateM Cache (List (Nat × UInt64)) := homes.toList.filterMapM fun (home,v) => do
    return (← names.value p words v).map (home, ·)
  return collect.run' {}

end Vive.Core.Loops
