-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Structural
import Vive.Core.SSA.Build
import Vive.Core.Check.Admission
import Vive.Core.Check.Continuation
import Vive.Core.Check.Dispatch
import Vive.Core.Check.Flow
import Vive.Core.Check.LoanLiveness
import Vive.Core.Check.PlaceOperands.Lower
import Vive.Core.Check.MatchCalls
import Vive.Core.Check.Resolve
import Vive.Core.Check.Elaboration
import Vive.Core.Methods
import Vive.Core.Instantiation.MethodIndex

/-! Resolve each body once. Collect the available callee exits before
    reporting bodies in declaration order. Optional package reuse operates
    on the same candidate and its projected call-preservation plan. -/

namespace Vive.Core.Admission

open Check

structure Body where
  decl : Proc
  code : Array Instr
  needs : List CallFrame.Formal

/-- Operands and labels are bound once per prepared body. -/
structure Resolution where
  program : Program
  scope : ProcedureScope
  prepared : Elaboration.Body
  decl : Proc
  input : Proc
  projected : Bool
  operands : Check.OperandScope
  labels : Std.HashMap String Nat

def resolution (p : Program) (scope : ProcedureScope) (prepared : Elaboration.Body)
    (forget : ForgetQuery p.records := ⟨_,rfl⟩) : Resolution :=
  let d := Check.expandRefusals prepared.decl
  let resolvedUses := fun s => Slot.resolveUses p.records s forget
  let decl := {d with args := d.args.map resolvedUses, locals := d.locals.map resolvedUses}
  let input := ValueInputs.bodyScope decl
  let projected := input.locals.any (FieldProjection.isActual ·.name)
  let operands := Check.OperandScope.ofProc input
  let labels := Analysis.Associations.table input.labels
  ⟨p,scope,prepared,decl,input,projected,operands,labels⟩

def Resolution.readOnly? (r : Resolution) (line : Line) (ins : Instr) : Option String := do
  let .step op .. := ins | none
  guard (r.projected && !["read.place","borrow.place"].contains (line.words.headD ""))
  op.foldOperands none (fun found role i =>
    if (role matches .write | .update | .take) && FieldProjection.isActual (r.operands.slot i).name then
      some (r.operands.slot i).name else found) (fun f _ => f)

/-- Success cannot fall through from the last source instruction
    to a refusal block appended by expansion. -/
def Resolution.instruction (r : Resolution) (pc : Nat) (line : Line) : Result Instr := do
  let size := r.prepared.decl.body.size
  let ins ← atStatement r.scope r.decl.origin line (resolveLine r.program r.operands r.labels size pc line (r.prepared.callAt pc))
  if let some field := r.readOnly? line ins then throw s!"{line.location}: {field} is read-only"
  return ins

def Resolution.code (r : Resolution) : Result (Array Instr) :=
  Elaboration.foldLines r.decl.body #[] fun code pc line => return code.push (← r.instruction pc line)

abbrev withOperands (p : Program) (bodyCalls : ProcedureScope) (methods : MethodLookup) (d : Proc)
    (finish : Elaboration.Body → Result α) : Result α := do
  let d ← Check.dispatch bodyCalls d
  let (d, matchResults) ← matchCalls p.records bodyCalls d
  let prepared ← Elaboration.prepare p bodyCalls methods d matchResults
  finish prepared

def preparedBody (p : Program) (scope : ProcedureScope) (methods : MethodLookup) (d : Proc) :
    Result (Proc ⊕ Elaboration.Body) :=
  if d.nativeLeaf.isSome || d.isMethod then pure (.inl d)
  else withOperands p scope methods d fun b => pure (.inr b)

/-- Only propagated failures of direct, whole-frame calls can be
    discharged. This scan runs after argument preparation, so it sees
    any checked opener inserted in front of such a call. -/
private def propagations? (b : Elaboration.Body) : Option (List String) := do
  let mut names := []
  for h : pc in [:b.decl.body.size] do
    let row := b.decl.body[pc]
    match row.content with
    | .invoke i =>
      if i.edge matches .propagate then
        let some (.call name _ _ [],.propagate) := b.callAt pc | failure
        guard (pc+1 < b.decl.body.size)
        names := name :: names
    | _ =>
      guard (row.words != ["return","err"] && !refusalRequest row)
  return names

/-- A fixed local implementation can forward a checked import.
    Unknowns and cycles leave their dependent workers unchanged. -/
private def forwarding (methods : MethodTable) (imported : Std.HashSet String)
    (prepared : List (Result (Proc ⊕ Elaboration.Body))) :
    Std.HashSet String := Id.run do
  let methods := Std.HashSet.ofList (methods.flatMap fun (name,m) => name :: m.targets.map Prod.snd)
  let mut pending : Std.HashMap String Nat := {}
  let mut callers : Std.HashMap String (List String) := {}
  let mut ready := imported.toList.filter fun name => !methods.contains name
  for result in prepared do
    let .ok (.inr b) := result | continue
    let d := b.decl
    if methods.contains d.name || d.nativeLeaf.isSome || d.isMethod ||
        d.linkageOrigin.isSome || d.policyDefault then continue
    let some needs := propagations? b | continue
    if needs.isEmpty then ready := d.name :: ready else
      if d.labels.any (fun l => l.1.startsWith "after ") then continue
      pending := pending.insert d.name needs.length
      for n in needs do callers := callers.insert n (d.name :: callers.getD n [])
  let mut closed : Std.HashSet String := {}
  for _ in [:prepared.length + imported.size] do
    let callee :: rest := ready | break
    ready := rest
    for name in callers.getD callee [] do
      let left := pending.getD name 0 - 1
      pending := pending.insert name left
      if left == 0 then
        closed := closed.insert name
        ready := name :: ready
  return closed

def destination (pc : Nat) := s!"after {pc}"

/-- Give a propagated call the same continuation on either exit. -/
def routedLine (pc : Nat) (line : Line) : Line :=
  match line.content with
  | .invoke i => if i.edge matches .propagate then
      {line with content := .invoke {i with edge := .target (destination pc)}} else line
  | _ => line

private def routedCalls (b : Elaboration.Body) := b.calls.map fun i (op,edge) =>
  (op, if edge matches .propagate then Continuation.target (destination (b.prelude+i)) else edge)

def routedLabels (b : Elaboration.Body) :=
  b.calls.toList.filterMap fun (i,_,edge) =>
    let pc := b.prelude+i
    if (edge matches .propagate) && pc+1 < b.decl.body.size then
      some (destination pc,pc+1) else none

/-- Resolution of a call also knows which whole-frame propagations
    the batch proved quiet after preparing every operand. -/
structure CallScope where
  names : ProcedureScope
  closed : Std.HashSet String := {}

instance : Coe CallScope ProcedureScope := ⟨CallScope.names⟩
instance : Coe ProcedureScope CallScope := ⟨fun names => {names}⟩

def CallScope.apply (s : CallScope) (b : Elaboration.Body) :=
  let fixed := s.closed.contains b.decl.name
  {b with
    decl := {b.decl with
      body := if fixed then b.decl.body.mapIdx routedLine else b.decl.body
      labels := if fixed then routedLabels b ++ b.decl.labels else b.decl.labels}
    calls := if fixed then routedCalls b else b.calls}

open _root_.Std in
private theorem map_lookup (f : Nat → α → β) (m : TreeMap Nat α) (i : Nat) :
    (m.map f)[i]? = m[i]?.map (f i) := by
  obtain ⟨⟨t,h⟩⟩ := m
  change DTreeMap.Internal.Impl.Const.get? (t.map f) i = (DTreeMap.Internal.Impl.Const.get? t i).map (f i)
  clear h
  induction t with
  | leaf => rfl
  | inner sz k v l r il ir =>
    simp [DTreeMap.Internal.Impl.map,DTreeMap.Internal.Impl.Const.get?]
    cases h : compare i k <;> simp [il,ir]
    cases Std.LawfulEqCmp.eq_of_compare h; rfl

/-- Routing preserves the operation, operands, and position. -/
theorem CallScope.callAt (s : CallScope) (b : Elaboration.Body) (pc : Nat) :
    (s.apply b).callAt pc = (b.callAt pc).map (fun (op,edge) =>
      (op,if s.closed.contains b.decl.name && (edge matches .propagate)
        then .target (destination pc) else edge)) := by
  by_cases fixed : s.closed.contains b.decl.name
  · simp only [CallScope.apply,fixed,↓reduceIte,Elaboration.Body.callAt,Bool.true_and]
    by_cases early : pc < b.prelude
    · simp [early]
    simp only [early,↓reduceIte,routedCalls,map_lookup,
      Nat.add_sub_of_le (Nat.le_of_not_gt early)]
  · simp [CallScope.apply,fixed]

theorem CallScope.lineAt (s : CallScope) (b : Elaboration.Body) (pc : Nat) :
    (s.apply b).decl.body[pc]? =
      b.decl.body[pc]?.map (if s.closed.contains b.decl.name then routedLine pc else id) := by
  by_cases fixed : s.closed.contains b.decl.name <;> simp [CallScope.apply, fixed, Array.getElem?_mapIdx]

abbrev finishFrame (p : Program) (bodyCalls : CallScope) (forget : ForgetQuery p.records)
    (prepared : Elaboration.Body) : Result Body := do
  let r := resolution p bodyCalls (bodyCalls.apply prepared) forget
  let code ← r.code
  let (placed,graph) := PlaceOperands.lower prepared.places bodyCalls r.decl code
  return ⟨placed,graph,[]⟩

def resolveBody (p : Program) (bodyCalls : CallScope) (methods : MethodTable) (d : Proc)
    (forget : ForgetQuery p.records := ⟨_,rfl⟩) : Result Body := do
  if d.nativeLeaf.isSome || d.isMethod then
    if let some (n,ts) := d.callback then
      if let some target := methods.target? n ts then
        let d := {d with callback := some (target,[])}
        return ⟨d,#[],[]⟩
    return ⟨d,#[],[]⟩
  withOperands p bodyCalls methods d (finishFrame p bodyCalls forget)

private def finishBody (p : Program) (scope : CallScope) (methods : MethodTable) (forget : ForgetQuery p.records) :
    Proc ⊕ Elaboration.Body → Result Body
  | .inl d => resolveBody p scope methods d forget
  | .inr b => finishFrame p scope forget b

private theorem prepared_eq (p : Program) (s : CallScope) (m : MethodTable) (d : Proc)
    (f : ForgetQuery p.records) :
    (preparedBody p s m d >>= finishBody p s m f) = resolveBody p s m d f := by
  unfold preparedBody
  split
  · rfl
  · rename_i h
    simp only [resolveBody,h,Bool.false_eq_true,↓reduceIte,pure_bind,bind_assoc,withOperands,finishBody]

def Body.elaborate (callees : Std.HashMap String Proc) (withoutErr : Std.HashSet String) (b : Body) : Body :=
  let (decl,code) := if b.decl.nativeLeaf.isSome || b.decl.isMethod then (b.decl,b.code) else
    LoanLiveness.elaborate callees withoutErr b.decl b.code
  let sparse := fun (v : Slot) => v.ty matches .slots _
  let needs := if decl.args.any sparse || decl.locals.any sparse then CallFrame.demands code else []
  ⟨decl,code,needs⟩

/-- Shared declarations promise both continuations: a caller must tolerate
    a different implementation of the same interface. -/
def quietNames (methods : MethodTable) (imports : Imports) (resolved : List (Result Body)) :=
  let given := Std.HashSet.ofList ((imports.members.filter (·.withoutRefusal)).map (·.signature.name))
  let quiet := resolved.foldl (init := given) fun quiet result => match result with
    | .ok b => if b.decl.fixedExit b.code then quiet.insert b.decl.name else quiet
    | .error _ => quiet
  methods.fixedExits quiet

/-- Only bodies from the same admission unit contribute evidence. Optional
    optimizer summaries in dependency archives cannot strengthen their API. -/
def callPlan (methods : MethodTable) (resolved : List (Result Body)) :=
  let bodies := resolved.filterMap Except.toOption
  let byName := Std.HashMap.ofList (bodies.map fun b => (b.decl.name,b.decl,b.code))
  let lookup := fun name => byName[name]?.bind fun (d,code) => CallFrame.body? methods d code
  CallFrame.inferFrom lookup (bodies.flatMap Body.needs)

structure Bodies where
  program : Program
  callees : Std.HashMap String Proc
  withoutErr : Std.HashSet String
  signatures : SSA.Signatures
  resolved : List (Result Body)
  framePlan : Thunk CallFrame.Plan
  recordIndex : Thunk (Std.HashMap String Record)

/-- Keep only the actual call operands needed to check the proposal. -/
private def requested (closed : Std.HashSet String) (rows : List (Result (Proc ⊕ Elaboration.Body))) :=
  rows.flatMap fun r => match r with
    | .ok (.inr b) => if closed.contains b.decl.name then
        b.calls.toList.filterMap fun (_,op,edge) => if edge matches .propagate then some op else none
      else []
    | _ => []

def quietCall (quiet : Std.HashSet String) : Op → Bool
  | .call n _ _ [] => quiet.contains n
  | _ => false

def localCalls (p : Program) (locals : List Proc) (scope : ProcedureScope) (methods : MethodTable)
    (imports : Imports) : CallScope :=
  let prepared := locals.map (preparedBody p scope methods)
  let closed := forwarding methods (quietNames methods imports []) prepared
  let proposed := locals.map (resolveBody p ⟨scope,closed⟩ methods)
  let quiet := quietNames methods imports proposed
  ⟨scope, if (requested closed prepared).all (quietCall quiet) then closed else {}⟩

abbrev resolveBodies (p : Program) (locals : List Proc) (scope : ProcedureScope)
    (methods : MethodTable) (imports : Imports) :=
  let calls := localCalls p locals scope methods imports
  let rows := locals.map (resolveBody p calls methods)
  (quietNames methods imports rows,rows)

private def batchBodies (p : Program) (locals : List Proc) (scope : ProcedureScope)
    (methods : MethodTable) (imports : Imports) :=
  let permissions := TypeQuery.nominals p.records (Ty.useParams p.records .forget)
  let prepared := locals.map (preparedBody p scope (methods.index locals.length).read)
  let closed := forwarding methods (quietNames methods imports []) prepared
  let needs := requested closed prepared
  let resolved := prepared.map fun result => result >>= finishBody p ⟨scope,closed⟩ methods permissions
  let quiet := quietNames methods imports resolved
  if needs.all (quietCall quiet) then (quiet,resolved) else
    let original := locals.map fun d => resolveBody p ⟨scope,{}⟩ methods d permissions
    (quietNames methods imports original,original)

/-- Share prepared operands and lowered bodies. If an inferred edge is
    unsupported after lowering the original batch supplies both exits. -/
@[csimp] private theorem share_preparation : resolveBodies = batchBodies := by
  funext p ds scope methods imports
  simp only [resolveBodies,localCalls,batchBodies,← prepared_eq,List.map_map,Function.comp_def]
  split <;> rfl

def prepareBodies (p : Program) (locals : List Proc) (scope : ProcedureScope)
    (methods : MethodTable) (imports : Imports) : Bodies :=
  let callees := Std.HashMap.ofList (p.procs.map fun q => (q.name,q))
  let (withoutErr,resolved) := resolveBodies p locals scope methods imports
  let resolved := resolved.map fun result => result.map (Body.elaborate callees withoutErr)
  let records := Thunk.mk fun _ => Std.HashMap.ofList (p.records.map fun r => (r.name,r))
  ⟨p,callees,withoutErr,SSA.signatures p.procs,resolved,Thunk.mk fun _ => callPlan methods resolved,records⟩

/-- Every inferred shared continuation belongs to a whole-frame
    operation whose actual target admits no ordinary refusal. -/
theorem propagated_quiet {ms : MethodTable} (here : d ∈ locals) (made : preparedBody p scope ms d = .ok (.inr b))
    (route : (localCalls p locals scope ms imports).closed.contains b.decl.name)
    (call : b.callAt pc = some (op,.propagate)) :
    quietCall (prepareBodies p locals scope ms imports).withoutErr op := by
  let heads := locals.map (preparedBody p scope ms)
  let proposed := forwarding ms (quietNames ms imports []) heads
  let quiet := quietNames ms imports (locals.map (resolveBody p ⟨scope,proposed⟩ ms))
  have in_ : .ok (.inr b) ∈ heads := List.mem_map.mpr ⟨d,here,made⟩
  have scope_ : localCalls p locals scope ms imports =
      ⟨scope,if (requested proposed heads).all (quietCall quiet) then proposed else {}⟩ := rfl
  by_cases check : (requested proposed heads).all (quietCall quiet)
  · rw [if_pos check] at scope_
    rw [scope_] at route
    change quietCall (quietNames ms imports (locals.map (resolveBody p (localCalls p locals scope ms imports) ms))) op
    rw [scope_]
    apply List.all_eq_true.mp check op
    refine List.mem_flatMap.mpr ⟨_,in_,?_⟩
    change proposed.contains b.decl.name at route
    simp only [if_pos route]
    unfold Elaboration.Body.callAt at call
    split at call <;> try contradiction
    exact List.mem_filterMap.mpr ⟨_,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr call,rfl⟩
  · rw [if_neg check] at scope_
    simp [scope_] at route

def Bodies.plan (c : Bodies) (b : Body) := if b.needs.isEmpty then {} else c.framePlan.get

/-- Placement and loan cleanup retain the slot bindings. Once labels are
    resolved, flow checks the final rows under those names. -/
def Body.input (b : Body) := ValueInputs.bodyScope b.decl

def Bodies.admit (c : Bodies) (b : Body) (plan : CallFrame.Plan) : Result CheckedProc := do
  if b.decl.nativeLeaf.isSome || b.decl.isMethod then return CheckedProc.ofCode b.decl b.code #[] #[] c.signatures
  let (unwind,occupied,implicitForgets) ← Check.flow c.program b.input b.code c.withoutErr plan
  return {(CheckedProc.ofFrame b.decl b.code unwind occupied c.signatures) with implicitForgets}

def Bodies.inspect (c : Bodies) (excluded : Std.HashSet String) (result : Result Body) : Result CheckedProc := do
  let b ← result
  let q ← c.admit b (c.plan b)
  return {q with excludesExplicitFault := excluded.contains b.decl.name}

/-- Resolve the body before consulting the cache. The same refinement
    is applied to the restored or freshly admitted procedure. -/
def Bodies.cached (c : Bodies) (cache : Memo) (signature : Proc) (result : Result Body) : Result Row := do
  let b ← result
  let plan := c.plan b
  let used := CallFrame.projected plan b.needs
  let key := inputs c.recordIndex.get c.callees c.withoutErr b.decl b.code used
  let old := cache.restore key c.signatures
  let proc ← cache.refine (← old.elim (c.admit b plan) pure) c.withoutErr
  return ⟨⟨signature,proc,c.withoutErr.contains signature.name⟩,key,old.isSome⟩

/-- The order of results, including the first error, is the declaration order. -/
private abbrev independent {α β : Type} (xs : List α)
    (_schedule : α → Bool) (f : α → Result β) : Result (List β) :=
  xs.mapM f

private def concurrent {α β : Type} (xs : List α)
    (schedule : α → Bool) (f : α → Result β) : Result (List β) :=
  if xs.tail.isEmpty || !xs.any schedule then xs.mapM f else
    let jobs := xs.map fun x =>
      if schedule x then Task.spawn (fun _ => f x) else Task.pure (f x)
    jobs.mapM Task.get

@[csimp] private theorem independent_eq : @independent = @concurrent := by
  funext α β xs schedule f
  unfold independent concurrent
  split
  · rfl
  · rename_i h
    clear h
    dsimp only
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.mapM_cons,← ih]; split <;> rfl

/-- Beyond a single word, flow tracks occupied slots with a set. Check
    these larger frames in parallel and leave small ones on the caller. -/
private def wideFrame : Result Body → Bool
  | .error _ => false
  | .ok b => b.decl.slotCount > 64

def Bodies.check (c : Bodies) (locals : List Proc) (memo : Option Memo) (excluded : Std.HashSet String) :
    Result (List CheckedProc × List Row) := do
  let some cache := memo | return (← independent c.resolved wideFrame (c.inspect excluded), [])
  let rows ← independent (locals.zip c.resolved) (fun row => wideFrame row.2)
    fun (signature,result) => c.cached cache signature result
  return (rows.map (·.member.checked),rows)

end Vive.Core.Admission
