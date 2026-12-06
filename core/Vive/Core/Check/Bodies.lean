-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Structural
import Vive.Core.SSA.Build
import Vive.Core.Check.Admission
import Vive.Core.Check.Dispatch
import Vive.Core.Check.Flow
import Vive.Core.Check.LoanLiveness
import Vive.Core.Check.PlaceOperands
import Vive.Core.Check.MatchCalls
import Vive.Core.Check.Resolve
import Vive.Core.Check.Elaboration
import Vive.Core.Methods

/-! Resolve each body once. Collect the available callee exits before
    reporting bodies in declaration order. Optional package reuse operates
    on the same candidate and its projected call-preservation plan. -/

namespace Vive.Core.Admission

open Check

structure Body where
  decl : Proc
  code : Array Instr
  scope : Proc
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
  let labels := input.labels.foldr (fun (name,pc) table => table.insert name pc) ({} : Std.HashMap String Nat)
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

def resolveBody (p : Program) (bodyCalls : ProcedureScope) (methods : MethodTable) (d : Proc)
    (forget : ForgetQuery p.records := ⟨_,rfl⟩) : Result Body := do
  if d.nativeLeaf.isSome || d.isMethod then
    if let some (n,ts) := d.callback then
      if let some target := methods.target? n ts then
        let d := {d with callback := some (target,[])}
        return ⟨d,#[],d,[]⟩
    return ⟨d,#[],d,[]⟩
  let d ← Check.dispatch bodyCalls d
  let (d, matchResults) ← matchCalls p.records bodyCalls d
  let prepared ← Elaboration.prepare p bodyCalls methods d matchResults
  let r := resolution p bodyCalls prepared forget
  let code ← r.code
  let (placed,graph) := PlaceOperands.lower prepared.places bodyCalls r.decl code
  return ⟨placed,graph,r.input,[]⟩

def Body.elaborate (callees : Std.HashMap String Proc) (withoutErr : Std.HashSet String) (b : Body) : Body :=
  let (decl,code) := if b.decl.nativeLeaf.isSome || b.decl.isMethod then (b.decl,b.code) else
    LoanLiveness.elaborate callees withoutErr b.decl b.code
  let sparse := fun (v : Slot) => v.ty matches .slots _
  let needs := if decl.args.any sparse || decl.locals.any sparse then CallFrame.demands code else []
  ⟨decl,code,b.scope,needs⟩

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

def prepareBodies (p : Program) (locals : List Proc) (scope : ProcedureScope)
    (methods : MethodTable) (imports : Imports) : Bodies :=
  let callees := Std.HashMap.ofList (p.procs.map fun q => (q.name,q))
  let permissions := TypeQuery.nominals p.records (Ty.useParams p.records .forget)
  let resolved := locals.map fun d => resolveBody p scope methods d permissions
  let withoutErr := quietNames methods imports resolved
  let resolved := resolved.map fun result => result.map (Body.elaborate callees withoutErr)
  let records := Thunk.mk fun _ => Std.HashMap.ofList (p.records.map fun r => (r.name,r))
  ⟨p,callees,withoutErr,SSA.signatures p.procs,resolved,Thunk.mk fun _ => callPlan methods resolved,records⟩

def Bodies.plan (c : Bodies) (b : Body) := if b.needs.isEmpty then {} else c.framePlan.get

def Body.input (b : Body) := {b.scope with body := b.decl.body}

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
  let key := inputs c.recordIndex.get c.callees c.withoutErr b.decl b.scope b.code used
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
  | .ok b => b.scope.args.length + b.scope.locals.length > 64

def Bodies.check (c : Bodies) (locals : List Proc) (memo : Option Memo) (excluded : Std.HashSet String) :
    Result (List CheckedProc × List Row) := do
  let some cache := memo | return (← independent c.resolved wideFrame (c.inspect excluded), [])
  let rows ← independent (locals.zip c.resolved) (fun row => wideFrame row.2)
    fun (signature,result) => c.cached cache signature result
  return (rows.map (·.member.checked),rows)

end Vive.Core.Admission
