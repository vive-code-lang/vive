-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Scalar
import Vive.Compiler.Correspondence.Regions

/-! The semantics of a resolved block, before the compiler assigns places.
    A declaration scopes its name over the rest of the block. Leaving
    that scope removes the binding and keeps updates to outer variables.
    The loop rule repeats after fallthrough or continue. Break resumes
    the surrounding block. Return and refusal leave the procedure. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
open Surface (Site Token)

inductive Block where
  | done
  | declare (name : Token) (domain : Domain) (expr : Scalar) (body : Block)
  | assign (name : Token) (domain : Domain) (expr : Scalar) (rest : Block)
  | branch (site : Site) (cond : Scalar) (yes no rest : Block)
  | loop (site : Site) (cond : Scalar) (body rest : Block)
  | count (name : Token) (domain : Domain) (bound : Scalar) (body rest : Block)
  | transfer (site : Site) (again : Bool)
  | ret (site : Site) (expr : Option Scalar)
  deriving Inhabited

inductive Signal (α := UInt64) where
  | leave (vars : Scope α)
  | again (vars : Scope α)
  | answer (word : Option α)

abbrev Flow (α := UInt64) := Scope α ⊕ Signal α
abbrev Action := Region Event Scope Flow
abbrev Choice (α := UInt64) := (Scope α ⊕ Scope α) ⊕ Signal α

def Flow.pop : Flow → Flow
  | .inl vars => .inl vars.tail
  | .inr (.leave vars) => .inr (.leave vars.tail)
  | .inr (.again vars) => .inr (.again vars.tail)
  | .inr (.answer v) => .inr (.answer v)

def Flow.recur : Flow → Scope ⊕ Flow
  | .inl vars | .inr (.again vars) => .inl vars
  | .inr (.leave vars) => .inr (.inl vars)
  | .inr (.answer v) => .inr (.inr (.answer v))

def save (fresh : Bool) (name : String) (vars : Scope α) : Option α → Flow α
  | none => .inr (.answer none)
  | some w => .inl (if fresh then (.named name,w) :: vars else vars.assign (.named name) w)

def enter (fresh : Bool) (name : String) (d : Domain) (e : Scalar) (vars : Scope) : Computation Flow :=
  ((e.restrict d).eval vars).bind fun v => .done (save fresh name vars v)

def decideBranch (vars : Scope) : Option UInt64 → Choice
  | none => .inr (.answer none)
  | some b => .inl (if b = 1 then .inl vars else .inr vars)

def choice (cond : Scalar) (vars : Scope) : Computation Choice :=
  (cond.eval vars).bind fun v => .done (decideBranch vars v)

def returnValue (e : Option Scalar) (vars : Scope) : Computation Flow :=
  (e.elim (.done none) (Scalar.eval vars)).bind fun v => .done (.inr (.answer v))

def after (a b : Action) : Action := a.seq (.cases b (.pure Sum.inr))

def select (cond : Scalar) (yes no : Action) : Action :=
  Region.seq (Computation.action (choice cond)) (.cases (.cases yes no) (.pure Sum.inr))

def iteration (cond : Scalar) (body : Action) :=
  (select cond body (.pure (fun s => .inr (.leave s)))).seq (.pure Flow.recur)

namespace Count

/-- Evaluate the upper endpoint once. Nested loops shadow the enclosing
    cursor and limit, which are inaccessible through authored names. -/
def captured (name : String) (zero : α) (vars : Scope α) : Option α → Flow α
  | none => .inr (.answer none)
  | some bound => .inl ((.named name,zero)::(.cursor,zero)::(.limit,bound)::vars)

def setup (name : String) (bound : Scalar) (vars : Scope) : Computation Flow :=
  (bound.eval vars).bind fun value => .done (captured name 0 vars value)

def condition := Scalar.compare .less (.var .cursor) (.var .limit)

def increment := Scalar.binary "+" (.var .cursor) (.lit 1)

def move (name : String) (vars : Scope α) : Option α → Flow α
  | none => .inr (.answer none)
  | some i => .inl ((vars.assign (.named name) i).assign .cursor i)

def advance (name : String) (vars : Scope) : Computation Flow :=
  (increment.eval vars).bind fun value => .done (move name vars value)

def finish : Flow → Flow
  | .inr (.again vars) => .inl vars
  | x => x

def pass (name : String) (body : Action) := after (body.seq (.pure finish)) (Computation.action (advance name))

def exitScope (vars : Scope) := vars.drop 3

/-- Compare the cursor with the saved bound before entering the body.
    Fallthrough and continue advance it. Break skips the advance. -/
def run (name : String) (bound : Scalar) (body rest : Action) :=
  after (Computation.action (setup name bound))
    (after (.Repeat (iteration condition (pass name body))) (Region.seq (.pure exitScope) rest))

end Count

def Block.run : Block → Action
  | .done => .pure Sum.inl
  | .declare n d e b => after (Computation.action (enter true n.text d e)) (b.run.seq (.pure Flow.pop))
  | .assign n d e b => after (Computation.action (enter false n.text d e)) b.run
  | .branch _ e y n b => after (select e y.run n.run) b.run
  | .loop _ e body b => after (.Repeat (iteration e body.run)) b.run
  | .count n _ bound body b => Count.run n.text bound body.run b.run
  | .transfer _ again => .pure fun s => .inr (if again then .again s else .leave s)
  | .ret _ v => Computation.action (returnValue v)

private def binding (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) (name : Token) : Result Domain := do
  let some ty := fn.bindings[name.toSite.key]? | throw s!"no declared type for '{name.text}'"
  Domain.read types ty

/-- Read the original list in source order. A nested block starts with
    its enclosing declarations and can shadow a name with a fresh one. -/
def Block.read (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) (returns : Domain)
    (locals : Named Domain) (xs : List Surface.Stmt) : Result Block := do
  match xs with
  | [] => return .done
  | [.ret s none] => return .ret s none
  | [.ret s (some e)] =>
    return .ret s (some (.restrict returns (← Scalar.read types fn e)))
  | [.transfer t] =>
    if t.text == "continue" then return .transfer t.toSite true
    if t.text == "break" then return .transfer t.toSite false
    throw s!"unsupported transfer '{t.text}'"
  | .bind n _ e :: tail =>
    let d ← binding types fn n
    let value ← Scalar.read types fn e
    return .declare n d value (← read types fn returns ((n.text,d)::locals) tail)
  | .assign n e :: tail =>
    let some d := locals.lookup n.text | throw s!"no variable '{n.text}'"
    return .assign n d (← Scalar.read types fn e) (← read types fn returns locals tail)
  | .branch cond a b :: tail =>
    let value ← Scalar.read types fn cond
    let yes ← read types fn returns locals a.toList
    let no ← read types fn returns locals b.toList
    return .branch cond.site value yes no (← read types fn returns locals tail)
  | .loop cond a :: tail =>
    let value ← Scalar.read types fn cond
    let body ← read types fn returns locals a.toList
    return .loop cond.site value body (← read types fn returns locals tail)
  | .count name endpoint a :: tail =>
    let d ← scalarDomain types fn endpoint.site
    let value ← Scalar.read types fn endpoint
    let body ← read types fn returns ((name.text,⟨0,d.hi,false⟩)::locals) a.toList
    return .count name d value body (← read types fn returns locals tail)
  | s :: _ => throw s!"unsupported lexical statement at {s.site.line}:{s.site.column}"
termination_by sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals cases a; try cases b
  all_goals simp at * <;> omega

structure Procedure where
  params : Named Domain
  result : Domain
  body : Block

def Procedure.read (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) : Result Procedure := do
  let seq ← match fn.decl.value with
    | .function {body := .statements xs, ..} | .implements _ xs => pure xs
    | _ => throw "expected a value procedure"
  let params ← fn.params.toList.mapM fun (n,t) => do return (n, ← Domain.read types t)
  let result ← Domain.read types fn.result
  return ⟨params,result, ← Block.read types fn result params seq.toList⟩

def parameters : Named Domain → List UInt64 → Option Scope
  | [], [] => some []
  | (n,d)::ps, w::args => if d.contains w then ((.named n,w) :: ·) <$> parameters ps args else none
  | _, _ => none

def arguments (p : Procedure) (args : List UInt64) : Flow :=
  match parameters p.params args with
  | none => .inr (.answer none)
  | some vars => .inl vars

def Procedure.run (p : Procedure) : Region Event (List UInt64) Flow :=
  Region.seq (.pure (arguments p)) (.cases p.body.run (.pure Sum.inr))

/-- One activation with its ordered call requests and responses. A loop
    can contribute an arbitrary finite number of requests. -/
def Procedure.yields (p : Procedure) (args : List UInt64) (trace : List Event) (result : Option UInt64) :=
  p.run args trace (.inr (.answer result))

/-- A completed execution requiring no external answers. -/
def Procedure.returns (p : Procedure) (args : List UInt64) (result : Option UInt64) :=
  p.run args [] (.inr (.answer result))

end Vive.Compiler.Correspondence.Lexical
