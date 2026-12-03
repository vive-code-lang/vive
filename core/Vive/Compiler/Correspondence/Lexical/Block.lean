-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.TaskReader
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
  | labels (first : Scalar) (steps : Array (Option Scalar))
  | done
  | declare (name : Token) (domain : Shape) (expr : Scalar) (body : Block)
  | assign (name : Token) (domain : Shape) (expr : Scalar) (rest : Block)
  | effect (site : Site) (expr : Scalar) (rest : Block)
  | inspect (site : Site) (value : Scalar) (arms : Arms) (bodies : Fin arms.size → Block) (rest : Block)
  | branch (site : Site) (cond : Scalar) (yes no rest : Block)
  | loop (site : Site) (cond : Scalar) (body rest : Block)
  | count (name : Token) (domain : Domain) (bound : Scalar) (body rest : Block)
  | transfer (site : Site) (again : Bool)
  | ret (site : Site) (expr : Option Scalar)
  deriving Inhabited

inductive Signal (α := Packet) where
  | leave (vars : Scope α)
  | again (vars : Scope α)
  | answer (value : Option α)

abbrev Flow (α := Packet) := Scope α ⊕ Signal α
abbrev Action := Region Event Scope Flow
abbrev Choice (α := Packet) := (Scope α ⊕ Scope α) ⊕ Signal α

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

def publishNow (ws : Packet) : α ⊕ Signal := .inr (.answer (some ws))

def enter (fresh : Bool) (name : String) (d : Shape) (e : Scalar) (vars : Scope) : Computation Flow :=
  ((e.restrict d).value vars).handle (save fresh name vars) publishNow

def discarded (vars : Scope α) (v : Option β) : Flow α := if v.isSome then .inl vars else .inr (.answer none)

def executeEffect (e : Scalar) (vars : Scope) : Computation Flow :=
  (e.value vars).handle (discarded vars) publishNow

def decideBranch (vars : Scope) : Option UInt64 → Choice
  | none => .inr (.answer none)
  | some b => .inl (if b = 1 then .inl vars else .inr vars)

def choice (cond : Scalar) (vars : Scope) : Computation Choice :=
  (cond.eval vars).handle (decideBranch vars) publishNow

def returnValue (e : Option Scalar) (vars : Scope) : Computation Flow :=
  (e.elim (.done none) (Scalar.value vars)).handle (fun v => .inr (.answer v)) publishNow

def after (a b : Action) : Action := a.seq (.cases b (.pure Sum.inr))

def select (cond : Scalar) (yes no : Action) : Action :=
  Region.seq (Computation.action (choice cond)) (.cases (.cases yes no) (.pure Sum.inr))

def iteration (cond : Scalar) (body : Action) :=
  (select cond body (.pure (fun s => .inr (.leave s)))).seq (.pure Flow.recur)

def Flow.remove (n : Nat) : Flow → Flow
  | .inl vars => .inl (vars.drop n)
  | .inr (.leave vars) => .inr (.leave (vars.drop n))
  | .inr (.again vars) => .inr (.again (vars.drop n))
  | .inr (.answer v) => .inr (.answer v)

namespace Arms

abbrev Choice (arms : Arms) := (Fin arms.size × Scope) ⊕ Signal

def route (arms : Arms) (vars : Scope) : Option Packet → arms.Choice
  | none => .inr (.answer none)
  | some ws =>
    match arms.select ws with
    | none => .inr (.answer none)
    | some i => .inl (i,arms[i].scope ws vars)

def subject (arms : Arms) (arg : Scalar) (vars : Scope) :=
  (arg.value vars).handle (arms.route vars) publishNow

def handler (arms : Arms) (bodies : Fin arms.size → Action) (i : Fin arms.size) :=
  (bodies i).seq (.pure (Flow.remove arms[i].names.length))

def run (arms : Arms) (arg : Scalar) (bodies : Fin arms.size → Action) : Action :=
  (Computation.action (arms.subject arg)).seq (.cases (fun is => arms.handler bodies is.1 is.2) (.pure Sum.inr))

end Arms

namespace Count

/-- Evaluate the upper endpoint once. Nested loops shadow the enclosing
    cursor and limit, which are inaccessible through authored names. -/
def captured (name : String) (zero : α) (vars : Scope α) : Option α → Flow α
  | none => .inr (.answer none)
  | some bound => .inl ((.named name,zero)::(.cursor,zero)::(.limit,bound)::vars)

def setup (name : String) (bound : Scalar) (vars : Scope) : Computation Flow :=
  (bound.eval vars).handle (fun value => captured name [0] vars (Packet.atom value)) publishNow

def condition := Scalar.compare .less (.var .cursor) (.var .limit)

def increment := Scalar.binary "+" (.var .cursor) (.lit 1)

def move (name : String) (vars : Scope α) : Option α → Flow α
  | none => .inr (.answer none)
  | some i => .inl ((vars.assign (.named name) i).assign .cursor i)

def advance (name : String) (vars : Scope) : Computation Flow :=
  (increment.eval vars).handle (fun value => move name vars (Packet.atom value)) publishNow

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

namespace Labels

/- An acyclic segment returns its result or names a continuation with its
   live words. Nonzero identifiers select a labelled segment, numbered
   from one. Identifier zero publishes the remaining packet. -/
abbrev Cursor (n : Nat) := Fin n × Scope
abbrev Next (n : Nat) := Cursor n ⊕ Option Packet

def scope (values : α) : Scope α := [(.named "live",values)]

def publish (answer : Option Packet) : Next n := .inr answer

def target (n : Nat) (id : UInt64) : Option (Fin n) :=
  if h : id.toNat - 1 < n then some ⟨id.toNat-1,h⟩ else none

def route (n : Nat) : Option Packet → Next n
  | some (tag::rest) =>
    if tag = 0 then publish (some rest) else
    match target n tag with
    | some i => .inl (i,scope rest)
    | none => publish none
  | _ => publish none

def segment (n : Nat) (expr : Scalar) (vars : Scope) : Computation (Next n) :=
  (expr.value vars).handle (route n) (publish ∘ some)

def body (n : Nat) : Option Scalar → Region Event Scope (Next n)
  | some e => Computation.action (segment n e)
  | none => fun _ _ _ => False

def pass (labels : Array (Option Scalar)) (c : Cursor labels.size) :=
  body labels.size labels[c.1] c.2

def run (first : Scalar) (labels : Array (Option Scalar)) : Action :=
  ((Computation.action (segment labels.size first)).seq (.cases (.Repeat (pass labels)) (.pure id))).seq
    (.pure (fun v => .inr (.answer v)))

end Labels

def Block.run : Block → Action
  | .labels first steps => Labels.run first steps
  | .done => .pure Sum.inl
  | .declare n d e b => after (Computation.action (enter true n.text d e)) (b.run.seq (.pure Flow.pop))
  | .assign n d e b => after (Computation.action (enter false n.text d e)) b.run
  | .effect _ e b => after (Computation.action (executeEffect e)) b.run
  | .inspect _ e arms bs rest => after (arms.run e (fun i => (bs i).run)) rest.run
  | .branch _ e y n b => after (select e y.run n.run) b.run
  | .loop _ e body b => after (.Repeat (iteration e body.run)) b.run
  | .count n _ bound body b => Count.run n.text bound body.run b.run
  | .transfer _ again => .pure fun s => .inr (if again then .again s else .leave s)
  | .ret _ v => Computation.action (returnValue v)

private def binding (fn : Surface.CheckedFunction) (name : Token) : Result Surface.Ty := do
  let some ty := fn.bindings[name.toSite.key]? | throw s!"no declared type for '{name.text}'"
  return ty

private def Arm.locals (a : Arm) (fn : Surface.CheckedFunction) (prior : Named Surface.Ty) : Result (Named Surface.Ty) := do
  let fields ← a.names.mapM fun (n,_) => do return (n.text,← binding fn n)
  return fields ++ prior

private def inspecting (s : Site) (e : Scalar) (cases_ : Array (Arm × Block)) (rest : Block) :=
  Block.inspect s e (cases_.map Prod.fst) (fun i => cases_[i.val].2) rest

private theorem smaller (xs : List Surface.Stmt) (n : Nat) : sizeOf (xs.drop n) ≤ sizeOf xs := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs => have := ih xs; simp; omega

/-- Read the original list in source order. A nested block starts with
    its enclosing declarations and can shadow a name with a fresh one. -/
def Block.read (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) (returns : Shape)
    (locals : Named Surface.Ty) (xs : List Surface.Stmt) (scopeKey : Surface.Token → String := (·.text)) : Result Block := do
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
    let ty ← binding fn n
    let d ← Shape.read types ty
    let value ← Scalar.read types fn e
    return .declare n d value (← read (scopeKey := scopeKey) types fn returns ((n.text,ty)::locals) tail)
  | .assign n e :: tail =>
    let some d := locals.lookup n.text | throw s!"no variable '{n.text}'"
    return .assign n (← Shape.read types d) (← Scalar.read types fn e) (← read (scopeKey := scopeKey) types fn returns locals tail)
  | .taskScope group block :: tail =>
    let plan ← Task.read types fn group block scopeKey
    let inner ← read (scopeKey := scopeKey) types fn returns (plan.locals ++ locals) (block.toList.drop plan.locals.length)
    return inspecting group.toSite plan.group #[(plan.arm,inner)] (← read (scopeKey := scopeKey) types fn returns locals tail)
  | .store name idx rhs :: tail =>
    let index ← Scalar.read types fn idx
    let value ← Scalar.read types fn rhs
    return .effect name.toSite (.invoke (.access name.text .store) [index,value]) (← read (scopeKey := scopeKey) types fn returns locals tail)
  | .assignField n field e :: tail =>
    let some ty := locals.lookup n.text | throw s!"no variable '{n.text}'"
    let part ← Projection.field types ty field.text
    let rhs ← Scalar.read types fn e
    return .assign n (← Shape.read types ty) (.update part (.var n.text) rhs) (← read (scopeKey := scopeKey) types fn returns locals tail)
  | .unpack t names arg :: tail =>
    let value ← Scalar.read types fn arg
    let arm : Arm := {names := ← Bindings.record types (← typeOf fn arg.site) names}
    let body ← read (scopeKey := scopeKey) types fn returns (← arm.locals fn locals) tail
    return inspecting t.toSite value #[(arm,body)] .done
  | .patternBind tag names arg failure :: tail =>
    let value ← Scalar.read types fn arg
    let arm := (← Pattern.read types (← typeOf fn arg.site) tag names).arm
    let body ← read (scopeKey := scopeKey) types fn returns (← arm.locals fn locals) tail
    let no ← read (scopeKey := scopeKey) types fn returns locals failure.toList
    return inspecting tag.toSite value #[(arm,body),({},no)] .done
  | .matchValue t arg branches :: tail =>
    let value ← Scalar.read types fn arg
    let ty ← typeOf fn arg.site
    let arms ← branches.mapM fun b => do
      let arm := (← Pattern.read types ty b.1 b.2.1).arm
      let body ← read (scopeKey := scopeKey) types fn returns (← arm.locals fn locals) b.2.2.toList
      return (arm,body)
    return inspecting t.toSite value arms (← read (scopeKey := scopeKey) types fn returns locals tail)
  | .branch cond a b :: tail =>
    let value ← Scalar.read types fn cond
    let yes ← read (scopeKey := scopeKey) types fn returns locals a.toList
    let no ← read (scopeKey := scopeKey) types fn returns locals b.toList
    return .branch cond.site value yes no (← read (scopeKey := scopeKey) types fn returns locals tail)
  | .loop cond a :: tail =>
    let value ← Scalar.read types fn cond
    let body ← read (scopeKey := scopeKey) types fn returns locals a.toList
    return .loop cond.site value body (← read (scopeKey := scopeKey) types fn returns locals tail)
  | .count name endpoint a :: tail =>
    let d ← scalarDomain types fn endpoint.site
    let value ← Scalar.read types fn endpoint
    let body ← read (scopeKey := scopeKey) types fn returns ((name.text,← typeOf fn endpoint.site)::locals) a.toList
    return .count name d value body (← read (scopeKey := scopeKey) types fn returns locals tail)
  | s :: _ => throw s!"unsupported lexical statement at {s.site.line}:{s.site.column}"
termination_by sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals try (have := smaller block.toList plan.locals.length; cases block; simp at *; omega)
  all_goals try (cases failure; simp at * <;> omega)
  all_goals try (cases a <;> (try cases b) <;> simp at * <;> omega)
  have := Array.sizeOf_lt_of_mem (show b ∈ branches by assumption)
  rcases b with ⟨_,_,arr⟩
  cases arr
  simp at * <;> omega

structure Procedure where
  params : Named Shape
  result : Shape
  body : Block

def Procedure.fromParams (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) (params : Named Shape)
    (scopeKey : Surface.Token → String := (·.text)) : Result Procedure := do
  let seq ← match fn.decl.value with
    | .function {body := .statements xs, ..} | .implements _ xs => pure xs
    | _ => throw "expected a value procedure"
  let result ← Shape.read types fn.result
  return ⟨params,result, ← Block.read types fn result fn.params.toList seq.toList scopeKey⟩

def Procedure.read (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) : Result Procedure := do
  let params ← fn.params.toList.mapM fun (n,t) => do return (n, ← Shape.read types t)
  fromParams types fn params

def widths (ps : Named Shape) := (ps.map (·.2.width)).sum

def Procedure.arity (p : Procedure) := widths p.params

def parameters : Named Shape → Packet → Option Scope
  | [], [] => some []
  | [], _::_ => none
  | (n,d)::ps, args =>
    let value := args.take d.width
    if d.contains value then ((.named n,value) :: ·) <$> parameters ps (args.drop d.width) else none

def arguments (p : Procedure) (args : List UInt64) : Flow :=
  match parameters p.params args with
  | none => .inr (.answer none)
  | some vars => .inl vars

def Procedure.run (p : Procedure) : Region Event (List UInt64) Flow :=
  Region.seq (.pure (arguments p)) (.cases p.body.run (.pure Sum.inr))

/-- One activation with its ordered call requests and responses. A loop
    can contribute an arbitrary finite number of requests. -/
def Procedure.yields (p : Procedure) (args : List UInt64) (trace : List Event) (result : Option Packet) :=
  p.run args trace (.inr (.answer result))

/-- A completed execution requiring no external answers. -/
def Procedure.produces (p : Procedure) (args : List UInt64) (result : Option Packet) :=
  p.run args [] (.inr (.answer result))

def Procedure.returns (p : Procedure) (args : List UInt64) (result : Option UInt64) :=
  p.produces args (Packet.atom result)

end Vive.Compiler.Correspondence.Lexical
