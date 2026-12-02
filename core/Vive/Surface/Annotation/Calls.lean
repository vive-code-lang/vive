-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes
import Vive.Surface.Elaboration.Calls
import Vive.Surface.Elaboration.Environment

/-! On-demand typing derivations for resolved value bodies. They refer to
    the actual site map and signatures consumed by lowering. -/
namespace Vive.Surface.Annotation
open Elaboration

structure Failure where
  site : Site
  reason : String
  deriving Repr

abbrev Instances := Std.HashMap String TemplateOrigin
structure Locals where
  names : Std.HashMap String (Ty × Bool × (Nat × Nat)) := {}
  group : Option String := none

def Locals.insert (vars : Locals) (name : Token) (ty : Ty) (observation := false) :=
  {vars with names := vars.names.insert name.text (ty,observation,name.toSite.key)}

def Locals.formals (header : FunctionDecl) (f : CheckedFunction) : Locals :=
  (header.params.zip f.params).foldl (fun ctx (p,(_,ty)) => ctx.insert p.name ty) {}

structure Context where
  env : TypeEnv
  instances : Instances
  fn : CheckedFunction

/-- Reads and awaits must refer to the exact lexical binder, even when
    two shadows have the same spelling and the same type. -/
abbrev Refers (c : Context) (vars : Locals) (n : Token) (ty : Ty) (observation := false) :=
  vars.names[n.text]?.map (fun (t,obs,key) => (t,obs,some key)) =
    some (ty,observation,c.fn.origins[n.toSite.key]?.map (·.toSite.key))

abbrev Binding (c : Context) (name : Token) (ty : Ty) := c.fn.bindings[name.toSite.key]? = some ty

abbrev Check (p : Prop) := Except Failure (PLift p)

def require (site : Site) (reason : String) (p : Prop) [Decidable p] : Check p :=
  if h : p then .ok ⟨h⟩ else .error ⟨site,reason⟩

def each {p : α → Prop} (xs : List α)
    (check : ∀ x ∈ xs, Check (p x)) : Check (∀ x ∈ xs, p x) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x::ys =>
    let head ← check x (by simp)
    let tail ← each ys (fun y h => check y (by simp [h]))
    return ⟨by simpa using And.intro head.down tail.down⟩

def Context.type (c : Context) (e : Expr) :=
  (c.fn.exprs[e.site.key]?.map (·.type)).getD .rawWord

def Context.label (c : Context) (e : Expr) :=
  c.fn.exprs[e.site.key]?.map (·.call)

/-- Every covered expression has an entry. The default of 'type' can only
    matter on an expression for which no derivation exists. -/
abbrev Plain (c : Context) (e : Expr) := c.label e = some none

abbrev boolean := Ty.named "Bool"
abbrev Numeric (env : TypeEnv) (ty : Ty) := (env.domain ty).isSome = true
abbrev Word (env : TypeEnv) (ty : Ty) := (env.domain ty).map (fun d => (d.lower,d.upper)) = some (0,2^64-1)

private def positions (f : FunctionDecl) : List (Option String) :=
  (f.result :: f.params.toList.map (·.type)).map fun ref =>
    match ref with | some (.named t) => some t.text | _ => none

private def closed (env : TypeEnv) (o : TemplateOrigin) (name : String) :=
  if name == o.binder then o.argument else env.asType name

private def contract (sig : FunctionType) : List (Option Ty) :=
  (sig.result :: sig.params.toList.map (·.2)).map some

/-- The result is position zero. At least one position must refer to the
    binder for an instance to have a unique numeric argument. -/
def Instantiates (env : TypeEnv) (o : TemplateOrigin) (sig : FunctionType) : Prop :=
  match o.source.value with
  | .function header =>
    header.typeParameters.map (·.text) = #[o.binder] ∧ Numeric env o.argument ∧
    sig.params.all (fun p => env.isScalar p.2) ∧ header.params.map (·.name.text) = sig.params.map (·.1) ∧
    some o.binder ∈ positions header ∧
    (positions header).map (·.map (closed env o)) = contract sig
  | _ => False

instance : Decidable (Instantiates env o sig) := by
  unfold Instantiates
  split <;> infer_instance

/-- Binding to an equal-range domain with a different name cannot yield
    the same instantiated signature. -/
theorem Instantiates.unique (h : Instantiates env o sig)
    (other : Instantiates env {o with argument := t} sig) : o.argument = t := by
  unfold Instantiates at h other
  split at h
  · next header he =>
    simp only [he] at other
    obtain ⟨_,_,_,_,present,instance₁⟩ := h
    obtain ⟨_,_,_,_,_,instance₂⟩ := other
    have binder := List.map_eq_map_iff.mp (instance₁.trans instance₂.symm) (some o.binder) present
    simpa [closed] using binder
  · exact h.elim

theorem Instantiates.scalar (h : Instantiates env o sig) : sig.params.all (fun p => env.isScalar p.2) := by
  unfold Instantiates at h
  split at h
  · exact h.2.2.1
  · exact h.elim

def Requested (c : Context) (token : Token) (o : TemplateOrigin) : Prop :=
  ∃ request ∈ o.requests, request.functionName = c.fn.decl.name.text ∧
    request.path = c.fn.path ∧ request.site.key = token.toSite.key

inductive Selected (c : Context) (token : Token) (name : String) (sig : FunctionType) : Prop where
  | monomorphic (nameEq : name = token.text) (ordinary : c.instances[name]? = none)
  | instanceOf (found : c.instances[name]? = some o) (same : o.declaration = token.text)
      (origin : Requested c token o) (specialized : Instantiates c.env o sig)

def select (c : Context) (token : Token) (name : String) (sig : FunctionType) :
    Check (Selected c token name sig) := do
  match found : c.instances[name]? with
  | none =>
    let eq ← require token.toSite "target differs from the resolved name" (name = token.text)
    return ⟨.monomorphic eq.down found⟩
  | some o =>
    let eq ← require token.toSite "target belongs to another numeric scheme" (o.declaration = token.text)
    let req ← require token.toSite "no instance request from this call" (o.requests.any (fun r =>
      decide (r.functionName = c.fn.decl.name.text ∧ r.path = c.fn.path ∧ r.site.key = token.toSite.key)) = true)
    let closed ← require token.toSite "instance differs from its authored signature" (Instantiates c.env o sig)
    have origin : Requested c token o := by
      have h := req.down
      simp at h
      obtain ⟨i,b,hit⟩ := h
      exact ⟨o.requests[i],Array.getElem_mem b,hit⟩
    return ⟨.instanceOf found eq.down origin closed.down⟩

/-- A read-only byte parameter accepts an editable actual. Every other
    argument must preserve its nominal identity. -/
def Arguments (sig : FunctionType) (actuals : Array Ty) : Prop :=
  sig.params.size = actuals.size ∧ ∀ i : Fin sig.params.size,
    actuals[i.val]? = some sig.params[i.val].2 ∨
    (sig.modes[i.val]?.map (·.spelling) = some "view" ∧
      sig.params[i.val].2 = .view .bytes ∧ actuals[i.val]? = some (.view .mutableBytes))

instance : Decidable (Arguments sig actuals) := by unfold Arguments; infer_instance

theorem Arguments.exact {env : TypeEnv} (h : Arguments sig actuals) (scalar : sig.params.all (fun p => env.isScalar p.2)) :
    sig.params.map (·.2) = actuals := by
  refine Array.ext (by simpa using h.1) ?_
  intro i a b
  have bound : i < sig.params.size := by simpa using a
  have here := h.2 ⟨i,bound⟩
  rcases here with eq | ⟨_,view,_⟩
  · simpa [Array.getElem?_eq_getElem b] using eq.symm
  · have num := Array.all_eq_true.mp scalar i bound
    change sig.params[i].2 = _ at view
    simp [view,TypeEnv.isScalar,TypeEnv.domain] at num

inductive Application (c : Context) (token : Token) (actuals : Array Ty) : CallTarget → Ty → Prop where
  | constructor (tag : Calls.First c.env token ty i)
      (args : ((c.env.alternatives ty)[i]?).map (·.2) = some actuals) :
      Application c token actuals (.alternative ty i) ty
  | record (name : c.env.asType token.text = ty) (declared : c.env.isRecord ty)
      (args : (c.env.fields ty).map (·.2) = actuals) :
      Application c token actuals (.record ty) ty
  | conversion (name : c.env.asType token.text = toType) (numeric : Numeric c.env toType)
      (source : Numeric c.env fromType ∨ fromType = .rawWord) (args : actuals = #[fromType]) :
      Application c token actuals (.convert toType) toType
  | lanes (op : Core.IR.LaneOp.parse? token.text = some lane)
      (word : Word c.env ty) (inputs : actuals = Array.replicate (if lane.unary then 2 else 3) ty) :
      Application c token actuals .lanes ty
  | procedure (found : c.env.signatures[name]? = some sig) (sel : Selected c token name sig)
      (args : Arguments sig actuals) :
      Application c token actuals (.procedure name) sig.result

def application (c : Context) (t : Token) (args : Array Ty) (target : CallTarget) (out : Ty) :
    Check (Application c t args target out) := do
  let site := t.toSite
  match target with
  | .alternative ty i =>
    let scope : Calls.Scope := ⟨c.env,none,{},{}⟩
    let hit ← require site "outcome alternative disagrees with the result" (scope.tag? (some out) t = some (ty,i))
    let params ← require site "wrong constructor payload" (((c.env.alternatives ty)[i]?).map (·.2) = some args)
    have both := (Calls.tag_iff ..).mp hit.down
    return ⟨Option.some.inj both.1.symm ▸ .constructor both.2 params.down⟩
  | .record ty =>
    let ok ← require site "record constructor differs from the declaration"
      (c.env.asType t.text = ty ∧ c.env.isRecord ty ∧ (c.env.fields ty).map (·.2) = args ∧ ty = out)
    return ⟨ok.down.2.2.2 ▸ .record ok.down.1 ok.down.2.1 ok.down.2.2.1⟩
  | .convert ty =>
    let input := args[0]?.getD .rawWord
    let ok ← require site "conversion must name its result and have one numeric input"
      (c.env.asType t.text = ty ∧ Numeric c.env ty ∧ (Numeric c.env input ∨ input = .rawWord) ∧ args = #[input] ∧ ty = out)
    return ⟨ok.down.2.2.2.2 ▸ .conversion ok.down.1 ok.down.2.1 ok.down.2.2.1 ok.down.2.2.2.1⟩
  | .procedure name =>
    match found : c.env.signatures[name]? with
    | none => throw ⟨site,s!"no closed signature for {name}"⟩
    | some sig =>
      let selected ← select c t name sig
      let ok ← require site s!"call differs from the signature of {name}" (Arguments sig args ∧ sig.result = out)
      return ⟨ok.down.2 ▸ .procedure found selected.down ok.down.1⟩
  | .lanes =>
    match found : Core.IR.LaneOp.parse? t.text with
    | none => throw ⟨site,"unknown lane operation"⟩
    | some lane =>
      let ok ← require site "lane operations require full unsigned words"
        (Word c.env out ∧ args = Array.replicate (if lane.unary then 2 else 3) out)
      return ⟨.lanes found ok.down.1 ok.down.2⟩

end Vive.Surface.Annotation
