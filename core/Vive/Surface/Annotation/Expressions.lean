-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Zipped
import Vive.Core.ByteLayout
import Vive.Surface.Annotation.Calls
import Vive.Surface.Types.Cases

namespace Vive.Surface.Annotation
open Elaboration

def literal? : Expr → Bool
  | .literal .. => true | _ => false

def Unary (env : TypeEnv) (op : String) (literal : Bool) (ty : Ty) : Prop :=
  (op = "!" ∧ ty = boolean) ∨
  (op = "~" ∧ Numeric env ty) ∨
  (op = "-" ∧ Numeric env ty ∧ (literal ∨ (env.domain ty).any (·.lower < 0)))

instance : Decidable (Unary env op lit t) := by unfold Unary; infer_instance

def Wrapping (env : TypeEnv) (ty : Ty) : Prop :=
  (env.domain ty).any NumericDomain.allowsWrapping

instance : Decidable (Wrapping env ty) := by unfold Wrapping; infer_instance

def Binary (env : TypeEnv) (op : String) (lhs rhs out : Ty) : Prop :=
  (lhs = out ∧ (Numeric env rhs ∨ rhs = .rawWord) ∧
    ((op ∈ ["<<",">>"] ∧ Numeric env lhs) ∨ (op ∈ ["<<%",">>%"] ∧ Wrapping env lhs))) ∨
  (lhs = rhs ∧
    ((op ∈ ["&&","||"] ∧ lhs = boolean ∧ out = boolean) ∨
     (op ∈ ["==","!="] ∧ (env.isScalar lhs ∨ lhs = .text) ∧ out = boolean) ∨
     (op ∈ ["<",">","<=",">="] ∧ Numeric env lhs ∧ out = boolean) ∨
     (op ∈ ["+%","-%","*%"] ∧ Wrapping env lhs ∧ out = lhs) ∨
     (op ∈ ["+","-","*","/","%","&","|","^"] ∧ Numeric env lhs ∧ out = lhs)))

instance : Decidable (Binary env op x y t) := by unfold Binary; infer_instance

def field? (env : TypeEnv) (root : Ty) (name : String) : Option Ty :=
  match root with
  | .view kind =>
    if name == "len" then some .rawWord
    else if kind != .words && (Core.ByteLayout.parse name).toOption.any (· != .u8) then some root
    else none
  | .hostSlice _ => if name == "len" then some .rawWord else none
  | .host schema => (env.hosts.member schema name).toOption
  | .named n =>
    if name == "value" && env.residents[n]?.any (·.kind == .word) then some .rawWord
    else (env.fields root).find? (·.1 == name) |>.map (·.2)
  | _ => none

def indexed? : Ty → Option Ty
  | .view _ => some .rawWord
  | .hostSlice ty => some ty
  | _ => none

/-- A selector either retains its exact field type or carries a checked
    conversion from an untyped word to the recorded numeric type. -/
def Projection (c : Context) (e : Expr) (source : Option Ty) : Prop :=
  (Plain c e ∧ source = some (c.type e)) ∨
  (c.label e = some (some .convert) ∧ source = some .rawWord ∧ Numeric c.env (c.type e))

instance : Decidable (Projection c e source) := by unfold Projection; infer_instance

private theorem Projection.seen (h : Projection c e source) : (c.label e).isSome := by
  rcases h with ⟨seen, _⟩ | ⟨seen, _⟩ <;> rw [seen] <;> rfl

abbrev Position (c : Context) (e : Expr) := Numeric c.env (c.type e) ∨ c.type e = .rawWord

def staticLaneWidth (args : Array Expr) : Bool :=
  match args.back? with
  | some (.literal _ n) => n == 8 || n == 16 || n == 32
  | _ => false

def propagated? (returning : Ty) (input : Ty) : Option Ty :=
  match returning,input with
  | .result _ err, .result ok e => if err == e then some ok else none
  | _,_ => none

def bindings (ctx : Locals) (ns : Array Token) (fields : Array Ty) : Locals :=
  Analysis.Zipped.foldlArray ns fields ctx fun acc x t => if x.text == "_" then acc else acc.insert x t

def Binds (c : Context) (ns : Array Token) (fields : Array Ty) : Prop :=
  ns.size = fields.size ∧
    Analysis.Zipped.allArray ns fields (fun x t => x.text == "_" || c.fn.bindings[x.toSite.key]? == some t)

instance : Decidable (Binds c ns fields) := by unfold Binds; infer_instance

def Context.arm (c : Context) (ty : Ty) (tag : Token) :=
  ((c.env.matchCases ty).find? (·.1 == tag.text)).map (·.2)

def Context.Exhaustive (c : Context) (ty : Ty) (tags : Array String) :=
  !(c.env.matchCases ty).isEmpty ∧ tags.toList.Perm ((c.env.matchCases ty).map (·.1)).toList

instance : Decidable (Context.Exhaustive c t ts) := by unfold Context.Exhaustive; infer_instance

def Context.payload (c : Context) (ty : Ty) (tag : Token) :=
  (c.arm ty tag).getD #[]

abbrev Pattern (c : Context) (ty : Ty) (tag : Token) (ns : Array Token) :=
  (c.arm ty tag).isSome = true ∧ Binds c ns (c.payload ty tag)

abbrev ExprArm := Token × Array Token × Token × Expr

/-- A derivation checks the resolved declaration, the lexical environment
    and every operand. Assignment changes a value, never its nominal type. -/
inductive Typed (c : Context) : Locals → Expr → Prop where
  | literal (seen : Plain c (.literal s n))
      (numeric : Numeric c.env (c.type (.literal s n)) ∨ c.type (.literal s n) = .rawWord) :
      Typed c vars (.literal s n)
  | boolean (seen : Plain c (.boolean s b)) (type : c.type (.boolean s b) = .named "Bool") :
      Typed c vars (.boolean s b)
  | name (seen : Plain c (.name t)) (bound : Binding c t (c.type (.name t)) ∧ Refers c vars t (c.type (.name t))) :
      Typed c vars (.name t)
  | unary (seen : Plain c (.unary t e)) (arg : Typed c vars e)
      (op : Unary c.env t.text (literal? e) (c.type e)) (same : c.type e = c.type (.unary t e)) :
      Typed c vars (.unary t e)
  | binary (seen : Plain c (.binary t a b)) (left : Typed c vars a) (right : Typed c vars b)
      (op : Binary c.env t.text (c.type a) (c.type b) (c.type (.binary t a b))) :
      Typed c vars (.binary t a b)
  | call (seen : c.label (.call n args) = some (some target))
      (valid : Application c n (args.map c.type) target (c.type (.call n args)))
      (width : target = .lanes → staticLaneWidth args)
      (actuals : ∀ a ∈ args.toList, Typed c vars a) :
      Typed c vars (.call n args)
  | field (root : Typed c vars e)
      (present : Projection c (.field e t) (field? c.env (c.type e) t.text)) :
      Typed c vars (.field e t)
  | index (root : Typed c vars e) (idx : Typed c vars pos)
      (view : Projection c (.index e s pos) (indexed? (c.type e))) (num : Position c pos) :
      Typed c vars (.index e s pos)
  | window (seen : Plain c (.window e s lo hi)) (root : Typed c vars e)
      (left : Typed c vars lo) (right : Typed c vars hi)
      (valid : (c.type e matches .view _) ∧ c.type (.window e s lo hi) = c.type e ∧
        Position c lo ∧ Position c hi) :
      Typed c vars (.window e s lo hi)
  | awaitTask (seen : Plain c (.awaitTask t (.name n)))
      (payload : Refers c vars n (c.type (.awaitTask t (.name n))) true) :
      Typed c vars (.awaitTask t (.name n))
  | propagate (seen : Plain c (.propagate t e)) (inner : Typed c vars e)
      (valid : propagated? c.fn.result (c.type e) = some (c.type (.propagate t e))) :
      Typed c vars (.propagate t e)
  | matchValue (seen : Plain c (.matchValue t e arms)) (input : Typed c vars e)
      (all : c.Exhaustive (c.type e) (arms.map (·.1.text)))
      (patterns : ∀ a : ExprArm, a ∈ arms.toList →
        Pattern c (c.type e) a.1 a.2.1 ∧ c.type a.2.2.2 = c.type (.matchValue t e arms))
      (each : ∀ a : ExprArm, a ∈ arms.toList →
        Typed c (bindings vars a.2.1 (c.payload (c.type e) a.1)) a.2.2.2) :
      Typed c vars (.matchValue t e arms)

def ordinary (c : Context) (e : Expr) : Check (Plain c e) :=
  require e.site "missing ordinary expression annotation" _

def derive (c : Context) (vars : Locals) (expr : Expr) : Check (Typed c vars expr) := do
  match expr with
  | .literal s v =>
    let e := Expr.literal s v
    let seen ← ordinary c e
    let ok ← require e.site "integer requires a numeric type" (Numeric c.env (c.type e) ∨ c.type e = .rawWord)
    return ⟨.literal seen.down ok.down⟩
  | .boolean s v =>
    let e := Expr.boolean s v
    let seen ← ordinary c e
    let ok ← require e.site "boolean requires Bool" (c.type e = boolean)
    return ⟨.boolean seen.down ok.down⟩
  | .name t =>
    let e := Expr.name t
    let seen ← ordinary c e
    let ok ← require e.site s!"type differs from the binding of {t.text}" (Binding c t (c.type e) ∧ Refers c vars t (c.type e))
    return ⟨.name seen.down ok.down⟩
  | .unary t a =>
    let e := Expr.unary t a
    let seen ← ordinary c e
    let arg ← derive c vars a
    let ok ← require e.site s!"invalid types for {t.text}"
      (Unary c.env t.text (literal? a) (c.type a) ∧ c.type a = c.type e)
    return ⟨.unary seen.down arg.down ok.down.1 ok.down.2⟩
  | .binary t a b =>
    let e := Expr.binary t a b
    let seen ← ordinary c e
    let left ← derive c vars a
    let right ← derive c vars b
    let ok ← require e.site s!"invalid types for {t.text}" (Binary c.env t.text (c.type a) (c.type b) (c.type e))
    return ⟨.binary seen.down left.down right.down ok.down⟩
  | .call t args =>
    let e := Expr.call t args
    match target : c.label e with
    | some (some k) =>
      let all ← each args.toList (fun a _m => derive c vars a)
      let ok ← application c t (args.map c.type) k (c.type e)
      let width ← require e.site "lane width must be 8, 16 or 32" (k = .lanes → staticLaneWidth args)
      return ⟨.call target ok.down width.down all.down⟩
    | _ => throw ⟨e.site,"missing call annotation"⟩
  | .field a t =>
    let e := Expr.field a t
    let arg ← derive c vars a
    let ok ← require e.site s!"cannot derive the type of field {t.text}" (Projection c e (field? c.env (c.type a) t.text))
    return ⟨.field arg.down ok.down⟩
  | .index a tok pos =>
    let e := Expr.index a tok pos
    let root ← derive c vars a
    let idx ← derive c vars pos
    let ok ← require e.site "invalid index or element type"
      (Projection c e (indexed? (c.type a)) ∧ Position c pos)
    return ⟨.index root.down idx.down ok.down.1 ok.down.2⟩
  | .window a site lo hi =>
    let e := Expr.window a site lo hi
    let seen ← ordinary c e
    let root ← derive c vars a
    let left ← derive c vars lo
    let right ← derive c vars hi
    let ok ← require site "window changes its view type or lacks numeric endpoints"
      ((c.type a matches .view _) ∧ c.type e = c.type a ∧ Position c lo ∧ Position c hi)
    return ⟨.window seen.down root.down left.down right.down ok.down⟩
  | .awaitTask t (.name n) =>
    let e := Expr.awaitTask t (.name n)
    let seen ← ordinary c e
    let payload ← require n.toSite "await differs from its launch binding" (Refers c vars n (c.type e) true)
    return ⟨.awaitTask seen.down payload.down⟩
  | .propagate tok a =>
    let e := Expr.propagate tok a
    let seen ← ordinary c e
    let arg ← derive c vars a
    let ok ← require e.site "Result propagation changes the payload or error type"
      (propagated? c.fn.result (c.type a) = some (c.type e))
    return ⟨.propagate seen.down arg.down ok.down⟩
  | .matchValue tok a arms =>
    let e := Expr.matchValue tok a arms
    let seen ← ordinary c e
    let input ← derive c vars a
    let all ← require e.site "match does not cover each alternative once" (c.Exhaustive (c.type a) (arms.map (·.1.text)))
    let patterns ← each arms.toList fun arm _ => require arm.1.toSite "wrong match payload or result"
      (Pattern c (c.type a) arm.1 arm.2.1 ∧ c.type arm.2.2.2 = c.type e)
    let bodies ← each arms.toList fun arm _m =>
      derive c (bindings vars arm.2.1 (c.payload (c.type a) arm.1)) arm.2.2.2
    return ⟨.matchValue seen.down input.down all.down patterns.down bodies.down⟩
  | .spawn .. | .awaitTask .. => throw ⟨expr.site,"expected a named await or a scoped launch"⟩
termination_by sizeOf expr

decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals have sm := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp _m)
  · omega
  · rcases arm with ⟨_,_,_,_⟩
    simp at sm ⊢
    omega

/-- No erased or missing site can justify a successful derivation. -/
theorem Typed.recorded (h : Typed c vars e) :
    ∃ entry, c.fn.exprs[e.site.key]? = some entry ∧ entry.type = c.type e := by
  have seen : (c.label e).isSome := by
    cases h <;> first
      | exact Projection.seen (by assumption)
      | simp_all only [Plain, Option.isSome_some]
  cases eq : c.fn.exprs[e.site.key]? with
  | none => simp [Context.label,eq] at seen
  | some entry => exact ⟨entry,rfl,by simp [Context.type,eq]⟩

/-- In particular, each procedure occurrence respects the ordered nominal
    argument and result types of the resolved or instantiated signature. -/
theorem Typed.procedure {name : String} (h : Typed c vars (.call n args))
    (target : c.label (.call n args) = some (some (.procedure name))) :
    ∃ sig, c.env.signatures[name]? = some sig ∧ Selected c n name sig ∧
      Arguments sig (args.map c.type) ∧ sig.result = c.type (.call n args) ∧
      ∀ a ∈ args.toList, Typed c vars a := by
  cases h with
  | call hit app _ children =>
    have kind := Option.some.inj (Option.some.inj (hit.symm.trans target))
    rw [kind] at app
    generalize out : c.type (.call n args) = result at app
    cases app with
    | procedure found sel eq => exact ⟨_,found,sel,eq,rfl,children⟩

theorem Typed.numericInstance {callee : String} (h : Typed c vars (.call n args))
    (target : c.label (.call n args) = some (some (.procedure callee)))
    (record : c.instances[callee]? = some origin) :
    origin.declaration = n.text ∧ Requested c n origin ∧
    ∃ sig, c.env.signatures[callee]? = some sig ∧ sig.params.map (·.2) = args.map c.type ∧
      sig.result = c.type (.call n args) ∧ Instantiates c.env origin sig ∧
      ∀ ty, Instantiates c.env {origin with argument := ty} sig → origin.argument = ty := by
  obtain ⟨sig,found,sel,inputs,output,_⟩ := h.procedure target
  cases sel with
  | monomorphic _ ordinary => rw [record] at ordinary; cases ordinary
  | instanceOf o same request inst =>
    cases Option.some.inj (o.symm.trans record)
    exact ⟨same,request,sig,found,inputs.exact inst.scalar,output,inst,fun _ consistent => inst.unique consistent⟩

end Vive.Surface.Annotation
