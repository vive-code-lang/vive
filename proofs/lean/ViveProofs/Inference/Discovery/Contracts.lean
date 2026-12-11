-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Actions

/-! A source assignment gives each monomorphic declaration one ordered
    list of parameter types and one result. A template chooses its
    binder separately at each occurrence. The equations below describe
    discovery, before the body checker tests modes and restrictions. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

abbrev Formal := Token × Var × ParamMode
abbrev Names := String → Option Ty
abbrev Contracts := Token → List Ty → Ty → Prop

def actualTypes (σ : Assignment) (f : Signature) := f.params.toList.map (fun p => σ p.2.1)

def arity (op : Vive.Core.IR.LaneOp) := if op.unary then 2 else 3

inductive Contract (lang : Language) (σ : Assignment) (name : Token) : List Ty → Ty → Prop where
  | procedure (head : Calls.Named lang.calls name (.procedure f)) :
      Contract lang σ name (actualTypes σ f) (σ f.result)
  | template (head : Calls.Named lang.calls name (.template f)) (binder : Ty) :
      Contract lang σ name (f.parameterTypes.toList.map (·.getD binder)) (f.resultType.getD binder)
  | record (head : Calls.Named lang.calls name (.record t)) :
      Contract lang σ name ((lang.calls.env.fields t).toList.map Prod.snd) t
  | conversion (head : Calls.Named lang.calls name (.conversion t)) (fromTy : Ty) :
      Contract lang σ name [fromTy] t
  | lanes (head : Calls.Named lang.calls name .unknown) (named : Lanes.parse? name = some op) (t : Ty) :
      Contract lang σ name (List.replicate (arity op) t) t

def HeaderSlots (n : Nat) (f : Signature) := f.result < n ∧ ∀ p ∈ f.params, p.2.1 < n

def Headers (n : Nat) (lang : Language) :=
  ∀ (name : String) (f : Signature), lang.calls.signatures[name]? = some f → HeaderSlots n f

theorem Headers.grow (h : Headers n lang) (size : n ≤ m) : Headers m lang := by
  intro name f hit
  exact ⟨Nat.lt_of_lt_of_le (h _ _ hit).1 size, fun p mem => Nat.lt_of_lt_of_le ((h _ _ hit).2 p mem) size⟩

theorem HeaderSlots.args (h : HeaderSlots n f) (same : AgreesOn n σ τ) : actualTypes τ f = actualTypes σ f :=
  List.map_congr_left fun p mem => same _ (h.2 p (by simpa using mem))

theorem Headers.contracts (h : Headers n lang) : Captures n (Contract lang) := by
  intro σ τ same
  have holds (σ τ) (same : AgreesOn n σ τ) (name inputs result) :
      Contract lang σ name inputs result → Contract lang τ name inputs result := by
    intro given
    cases given with
    | procedure head =>
      have slots := h _ _ head.2.2
      rw [← slots.args same, ← same _ slots.1]
      exact .procedure head
    | template head binder => exact .template head binder
    | record head => exact .record head
    | conversion head fromTy => exact .conversion head fromTy
    | lanes head found _ => exact .lanes head found _
  funext name slots result
  exact propext ⟨holds τ σ (fun i hi => (same i hi).symm) name slots result, holds σ τ same name slots result⟩

theorem named_unique (h : Calls.Named lang name x) (k : Calls.Named lang name y) : x = y := by
  have which (z) (h : Calls.Named lang name z) : lang.target none name = z :=
    (Calls.selected_iff ..).mpr (.inr ⟨by simp, h⟩)
  exact (which _ h).symm.trans (which _ k)

theorem Contract.of_procedure (h : Contract lang σ name inputs result)
    (head : Calls.Named lang.calls name (.procedure f)) : inputs = actualTypes σ f ∧ result = σ f.result := by
  cases h with
  | procedure found =>
    cases Calls.Target.procedure.inj (named_unique found head)
    exact ⟨rfl, rfl⟩
  | template found _ => cases named_unique found head
  | record found => cases named_unique found head
  | conversion found _ => cases named_unique found head
  | lanes found _ _ => cases named_unique found head

/-- Any expected type chooses the same call head. The profile excludes
    spellings that can name a contextual outcome constructor. -/
structure Unambiguous (lang : Language) (name : Token) : Prop where
  immediate : lang.tags.contains name.tagName = false
  distinct : ∀ ty i, ¬Calls.First lang.calls.env name ty i

theorem Unambiguous.target {target : Calls.Target} (h : Unambiguous lang name) (head : Calls.Named lang.calls name target)
    (expected : Option Ty) : (lang.calls.select expected name).val = target :=
  (Calls.selected_iff ..).mpr (.inr ⟨fun ty i _ => h.distinct ty i, head⟩)

def named (q : Data) (σ : Assignment) : Names := fun key => q.locals[key]?.map σ

def bindName (names : Names) (key : String) (ty : Ty) : Names :=
  fun k => if key = k then some ty else names k

def Locals (q : Data) := ∀ (k : String) (i : Var), q.locals[k]? = some i → i < width q

theorem Locals.stable (h : Locals q) : Captures (width q) (named q) := by
  intro σ τ same
  funext k
  unfold named
  cases e : q.locals[k]? with
  | none => rfl
  | some i => simp [same i (h k i e)]

theorem named_eq {q z : Data} (same : z.locals = q.locals) : named z = named q := by
  unfold named
  rw [same]

structure Inputs (lang : Language) (keys : List String) (q : Data) : Prop where
  language : language q = lang
  bounded : bounded q
  headers : Headers (width q) lang
  locals : Locals q
  names : ∀ k ∈ keys, ∃ i, q.locals[k]? = some i

theorem Inputs.after {q z : Snapshot old} (h : Inputs lang keys q) (g : Growth q z) (kept : z.locals = q.locals) :
    Inputs lang keys z :=
  ⟨g.language.trans h.language, g.bounded, h.headers.grow g.size,
    fun k i hit => Nat.lt_of_lt_of_le (h.locals k i (kept ▸ hit)) g.size, by simpa [kept] using h.names⟩

abbrev Each (p : α → β → Prop) (xs : List α) (ys : List β) :=
  ∀ pair ∈ xs.zip ys, p pair.1 pair.2

theorem each_map (p : α → β → Prop) (xs : List α) (ys : List γ) (f : γ → β) :
    Each p xs (ys.map f) ↔ Each (fun x y => p x (f y)) xs ys := by
  induction xs generalizing ys with
  | nil => simp [Each]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Each]
    | cons y ys =>
      simp only [Each, List.map_cons, List.zip_cons_cons, List.forall_mem_cons]
      exact and_congr_right fun _ => ih ys

inductive BinaryKind where
  | logic | comparison | shift | uniform

def kind (op : String) : BinaryKind :=
  if ["&&","||"].contains op then .logic
  else if ["<","<=",">",">=","==","!="].contains op then .comparison
  else if ["<<",">>","<<%",">>%"].contains op then .shift
  else .uniform

def BinaryKind.agrees : BinaryKind → Ty → Ty → Ty → Prop
  | .logic, a, b, t => a = boolTy ∧ b = boolTy ∧ t = boolTy
  | .comparison, a, b, t => a = b ∧ t = boolTy
  | .shift, a, _, t => a = t
  | .uniform, a, b, t => a = t ∧ b = t

/-- Lexical type equalities before the ordinary body checks. Numbers
    are initially free, and each call agrees with its ground contract. -/
inductive Value (hs : Contracts) (scope : Names) : Expr → Ty → Prop where
  | name (hit : scope t.text = some ty) : Value hs scope (.name t) ty
  | number : Value hs scope (.literal s n) ty
  | boolean : Value hs scope (.boolean s b) boolTy
  | unary (arg : Value hs scope e ty) (bool : op.text = "!" → ty = boolTy) :
      Value hs scope (.unary op e) ty
  | binary (lhs : Value hs scope x a) (rhs : Value hs scope y b) (common : (kind op.text).agrees a b ty) :
      Value hs scope (.binary op x y) ty
  | launch (worker : Value hs scope (.call n args) ty) :
      Value hs scope (.propagate mark (.spawn group #[.ret site (some (.call n args))])) ty
  | await (observation : Value hs scope (.name t) ty) : Value hs scope (.awaitTask mark (.name t)) ty
  | call (signature : hs name inputs result) (arity : args.size = inputs.length)
      (ordered : ∀ pair ∈ args.toList.zip inputs, Value hs scope pair.1 pair.2) :
      Value hs scope (.call name args) result

def PackedArity (t : Token) (args : Array Expr) := ∃ op, Lanes.parse? t = some op ∧ args.size = arity op

/-- Calls and lexical uses whose selection can be justified before
    discovering any omitted slot. -/
inductive Static (lang : Language) (keys : List String) : Expr → Prop where
  | name (visible : t.text ∈ keys) : Static lang keys (.name t)
  | number : Static lang keys (.literal s n)
  | boolean : Static lang keys (.boolean s b)
  | unary (e : Static lang keys arg) : Static lang keys (.unary op arg)
  | binary (x : Static lang keys lhs) (y : Static lang keys rhs) : Static lang keys (.binary op lhs rhs)
  | launch (worker : Static lang keys (.call n args)) :
      Static lang keys (.propagate mark (.spawn group #[.ret site (some (.call n args))]))
  | await (observation : Static lang keys (.name t)) : Static lang keys (.awaitTask mark (.name t))
  | procedure (single : Unambiguous lang t) (head : Calls.Named lang.calls t (.procedure f))
      (arity : args.size = f.params.size) (children : ∀ a ∈ args, Static lang keys a) :
      Static lang keys (.call t args)
  | template (single : Unambiguous lang t) (head : Calls.Named lang.calls t (.template f))
      (arity : args.size = f.parameterTypes.size) (children : ∀ a ∈ args, Static lang keys a) :
      Static lang keys (.call t args)
  | record (single : Unambiguous lang t) (head : Calls.Named lang.calls t (.record r))
      (arity : args.size = (lang.calls.env.fields r).size) (children : ∀ a ∈ args, Static lang keys a) :
      Static lang keys (.call t args)
  | conversion (single : Unambiguous lang t) (head : Calls.Named lang.calls t (.conversion r))
      (arg : Static lang keys a) : Static lang keys (.call t #[a])
  | lanes (single : Unambiguous lang t) (head : Calls.Named lang.calls t .unknown) (valid : PackedArity t args)
      (children : ∀ a ∈ args, Static lang keys a) : Static lang keys (.call t args)

def wanted (lang : Language) (q : Data) (e : Expr) (σ : Assignment) := Value (Contract lang σ) (named q σ) e

theorem Inputs.wanted (h : Inputs lang keys q) (e : Expr) : Captures (width q) (wanted lang q e) := by
  intro σ τ agree
  unfold Discovery.wanted
  rw [h.headers.contracts _ _ agree, h.locals.stable _ _ agree]

theorem value_procedure (head : Calls.Named lang.calls t (.procedure f)) (arity : args.size = f.params.size) :
    Value (Contract lang σ) names (.call t args) ty ↔
      Each (fun a (slot : Formal) => Value (Contract lang σ) names a (σ slot.2.1)) args.toList f.params.toList ∧
      σ f.result = ty := by
  rw [← each_map (Value (Contract lang σ) names) args.toList f.params.toList (fun p => σ p.2.1)]
  constructor
  · intro val
    cases val with
    | call sig count sub =>
      obtain ⟨rfl, rfl⟩ := sig.of_procedure head
      exact ⟨sub, rfl⟩
  · rintro ⟨sub, rfl⟩
    exact .call (.procedure head) (by simp [actualTypes, arity]) sub

end ViveProofs.Inference.Discovery
