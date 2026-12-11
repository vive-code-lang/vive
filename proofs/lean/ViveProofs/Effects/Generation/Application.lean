-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Application
import ViveProofs.Effects.Generation.Solver

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

open Vive.Surface.Elaboration.Calls

@[effect_steps] theorem viewArgument_records (s a b) : Records False (viewArgument s a b) := by
  unfold viewArgument
  preserves_scopes

@[effect_steps] theorem checkValue_records (arg ty mode) : Records False (checkValue arg ty mode) := by
  unfold checkValue
  preserves_scopes

@[effect_steps] theorem reserve_records (call arg roots ty) : Records False (reserve call arg roots ty) := by
  unfold reserve
  preserves_scopes

theorem argument_records (a p m) (value place : Solve Var)
    (v : Records False value) (q : Records False place) :
    Records False (argument a p m value place) := by
  unfold argument
  preserves_scopes

@[effect_steps] theorem slot_records (v ty) : Records False (slot @fresh v ty) := by
  unfold slot
  preserves_scopes

/-- Application selection uses the header read at entry. Nested actuals
    can add requests while preserving this header. -/
private def InHeader (entry q z : Problem) :=
  q.templates = entry.templates → q.functionName = entry.functionName → Change q z False

private abbrev Within (q : Problem) (op : Solve α) := Relates (InHeader q) op

private instance : Std.Refl (InHeader q) := ⟨fun x _ _ => .refl x⟩

private instance : Trans (InHeader q) (InHeader q) (InHeader q) := ⟨fun a b ts fn => by
  have first := a ts fn
  have last := b (first.queue.templates.trans ts) (first.owner.trans fn)
  simpa using first.then last⟩

private theorem uniform (h : Records False op) : Within entry op :=
  ⟨fun ok _ _ => h.success ok⟩

private theorem entry {f : Problem → Solve α} (h : ∀ q, Within q (f q)) : Records False (get >>= f) :=
  ⟨fun ok => (h _).success ok rfl rfl⟩

private theorem call_records (src : Problem) (site : Site) (v : Var) (name : String)
    (ordinary : name ∉ src.templates) :
    Within src (do
      modify fun q => {q with calls := q.calls.insert name}
      note site v (some (.procedure name))) := by
  constructor
  intro q x z ok ts _
  refine procedure_change (Records.pure v) (fun q => {q with calls := q.calls.insert name})
    rfl rfl rfl rfl rfl (.same rfl rfl) ?_ ok
  intro mem
  change name ∈ q.templates at mem
  exact (ordinary (ts ▸ mem)).elim

private theorem template_records (src : Problem) (req : TemplateCall) (t : Token) (v : Var) (ty : Option Ty)
    (owner : req.functionName = src.functionName) (site : req.site = t.toSite) (name : req.template = t) :
    Within src (do
      modify fun st => {st with templateCalls := st.templateCalls.push req, calls := st.calls.insert t.text}
      let result ← slot @fresh v ty
      note t.toSite result (some (.procedure t.text))) := by
  constructor
  intro q x z ok _ fn
  let put := fun q : Problem => {q with templateCalls := q.templateCalls.push req,calls := q.calls.insert t.text}
  refine procedure_change (slot_records v ty) put rfl rfl rfl rfl rfl ⟨rfl, by simp [put]⟩ ?_ ok
  intro _
  exact ⟨req,by simp [put],owner.trans fn.symm,by rw [site],by rw [name]⟩

private theorem ordinary_name (h : Selects scope ctx t (.procedure f)) : t.text ∉ scope.templates := by
  rcases h with ⟨_,_,_,_,bad⟩ | ⟨_,_,missing,_⟩
  · cases bad
  intro mem
  have found : scope.templates[t.text]? = some scope.templates[t.text] := Std.HashMap.getElem?_eq_some_getElem
  rw [missing] at found
  cases found

private theorem context_ok {entry : Problem} (expected : Option Var) (next : Option Ty → Solve α)
    (ok : ∀ ctx, Within entry (next ctx)) :
    Within entry (match expected with
      | some v => typeOf v >>= next
      | none => pure none >>= next) := by
  cases expected with
  | some v => exact Relates.bind (uniform (typeOf_records _)) ok
  | none => exact ok none

local macro "header_steps" : tactic => `(tactic|
  repeat' first
    | (with_reducible apply call_records; assumption)
    | (with_reducible apply template_records <;> rfl)
    | flow_control Relates.bind
    | (apply uniform; simp only [effect_steps, *]; done)
    | (apply uniform; with_reducible apply argument_records <;> preserves_scopes <;> done)
    | exact Change.fixed rfl rfl
    | flow_local)

/-- An application records its procedure edge together with its typed site.
    Each nested actual may contribute its own edges. -/
theorem generate_records (t : Token) (args : Array Expr) (expected : Option Var)
    (value : (a : Expr) → a ∈ args → Option Var → Solve Var)
    (place : (a : Expr) → a ∈ args → Solve Var)
    (v : ∀ a mem ctx, Records False (value a mem ctx))
    (p : ∀ a mem, Records False (place a mem)) :
    Records False (generate t args expected value place) := by
  unfold generate procedure
  simp only [bind_pure]
  apply entry
  intro q
  apply context_ok expected
  intro ctx
  let scope : Calls.Scope := ⟨q.env,q.binder?,q.templates,q.signatures⟩
  have sel := (scope.select ctx t).property
  generalize (scope.select ctx t).val = found at sel ⊢
  cases found
  case procedure f =>
    have ordinary : t.text ∉ q.templates := ordinary_name sel
    header_steps
  case template => header_steps
  -- Constructors and intrinsic calls only need the ordinary scope invariant.
  all_goals apply uniform
  all_goals preserves_scopes

end ViveProofs.Effects.Generation
