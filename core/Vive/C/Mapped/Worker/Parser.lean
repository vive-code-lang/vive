-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Parser
import Vive.C.Mapped.Worker.Parser.Loops
import Vive.C.Resources.Registry

namespace Vive.C.Mapped.Body.Parser
open Scalar (Tokens)

/-- A structured scalar loop may be called from a product-bearing
worker. Read its normalized control flow through the scalar parser,
retaining the original variable declarations and helper references. -/
private def scalarVariable (v : Scalar.Variable) (i : Nat) : Option Variable := do
  let ty ← if v.ty = .u64 then some CType.word else if v.ty = .boolean then some .flag else none
  return ⟨i,v.name,ty,v.pointer⟩

private def convert (vs : Vars) : Scalar.Block → Option Block
  | .ret flag => some (.ret flag)
  | .call site => invoke vs site
  | .transfer ⟨[],[],dst⟩ => some (.jump dst)
  | .transfer ⟨[],[.branch e yes],no⟩ => do return .branch (← comparison vs e) yes no
  | .transfer ⟨[],[.assign (.outer p) e],next⟩ => do
    let dst ← vs.id? p
    return .assign dst (← ordinary vs (← vs.type? dst) e) next
  | .transfer f => some (.fragment f)

private def fromScalar (w : Scalar.Worker) : Option Function := do
  let params ← w.params.zipIdx.mapM fun (v,i) => scalarVariable v i
  let locals ← w.locals.mapM fun v => do scalarVariable v (← localSlot v.name)
  let vars := params ++ locals
  let body ← w.blocks.mapM fun (site,b) => do return (site,← convert vars b)
  return ⟨w.name,params,locals,w.entry,body,w.helpers⟩

private theorem retained {source : Scalar.Worker} (h : fromScalar source = some w) : w.helpers = source.helpers := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,body⟩ := Option.bind_eq_some.mp next
  obtain ⟨_,_,final⟩ := Option.bind_eq_some.mp body
  cases Option.some.inj final
  rfl

private def read (text : String) (types : Products) (r : Thunk Resources.Registry) :=
  match Scalar.Parser.readFunction (declarations types) (entries r) text with
  | some w => some w
  | none => (Scalar.Parser.parseWorker text).bind fromScalar

private def valid (w : Function) (r : Thunk Resources.Registry) :=
  let vs := w.vars
  decide (vs.map Variable.slot).Nodup &&
    decide ((w.name :: vs.map Variable.name ++ ["memcmp","vv_slice","vv_bytes"]).Nodup) &&
    w.blocks.all (·.2.compatible vs r)

private def included (types : Products) (v : Variable) :=
  match v.ty with
  | .product n k => decide ((n,k) ∈ types.entries)
  | _ => true

private def linked (registry : Thunk Resources.Registry) : Block → Bool
  | .owner (.vector (.drop _ target _)) =>
    decide (registry.get.plan "vv_buffer" target = some (.store .buffer none .done))
  | _ => true

def parse (text : String) (types : Products := {}) :=
  let registry := Thunk.mk fun _ => Resources.read types.declarations
  (read text types registry).filter (fun w =>
    (valid w registry && w.blocks.all (linked registry ∘ Prod.snd)) && (w.vars.all (included types) && decide (Scalar.WordHelper.Linked types.declarations w.helpers)))

theorem references (parsed : parse input_ types = some w) :
    ∃ ts, Scalar.Lexer.functionTokens input_ = some ts ∧ w.helpers = Scalar.WordHelper.references ts := by
  have raw := (Option.filter_eq_some.mp parsed).1
  unfold read at raw
  split at raw
  · rename_i v found
    cases Option.some.inj raw
    exact Scalar.Parser.readFunction_references found
  · obtain ⟨v,found,converted⟩ := Option.bind_eq_some.mp raw
    obtain ⟨ts,used,refs⟩ := Scalar.Parser.helper_references found
    exact ⟨ts,used,(retained converted).trans refs⟩

private theorem checks (parsed : parse raw types = some w) :
    w.vars.all (included types) ∧ Scalar.WordHelper.Linked types.declarations w.helpers := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using (Bool.and_eq_true_iff.mp (Option.filter_eq_some.mp parsed).2).2

theorem vector_drop (parsed : parse input_ (products ds) = some w)
    (call : (pc,Block.owner (.vector (.drop src target next))) ∈ w.blocks) :
    (Resources.read ds).plan "vv_buffer" target = some (.store .buffer none .done) := by
  have ok := (Option.filter_eq_some.mp parsed).2
  have links := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have hit := List.all_eq_true.mp links _ call
  exact of_decide_eq_true hit

theorem declaration_used (parsed : parse input_ (products ds) = some w)
    (used : v ∈ w.vars) (ty : v.ty = .product name k) :
    ∃ raw ∈ ds, ∃ entries, typedefs raw = some entries ∧ (name,k) ∈ entries := by
  have ok := List.all_eq_true.mp (checks parsed).1 v used
  exact declared (by simpa [included,ty] using ok)

theorem helpers_linked (parsed : parse input_ (products ds) = some w) :
    Scalar.WordHelper.Linked ds w.helpers := (checks parsed).2

end Vive.C.Mapped.Body.Parser
