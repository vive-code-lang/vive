-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser.Signed
import Vive.C.Mapped.Worker.Parser.Fields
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
  | .call site => do
    return invoke ⟨site.symbol,← site.args.mapM (actual vs),site.yes,site.no⟩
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

private def read (text : String) (types : Products) (r : Thunk Resources.Registry) : Option Function := do
  let ts ← targetTokens text
  let signed := ts[2]? == some (.name "int")
  let grammar := declarations types (if signed then "int" else "bool")
  let start := Scalar.Parser.beginning (fun _ ts => some ((),ts)) grammar ts
  let rows := Fields.read types r start (if signed then signedEntries else entries r)
  match (start.bind (Scalar.Parser.readBody grammar.name rows ts)).map Prod.fst with
  | some w => return w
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
    ∃ ts, targetTokens input_ = some ts ∧ w.helpers = Scalar.WordHelper.references ts := by
  obtain ⟨ts,lex,raw⟩ := Option.bind_eq_some.mp (Option.filter_eq_some.mp parsed).1
  dsimp only at raw
  split at raw
  · rename_i v found
    cases Option.some.inj raw
    obtain ⟨tokens,eq,refs⟩ := Scalar.Parser.readFunction_references
      (text := input_) (lex := fun _ => some ts) found
    exact ⟨tokens,lex.trans eq,refs⟩
  · obtain ⟨v,found,converted⟩ := Option.bind_eq_some.mp raw
    obtain ⟨tokens,used,refs⟩ := Scalar.Parser.helper_references found
    exact ⟨tokens,ordinaryTokens used,(retained converted).trans refs⟩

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

theorem inert_helpers (parsed : parse input_ (products ds) = some w)
    (site : (pc,Block.negative drops) ∈ w.blocks) (used : (i,name) ∈ drops) :
    ∃ ty k f loc, Vars.type? w.vars i = some (.product ty k) ∧
      (Resources.read ds).find? name = some (f,loc) ∧ f.pointee = ty ∧ f.body = [] := by
  have ok := (Option.filter_eq_some.mp parsed).2
  have valid_ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid_).2 _ site
  have hit := List.all_eq_true.mp check _ used
  change idle w.vars (Resources.read ds) (i,name) at hit
  unfold idle at hit
  split at hit <;> try contradiction
  rename_i ty k f loc type_ found
  exact ⟨ty,k,f,loc,type_,found,by simpa using hit⟩

theorem declaration_used (parsed : parse input_ (products ds) = some w)
    (used : v ∈ w.vars) (ty : v.ty = .product name k) :
    ∃ raw ∈ ds, (name,k) ∈ typedefs raw := by
  have ok := List.all_eq_true.mp (checks parsed).1 v used
  exact declared (by simpa [included,ty] using ok)

theorem helpers_linked (parsed : parse input_ (products ds) = some w) :
    Scalar.WordHelper.Linked ds w.helpers := (checks parsed).2

end Vive.C.Mapped.Body.Parser
