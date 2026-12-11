-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Written.Contract
import ViveProofs.Inference.Persistence.Frontend
import ViveProofs.Inference.Persistence.Table

/-! The assembled signature table of a restored source graph
    exposes its written contracts, including the argument
    labels, declared parameter types and result. -/
namespace ViveProofs.Inference.Persistence.Written
open Vive.Surface Vive.Surface.Elaboration Unification

open Effects (SameBodies bodyView)
open Effects.Link (DistinctNames workNames)

theorem transfer (h : Matches env w (contract f)) (eq : bodyView f = bodyView g) : Matches env w (contract g) := by
  have shape := congrArg contract eq
  change contract f = contract g at shape
  rwa [←shape]

theorem transferred_row (ok : checkPrepared units env ext pub = .ok raw) (views : SameBodies raw out)
    (unique : Headers.UniqueNames (workList units)) (mem : w ∈ workList units) (orig : Original w.decl.name.text)
    (row : f ∈ out.functions) (name : f.decl.name.text = w.decl.name.text) : Matches env w (contract f) := by
  obtain ⟨g,hit,eq⟩ := views.symm.member row
  have label : g.decl.name.text = w.decl.name.text := by rw [(Effects.body_fields eq).1,name]
  exact transfer (checkPrepared_row ok unique mem orig hit label) eq

structure Registry (units : Array (String × ParsedModule)) (env : TypeEnv) (out : CheckedModule) : Prop where
  row : ∀ w ∈ workList units, ∀ f ∈ out.functions, f.decl.name.text = w.decl.name.text → Matches env w (contract f)
  table : ∀ w ∈ workList units, ∃ sig, out.types.signatures[w.decl.name.text]? = some sig ∧
    Matches env w (publishedType sig) ∧ InputPolicy env w.decl w.function sig.params.size
      (fun i ty => sig.params[i]?.map Prod.snd = some ty) sig.result

theorem Registry.header (h : Registry units env out) (mem : w ∈ workList units) (wrote : Explicit w.function) :
    out.types.signatures[w.decl.name.text]?.map publishedType = resolve env w.function := by
  obtain ⟨sig,hit,labels,_⟩ := h.table _ mem
  rw [labels.exact wrote,hit]; rfl

/-- The published result is copyable. Every access input keeps its written
    nominal type or borrows an ordinary resource with its exact finalizer. -/
theorem Registry.inferredAccess (h : Registry units env out) (prep : checkPrepared units env ext pub = .ok raw)
    (mem : w ∈ workList units) (missing : InferredResult env w.decl w.function)
    (i : Nat) (b : i < w.function.params.size) (access : w.function.params[i].mode ≠ .value) :
    ∃ sig ty, out.types.signatures[w.decl.name.text]? = some sig ∧ ValueResult env w.decl sig.result ∧
      sig.params[i]? = some (w.function.params[i].name.text, ty) ∧
      ((∃ ref, w.function.params[i].type = some ref ∧ ty = paramType env ref w.function.params[i].mode) ∨
        (w.function.params[i].type = none ∧ w.function.params[i].mode = .view ∧ Discovery.Retained env ty)) := by
  obtain ⟨sig, hit, slots, policy⟩ := h.table _ mem
  have result_ := (policy.2 missing).1
  cases wrote : w.function.params[i].type with
  | some ref =>
    exact ⟨sig, _, hit, result_, by simpa [publishedType] using slots.input i b wrote, .inl ⟨ref, rfl, rfl⟩⟩
  | none =>
    obtain ⟨_, _, _, _, _, made, _⟩ := prepared_rows prep
    have legal := ((Headers.prepare_iff ..).mp ⟨_, made⟩).2 _ mem
    have eligible : Headers.InferredResult w := by
      simpa [Headers.ResultOK, missing.1, missing.2] using legal.2.2
    have mode := ((eligible.2.2.2.1 _ (Array.getElem_mem b)).resolve_left access).resolve_right (fun ne => ne wrote)
    have view : Discovery.ViewHeader w.decl w.function :=
      ⟨eligible.1, eligible.2.1, eligible.2.2.1, i, b, mode, wrote⟩
    have size : sig.params.size = w.function.params.size := by simpa [publishedType] using slots.count
    have inside : i < sig.params.size := size.symm ▸ b
    obtain ⟨ty, found, retained⟩ := policy.1 view i b inside wrote mode
    have pair := slots.labeled i b (t := ty) (by simpa [publishedType] using found)
    exact ⟨sig, ty, hit, result_, by simpa [publishedType] using pair, .inr ⟨rfl, mode, retained⟩⟩

theorem claimed (prep : checkPrepared units env ext pub = .ok raw) (views : SameBodies raw out)
    (names : DistinctNames (workNames (workList units)))
    (listed : ∀ f ∈ out.functions, ∀ fn, f.decl.value = .function fn → Listed out.types f) :
    Registry units env out := by
  have nodup : Bodies.Setup.Distinct (workList units) := names.unique
  have orig {w} (h : w ∈ workList units) : Original w.decl.name.text :=
    original_of_name (names.plain _ (List.mem_map.mpr ⟨w,Array.mem_toList.mpr h,rfl⟩))
  have row {w f} (mem : w ∈ workList units) (hit : f ∈ out.functions) (eq : f.decl.name.text = w.decl.name.text) :=
    transferred_row prep views nodup.unique mem (orig mem) hit eq
  refine ⟨fun _ mem _ hit => row mem hit,?_⟩
  intro w mem
  obtain ⟨f,hit,decl,_⟩ := checkPrepared_emitted prep mem
  obtain ⟨g,seen,same⟩ := views.member hit
  have label : g.decl = w.decl := (Effects.body_fields same).1.trans decl
  have fn := ((Effects.Generation.work_iff ..).mp mem).function
  obtain ⟨sig,got,a,b⟩ := listed g seen w.function (label.symm ▸ fn)
  have body := row mem seen (congrArg (fun d => d.name.text) label)
  have cast : publishedType sig = contract g := by simp [publishedType,contract,a,b]
  refine ⟨sig, label ▸ got, cast.symm ▸ body, ?_⟩
  obtain ⟨src, shape, policy⟩ := checkPrepared_policy prep hit (decl.symm ▸ orig mem)
  have source : src = w.function := DeclValue.function.inj (shape.symm.trans (decl.symm ▸ fn))
  have contract_ : MatchesRow (bodyView g) sig := ⟨a, b⟩
  rw [same] at contract_
  change MatchesRow f sig at contract_
  rw [contract_.1, contract_.2, ←decl, ←source]
  exact policy

theorem restored (load : ModuleGraph.restore c docs = .ok graph) (ok : Frontend.admit graph provider opts = .ok front)
    (ordinary : front.operations = none) :
    ∃ env raw, checkPrepared front.linked.units env {} front.linked.publicDeclarations = .ok raw ∧
      Registry front.linked.units env front.checked := by
  obtain ⟨_,_,expanded,linked,_,units,_⟩ := Effects.prepared_units ok ordinary
  have names := Effects.Link.linked_distinct (Effects.Link.expanded_identifiers load expanded) linked
  rw [←units] at names
  have checked := Effects.ordinary_frontend ok ordinary
  have listed {f fn} (mem : f ∈ front.checked.functions) (h : f.decl.value = .function fn) := admitted_listed checked mem h
  obtain ⟨env,raw,_,prep,eff,_,same⟩ := checked
  exact ⟨env,raw,prep,claimed prep ((Effects.admitted_bodies eff).trans same.bodies) names (fun _ mem _ h => listed mem h)⟩

end ViveProofs.Inference.Persistence.Written
