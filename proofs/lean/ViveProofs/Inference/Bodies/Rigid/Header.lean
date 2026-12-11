-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Admission
import ViveProofs.Inference.Bodies.Setup.Profile
import ViveProofs.Inference.Bodies.Occurrences.Rows.Labels

/-! The one declaration installed for a rigid package body
    has a fully written signature. Every model sees the
    same parameter list and return type, with the binder
    substituted in the dependent positions. -/
namespace ViveProofs.Inference.Bodies.Rigid
open Vive.Surface Vive.Surface.Elaboration Unification

open Inference.Templates (inputTypes outputType ClosedTypes plan)
open Occurrences.Rows (signature_of)
open Persistence (query)

def written (t : NumericTemplate) (a : Ty) : Bodies.Contract :=
  ⟨(inputTypes t a).toList,outputType t a⟩

structure Explicit (w : Work) (t : NumericTemplate) (a : Ty) : Prop where
  types : ClosedTypes {} t a w.function
  params : ∀ ty ∈ (written t a).inputs, Ordinary {} ty
  result : Ordinary {} (written t a).result
  binder : Ordinary {} a

theorem ordinary (n : String) : Ordinary {} (.named n) := ⟨⟨n,rfl⟩,by simp [TypeEnv.isOutcome]⟩

private theorem substitute (h : Ordinary {} a) (form : Inference.Package.Slot b r) :
    Ordinary {} ((Inference.Templates.slot {} b.text r).getD a) := by
  obtain ⟨n,rfl,allowed⟩ := form
  by_cases binder : n.text = b.text
  · simpa [Inference.Templates.slot,binder] using h
  have fixed : Inference.Templates.Intrinsic {} n.text :=
    ⟨allowed.resolve_left binder,by simp [TypeEnv.declared]⟩
  simpa [Inference.Templates.slot,binder,fixed.type] using ordinary "Bool"

theorem opened (header : Inference.Package.Contract decl fn b)
    (op : Inference.Package.Opened path src (plan {} path decl fn b) w a) :
    Explicit w (plan {} path decl fn b) a := by
  obtain ⟨g,val,types⟩ := op.2.1.2
  have arg : Ordinary {} a := op.1.symm ▸ ordinary _
  refine ⟨DeclValue.function.inj (val.symm.trans op.2.2.2.1) ▸ types,?_,substitute arg header.2.2.2.2.1,arg⟩
  intro ty mem
  obtain ⟨p,m,rfl⟩ := Array.mem_map.mp (Array.mem_toList.mp mem)
  simp only [plan] at m
  obtain ⟨q,member,rfl⟩ := Array.mem_map.mp m
  exact substitute arg (header.2.2.2.2.2 _ member).2

def scopeOf (w : Work) (t : NumericTemplate) (a : Ty) : World :=
  { locals := fun _ => none
    procedures := fun k => if k = w.decl.name.text then some (written t a) else none
    introduced := fun _ => false
    indices := fun _ => false
    depth := 0 }

def init (checker : BodyChecker) (a : Ty) := {checker.problem with binder? := some a}

variable {checker : BodyChecker} {t : NumericTemplate} {a : Ty} {w : Work}
variable (prep : prepare #[w] {} {} = .ok checker)
include prep

theorem key {k : String} (hit : checker.problem.signatures[k]? = some f) : k = w.decl.name.text := by
  have rows := congrFun (Headers.prepared prep).rows k
  by_cases ne : k = w.decl.name.text
  · exact ne
  simp [Headers.planned,Headers.authored,Headers.index,hit,Ne.symm ne] at rows

theorem row : ∃ f, checker.problem.signatures[w.decl.name.text]? = some f ∧
    Headers.layout checker.problem.store f = Headers.source {} w :=
  Headers.prepared_row prep (by simp [Headers.UniqueNames]) (by simp)

variable (el : Explicit w t a)
include el

theorem cells (hit : checker.problem.signatures[w.decl.name.text]? = some f) :
    Inference.Templates.Contract checker.problem.store f t a := by
  rw [←signature_of hit]
  exact Inference.Package.prepared prep el.types

theorem entry : ∃ sig, Group.Header (init checker a) w sig (outputType t a) := by
  obtain ⟨f,hit,layout⟩ := row prep
  refine ⟨f,hit,Setup.labels layout,(cells prep el hit).2,?_,?_⟩
  · intro _ item mem _ mode
    have bound := List.of_mem_zip mem
    have val := el.types.2.1 _ (Array.mem_toList.mp bound.1)
    rw [val] at mode
    cases mode
  · intro missing
    have out := el.types.2.2.2
    rw [missing.1] at out
    cases out

theorem anchors (found : query checker.problem.store i = some ty) : Ordinary {} ty := by
  have bound := Setup.bound checker.problem.store found
  obtain ⟨⟨k,j⟩,ref⟩ := (Setup.covered prep (by simp [Setup.Distinct,Setup.names])).address bound
  obtain ⟨f,hit,pos⟩ := Option.bind_eq_some.mp ref
  have eq : k = w.decl.name.text := key prep hit
  subst k
  have contract_ := cells prep el hit
  have mem : i ∈ Headers.refs f := List.mem_of_getElem? pos
  obtain m | m := List.mem_append.mp mem
  · apply el.params
    have typed : some ty ∈ (Headers.vars f.params.toList).map (query checker.problem.store) := List.mem_map.mpr ⟨i,m,found⟩
    rw [contract_.1] at typed
    simpa [written] using typed
  · have eq := List.mem_singleton.mp m
    rw [eq,contract_.2] at found
    exact Option.some.inj found ▸ el.result

omit prep el in
private theorem assigned {s : Store} (h : Inference.Templates.Cells s ps ts) (model : Model s σ) :
    ps.map (fun x => σ x.2.1) = ts := by
  induction ps generalizing ts with
  | nil => simpa [Inference.Templates.Cells,Headers.vars] using h
  | cons p ps ih =>
    cases ts with
    | nil => cases h
    | cons t ts =>
      obtain ⟨x,xs⟩ := List.cons.inj h
      exact (List.cons.injEq ..).mpr ⟨(Unification.known_iff ..).mp x σ model,ih xs⟩

theorem visible (model : Model checker.problem.store σ) : world (init checker a) σ = scopeOf w t a := by
  change world checker.problem σ = _
  rw [←Setup.clean (Setup.blank prep)]
  unfold Group.initial world scopeOf
  congr 1
  funext k
  by_cases eq : k = w.decl.name.text
  · subst k
    obtain ⟨f,hit,_⟩ := row prep
    have sig := cells prep el hit
    have vals := assigned sig.1 model
    have result := (Unification.known_iff ..).mp sig.2 σ model
    simp [hit,Bodies.contract,written,vals,result]
  · cases h : checker.problem.signatures[k]? with
    | none => simp [h,eq]
    | some f => exact (eq (key prep h)).elim

end ViveProofs.Inference.Bodies.Rigid
