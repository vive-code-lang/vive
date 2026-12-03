-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Context

/-! The frame of a selected worker comes from either the original
    admission or the concrete recheck. Its actual names at direct
    calls determine which declarations must agree. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open KeyLower (unhide Pruned)

def Ordinary (q : CheckedProc) := q.decl.valueInputs = []

def Direct (p : Checked) (scope : CheckedProc → Prop) (name : String) :=
  p.methods.lookup name = none ∧ ∃ q ∈ (p.findProc? name).toList, scope q

def LinkedAt (p : Checked) (scope : CheckedProc → Prop) (b : CheckedProc) :=
  scope b ∧ ∀ n, Mentions b.code n → Direct p scope n

instance : Decidable (Ordinary b) := by unfold Ordinary; infer_instance

instance [DecidablePred scope] : Decidable (Direct p scope name) := by
  letI : Decidable (p.methods.lookup name = none) :=
    decidable_of_iff ((p.methods.lookup name).isNone = true) Option.isNone_iff_eq_none
  unfold Direct
  infer_instance

private def checkCall (p : Checked) (scope : CheckedProc → Prop) [DecidablePred scope] : Op → Bool
  | .call name .. => decide (Direct p scope name)
  | _ => true

private theorem linked_iff [DecidablePred scope] :
    scope b ∧ Every b.code (checkCall p scope) ↔ LinkedAt p scope b := by
  constructor
  · rintro ⟨caller,links⟩
    refine ⟨caller,fun name site => ?_⟩
    obtain ⟨_,_,_,_,_,_,hit⟩ := site
    exact of_decide_eq_true (links _ _ _ _ hit)
  · rintro ⟨caller,links⟩
    refine ⟨caller,fun pc op y n hit => ?_⟩
    unfold checkCall
    split <;> try rfl
    exact decide_eq_true (links _ ⟨pc,_,_,_,y,n,hit⟩)

instance [DecidablePred scope] : Decidable (LinkedAt p scope b) :=
  decidable_of_iff _ linked_iff

structure Selection (p q : Checked) (scope : CheckedProc → Prop) : Prop where
  records : q.records = p.records
  methods : q.methods = p.methods
  worker : ∀ b ∈ q.procs, scope b → ∃ a, p.findProc? b.decl.name = some a ∧ unhide a = unhide b

theorem selection_pruned (unique : (p.procs.map (·.decl.name)).Nodup) (pruned : Pruned p q) :
    Selection p q Ordinary := by
  refine ⟨pruned.1,pruned.2.2.1,fun b mem ordinary => ?_⟩
  obtain ⟨a,hit,visibility⟩ := pruned.worker mem
  have same := visibility.unhide ordinary
  have name := congrArg (fun v : CheckedProc => v.decl.name) same
  change b.decl.name = a.decl.name at name
  rw [name]
  exact ⟨a,findDecl?_named unique hit,same.symm⟩

private theorem lookup {p : Checked} (h : p.findProc? n = some b) : b ∈ p.procs ∧ b.decl.name = n :=
  findDecl?_member h

private theorem agreement (same : unhide a = unhide b) :
    header a.decl = header b.decl ∧ a.decl.fixedExit a.code = b.decl.fixedExit b.code := by
  have d := congrArg (fun v : CheckedProc => header v.decl) same
  have f := congrArg (fun v : CheckedProc => v.decl.fixedExit v.code) same
  exact ⟨d,f⟩

theorem Selection.context (h : Selection p q scope) (ready : LinkedAt q scope b) (same : unhide a = unhide b) :
    Context (env q b.decl plan) (env p a.decl plan) b.code := by
  have slots := congrArg (fun v : CheckedProc => v.decl.slots.toArray) same
  refine ⟨h.records,(agreement same).1.symm,slots.symm,rfl,?_⟩
  intro n used
  obtain ⟨method,d,target,closed⟩ := ready.2 n used
  have found : q.findProc? n = some d := Option.mem_toList.mp target
  obtain ⟨member,name⟩ := lookup found
  obtain ⟨x,original,eq⟩ := h.worker d member closed
  rw [name] at original
  simp only [env,found,original,←h.methods,method,Option.map,Option.any,Option.all,Bool.and_true,
    (agreement eq).1,(agreement eq).2,and_self]

/-- A selected procedure originated in a published unit with the
    same physical frame and the same relevant call signatures. -/
def WorkerSource (graph : Checked) (b : CheckedProc) :=
  ∃ p a, Published p ∧ a ∈ p.procs ∧ body a ∧ unhide a = unhide b ∧
    ∀ plan, Context (env graph b.decl plan) (env p a.decl plan) b.code

theorem Selection.source (h : Selection p q scope) (made : Published p) (mem : b ∈ q.procs)
    (impl : body b) (ready : LinkedAt q scope b) : WorkerSource q b := by
  obtain ⟨a,original,same⟩ := h.worker b mem ready.1
  refine ⟨p,a,made,(lookup original).1,?_,same,fun _ => h.context ready same⟩
  change body (unhide a)
  rw [same]
  exact impl

theorem WorkerSource.inferred (h : WorkerSource q b) (form : FormedBody q b) :
    Inferred (env q b.decl plan) b := by
  obtain ⟨p,a,made,old,body_,same,both⟩ := h
  have context := both plan
  have real : FormedBody p a := context.formed same.symm form
  have back := context.symm
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  rw [←code] at back
  exact back.inferred same (made.inferred old body_ real)

theorem Selection.inferred (h : Selection p q scope) (made : Published p) (mem : b ∈ q.procs)
    (impl : body b) (ready : LinkedAt q scope b) (form : FormedBody q b) :
    Inferred (env q b.decl plan) b := (h.source made mem impl ready).inferred form

theorem pruned_source {image : KeyLower.ConcreteImage} (accepted : image.recheck = .ok p)
    (pruned : Pruned p q) (mem : b ∈ q.procs) (impl : body b) (local_ : LinkedAt q Ordinary b) : WorkerSource q b :=
  (selection_pruned (image.recheck_unique accepted) pruned).source (recheck_published accepted) mem impl local_

theorem pruned_inferred {image : KeyLower.ConcreteImage} (accepted : image.recheck = .ok p)
    (pruned : Pruned p q) (mem : b ∈ q.procs) (impl : body b) (local_ : LinkedAt q Ordinary b)
    (form : FormedBody q b) : Inferred (env q b.decl plan) b :=
  (pruned_source accepted pruned mem impl local_).inferred form

theorem lowered_inferred (lower : lowerKeys input root = .ok p) (mem : q ∈ p.procs) (impl : body q)
    (local_ : LinkedAt p Ordinary q) (form : FormedBody p q) : Inferred (env p q.decl plan) q := by
  obtain ⟨_,_,_,_,_,accepted,pruned⟩ := KeyLower.lowerKeys_build lower
  exact pruned_inferred accepted pruned mem impl local_ form

def SelectedFrames (g : Env) (b : CheckedProc) :=
  ∃ a c rows, unhide a = unhide b ∧ Issued a c rows ∧ Synchronized g b rows

theorem WorkerSource.frames (origin : WorkerSource graph b) (form : FormedBody graph b plan) :
    SelectedFrames (env graph b.decl plan) b := by
  obtain ⟨p,a,published,mem,impl,same,contexts⟩ := origin
  have c := contexts plan
  obtain ⟨cfg,rows,issued,tab,valid,report,eq⟩ := published.frames mem impl (c.formed same.symm form)
  have back := c.symm
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  rw [←code] at back
  refine ⟨a,cfg,rows,same,issued,tab,?_,back.report same report,eq⟩
  rw [←code]
  exact back.table valid

end ViveProofs.Typing.Producer
