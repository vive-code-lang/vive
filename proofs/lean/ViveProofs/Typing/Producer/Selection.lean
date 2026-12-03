-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Defaults
import ViveProofs.Typing.Producer.Context

/-! The frame of a selected worker comes from either the original
    admission or the concrete recheck. Its actual names at direct
    calls determine which declarations must agree. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open KeyLower (unhide Pruned)

def LinkedAt (p : Checked) (b : CheckedProc) :=
  ∀ n, Mentions b.code n → (p.findProc? n).isSome ∧ ∀ m, p.methods.lookup n = some m → m.hasDefault = false

theorem FormedBody.linkedAt (form : FormedBody p b plan) (defaults : p.methods.NoDefaults) : LinkedAt p b := by
  rintro n ⟨pc,ts,args,ws,y,no,hit⟩
  obtain ⟨_,callee,_⟩ := (form.instruction hit).1.2
  obtain ⟨_,found,_⟩ := Option.map_eq_some'.mp callee
  exact ⟨Option.isSome_iff_exists.mpr ⟨_,found⟩,fun _ read => defaults.lookup read⟩

structure Selection (p q : Checked) : Prop where
  records : q.records = p.records
  methods : q.methods = p.methods
  worker : ∀ b ∈ q.procs, ∃ a, p.findProc? b.decl.name = some a ∧ unhide a = unhide b

theorem selection_pruned (unique : (p.procs.map (·.decl.name)).Nodup) (pruned : Pruned p q) :
    Selection p q := by
  refine ⟨pruned.1,pruned.2.2.1,fun b mem => ?_⟩
  obtain ⟨a,hit,visibility⟩ := pruned.worker mem
  have same := visibility.unhide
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

theorem Selection.context (h : Selection p q) (ready : LinkedAt q b) (same : unhide a = unhide b) :
    Context (env q b.decl plan) (env p a.decl plan) b.code := by
  have slots := congrArg (fun v : CheckedProc => v.decl.slots.toArray) same
  refine ⟨h.records,(agreement same).1.symm,slots.symm,rfl,?_⟩
  intro n used
  obtain ⟨target,method⟩ := ready n used
  obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp target
  obtain ⟨member,name⟩ := lookup found
  obtain ⟨x,original,eq⟩ := h.worker d member
  rw [name] at original
  simp only [env,found,original,←h.methods,Option.map,Option.any,(agreement eq).1,(agreement eq).2,true_and]
  cases hit : q.methods.lookup n
  · rfl
  simp [ProcedureBindings.fixedExits,method _ hit]

/-- A closed preservation plan from a selected subgraph can be
    supplied to its original admission unit. Each claimed body is
    present there with the same code and linkage. -/
theorem Selection.portable (h : Selection p q) (proved : Portable q plan) : Portable p plan := by
  have each (k : CallFrame.Claim) (mem : k ∈ plan.toList) :
      CallFrame.checks (CallFrame.bodies p) plan k ∧ ∀ a ∈ (p.findProc? k.1).toList, Preserving a := by
    have check_ := List.all_eq_true.mp proved.1 k mem
    cases selected : q.findProc? k.1
    · rw [CallFrame.checks,CallFrame.bodies_eq,selected] at check_; contradiction
    rename_i b
    obtain ⟨found,name⟩ := lookup selected
    obtain ⟨a,hit,eq⟩ := h.worker b found
    rw [name] at hit
    have body := congrArg (fun v : CheckedProc => CallFrame.body? p.methods v.decl v.code) eq
    change CallFrame.body? p.methods a.decl a.code = CallFrame.body? p.methods b.decl b.code at body
    have keeps := congrArg Preserving eq
    change Preserving a = Preserving b at keeps
    have same : CallFrame.bodies p k.1 = CallFrame.bodies q k.1 := by
      simp only [CallFrame.bodies_eq,selected,hit,h.methods,Option.bind,body]
    constructor
    · simpa only [CallFrame.checks,same] using check_
    rw [hit]
    simpa [keeps] using proved.2 k mem b (Option.mem_toList.mpr selected)
  exact ⟨List.all_eq_true.mpr (fun k hk => (each k hk).1),fun k hk => (each k hk).2⟩

/-- A selected procedure originated in a published unit with the
    same physical frame and the same relevant call signatures. -/
def WorkerSource (graph : Checked) (b : CheckedProc) :=
  ∃ p a, Published p ∧ a ∈ p.procs ∧ body a ∧ unhide a = unhide b ∧
    (∀ plan, Portable graph plan → Portable p plan) ∧ ∀ plan, Context (env graph b.decl plan) (env p a.decl plan) b.code

theorem Selection.source (h : Selection p q) (made : Published p) (mem : b ∈ q.procs)
    (impl : body b) (ready : LinkedAt q b) : WorkerSource q b := by
  obtain ⟨a,original,same⟩ := h.worker b mem
  refine ⟨p,a,made,(lookup original).1,?_,same,fun _ => h.portable,fun _ => h.context ready same⟩
  change body (unhide a)
  rw [same]
  exact impl

theorem WorkerSource.inferred (h : WorkerSource q b) (form : FormedBody q b plan) :
    Inferred (env q b.decl plan) b := by
  obtain ⟨p,a,made,old,body_,same,portable,both⟩ := h
  have context := both plan
  have real : FormedBody p a plan := context.formed same.symm (portable plan) form
  have back := context.symm
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  rw [←code] at back
  exact back.inferred same (made.inferred old body_ real)

theorem Selection.inferred (h : Selection p q) (made : Published p) (mem : b ∈ q.procs)
    (impl : body b) (ready : LinkedAt q b) (form : FormedBody q b plan) :
    Inferred (env q b.decl plan) b := (h.source made mem impl ready).inferred form

theorem pruned_source {image : KeyLower.ConcreteImage} (built : KeyLower.ConcreteImage.build input entry_ all wants = .ok image)
    (accepted : image.recheck = .ok p) (pruned : Pruned p q) (mem : b ∈ q.procs) (impl : body b)
    (form : FormedBody q b plan) : WorkerSource q b := by
  have selection := selection_pruned (image.recheck_unique accepted) pruned
  have defaults : q.methods.NoDefaults := by rw [selection.methods]; exact image.recheck_noDefaults built accepted
  exact selection.source (recheck_published accepted) mem impl (form.linkedAt defaults)

theorem lowered_inferred (lower : lowerKeys input root = .ok p) (mem : q ∈ p.procs) (impl : body q)
    (form : FormedBody p q plan) : Inferred (env p q.decl plan) q := by
  obtain ⟨_,_,_,_,built,accepted,pruned⟩ := KeyLower.lowerKeys_build lower
  exact (pruned_source built accepted pruned mem impl form).inferred form

def SelectedFrames (g : Env) (b : CheckedProc) :=
  ∃ a c rows, unhide a = unhide b ∧ Issued a c rows ∧ Synchronized g b rows

theorem WorkerSource.frames (origin : WorkerSource graph b) (form : FormedBody graph b plan) :
    SelectedFrames (env graph b.decl plan) b := by
  obtain ⟨p,a,published,mem,impl,same,portable,contexts⟩ := origin
  have c := contexts plan
  obtain ⟨cfg,rows,issued,tab,valid,report,eq⟩ := published.frames mem impl (c.formed same.symm (portable plan) form)
  have back := c.symm
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  rw [←code] at back
  refine ⟨a,cfg,rows,same,issued,tab,?_,back.report same report,eq⟩
  rw [←code]
  exact back.table valid

end ViveProofs.Typing.Producer
