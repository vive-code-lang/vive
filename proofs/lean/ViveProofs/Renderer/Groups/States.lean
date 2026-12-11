-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import Vive.Core.Native.ScalarC.Group
import ViveProofs.Renderer.Groups.Leaving

/-! Relation of the active worker and the two stacks. Each suspension
    retains the caller's pre-call evidence and the original invocation.
    The member and entry frame at the top of the stack identify the
    history that can resume that particular caller. -/
namespace ViveProofs.Renderer.Groups
open Vive.Core Reference Native Reference.Machine
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Group
variable {p : Checked} {u : Vive.C.TranslationUnit} {notes : Typing.Notes} {root symbol : String}
variable {extra : Extra p u.definitions}

abbrev Call (b : Bridge p texts) (types : List Ty) :=
  b.caller.proc.code[b.pc]? = some (.step (.call b.callee.key.1 types b.args []) b.yes b.no)

def parked (b : Bridge p texts) (s : Slots) : Machine.Continuation :=
  Frame.save ⟨b.caller.proc,b.pc,s⟩ b.args [] b.yes b.no

def saved (b : Bridge p texts) (store : Store) : Program.Saved := ⟨b.caller.worker,store,b.site⟩

structure Active (img : Image p root symbol u notes extra) (policy : RunPolicy)
    (f : Member p u.definitions) (start : Slots) (pc : Nat) (s : Slots) (store : Store) : Prop where
  member : f ∈ img.members
  atPC : pc ∈ f.pcs
  source : Ready p root notes f.proc pc s
  objects : Cells (root,symbol) f store s
  history : History img.retains policy f.proc start pc s

inductive Stack (img : Image p root symbol u notes extra) (policy : RunPolicy) :
    Member p u.definitions → Slots → List Machine.Continuation → List Program.Saved → Prop where
  | empty : Stack img policy img.root start [] []
  | call (b : Bridge p u.definitions)
      (older : Stack img policy b.caller start parents resumes)
      (current : Active img policy b.caller start b.pc s store)
      (site : Call b types) (route : b.Valid notes img.retains.claims types) :
      Stack img policy b.callee (input b s) (parked b s :: parents) (saved b store :: resumes)

inductive Related (img : Image p root symbol u notes extra) (policy : RunPolicy) (mem : Memory) :
    Next → Program.State → Prop where
  | next (active : Active img policy f start pc s store)
      (stack : Stack img policy f start rawStack targets) (location : String := Vive.C.label pc)
      (same : f.worker.fetch location = f.worker.fetch (Vive.C.label pc) := by rfl) :
      Related img policy mem (.next ⟨f.proc,pc,s⟩ rawStack mem) (.running f.worker ⟨location,store⟩ targets)
  /-- A matched step such as a shared return can resume the same
      caller even when the source and C labels differ. -/
  | one (source : advance p policy frame_ parents mem = .ok next)
      (rest : Related img policy mem next (Program.step u.definitions w cur saved_)) :
      Related img policy mem (.next frame_ parents mem) (.running w cur saved_)
  | done (same : Stored img.root store s) (published : SuppliedExit img.root.proc ok s) :
      Related img policy mem (.stop (.returned ok s) mem) (.returned ok store)

variable {img : Image p root symbol u notes extra} {b : Bridge p u.definitions} {f : Member p u.definitions}
variable {s initial : Slots} {store : Store} {pc : Nat}

theorem root_source (img : Image p root symbol u notes extra) : p.findProc? root = some img.root.proc := by
  simpa only [img.requested] using img.root.source

theorem root_resolved (img : Image p root symbol u notes extra) : Worker.resolve u.definitions symbol = some img.root.worker := by
  simpa only [img.requested] using img.root.resolved

theorem initial_frame (img : Image p root symbol u notes extra) (typed : Typing.WellTyped p root notes)
    (has : Initialized img.root.proc slots) (cells : Stored img.root store slots) :
    Related img policy m (.next ⟨img.root.proc,0,slots⟩ [] m) (Program.start u.definitions symbol store) := by
  simp only [Program.start,root_resolved img,img.root.entry.2.2.2.2.1]
  exact .next ⟨img.first,img.root.entry.2.2.2.2.2,Ready.start typed (root_source img) (initialized_entry has),
    Cells.start cells,.entry⟩ .empty

private theorem found_member (f : Member p texts) : p.procs.find? (·.decl.name == f.key.1) = some f.proc := by
  simpa using f.source

private theorem source_call (site : Call b types) :
    advance p policy ⟨b.caller.proc,b.pc,s⟩ rawStack m =
      .ok (.next ⟨b.callee.proc,0,input b s⟩ (parked b s :: rawStack) m) := by
  unfold Call at site
  have ordinary : b.callee.proc.decl.nativeLeaf.isSome = false := by
    have h := b.callee.entry.1
    simp [Typing.body] at h
    simp [h.1]
  exact advance_call site (prepare_empty ..) (by simp [findProc, found_member]) ordinary

theorem calling (typed : Typing.WellTyped p root notes) (known : b.callee ∈ img.members)
    (site : Call b types) (valid : b.Valid notes img.retains.claims types)
    (active : Active img policy b.caller initial b.pc s store)
    (stack : Stack img policy b.caller initial rawStack saved_) :
    ∃ next, advance p policy ⟨b.caller.proc,b.pc,s⟩ rawStack m = .ok next ∧
      Related img policy m next (Program.enter u.definitions b.site b.caller.worker store saved_) := by
  refine ⟨_,source_call site,?_⟩
  have parent := active.objects.at_call site
  have passed := entered valid parent active.source.supplied
  have name := valid.1
  have resolve : Worker.resolve u.definitions b.site.symbol = some b.callee.worker := name ▸ b.callee.resolved
  simp only [Program.enter, Program.enterWith, resolve,passed,b.callee.entry.2.2.2.2.1]
  exact .next ⟨known,b.callee.entry.2.2.2.2.2,ready_call typed valid site active.source parent,
    Cells.start (aligned valid parent active.source.supplied),.entry⟩ (.call b stack active site valid)

theorem returningFrom (typed : Typing.WellTyped p root notes) (source : Ready p root notes f.proc pc s)
    (objects : Cells (root,symbol) f store s) (history : History img.retains policy f.proc initial pc s)
    (seen : returns f flag)
    (stack : Stack img policy f initial rawStack saved_) (site : f.proc.code[pc]? = some (.ret flag)) :
    ∃ next, advance p policy ⟨f.proc,pc,s⟩ rawStack m = .ok next ∧
      Related img policy m next (Program.finish flag store saved_) := by
  have required := source.exit_of typed f.entry.2.1 objects.bound site
  cases stack with
  | empty =>
    have exact_ := objects.full (exact_root img.root img.requested)
    exact ⟨.stop (.returned flag s) m,by simp [advance,site,pure,Except.pure],.done exact_ required⟩
  | @call start parents resumes slots callerObjects ts b earlier before callAt valid =>
    have end_ := (atExit valid flag) seen
    refine ⟨.next ⟨b.caller.proc,b.resumes flag,restored slots b.args s⟩ parents m,?_,?_⟩
    · simp [advance,site,pure,Except.pure,parked,restored,Bridge.resumes,after,restoreParents]
    simp only [Program.finish,saved,end_.1]
    apply Related.next _ earlier
    refine ⟨before.member,end_.2.1,ready_resume before.source callAt valid seen required,
      Cells.start (aligned_resume valid (before.objects.at_call callAt) objects history),?_⟩
    exact .call before.history callAt (prepare_empty ..) (found_member b.callee) history site

theorem returning (typed : Typing.WellTyped p root notes) (active : Active img policy f initial pc s store)
    (stack : Stack img policy f initial rawStack saved_) (site : f.proc.code[pc]? = some (.ret flag)) :
    ∃ next, advance p policy ⟨f.proc,pc,s⟩ rawStack m = .ok next ∧
      Related img policy m next (Program.finish flag store saved_) :=
  returningFrom typed active.source active.objects active.history (returns_at pc active.atPC site) stack site

end ViveProofs.Renderer.Groups
