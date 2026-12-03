-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Groups.States

/-! Lift paired worker blocks to arbitrary suspended callers. A call
    pushes corresponding frames and a return reestablishes their relation. -/
namespace ViveProofs.Renderer.Groups
open Vive.Core Reference Native Reference.Machine
open Vive.C.Scalar
open ScalarC.Group
variable {p : Checked} {u : Vive.C.TranslationUnit} {notes : Typing.Notes} {root symbol : String}
variable {extra : Extra p u.definitions}
variable {img : Image p root symbol u notes} {f : Member p u.definitions} {q : CheckedProc}
variable {s initial : Slots} {store : Store} {pc : Nat} {policy : RunPolicy} {m m' : Memory}
variable {w : Worker} {current : Vive.C.Scalar.Exit}

private theorem primitive (site : q.code[pc]? = some (.step op yes no))
    (step_ : runOp policy s m op = .ok e) :
    advance p policy ⟨q,pc,s⟩ stack m = .ok (.next ⟨q,if e.ok then yes else no,e.slots⟩ stack e.mem) := by
  cases op <;> first | contradiction | simp [advance,site,step_,pure,Except.pure,bind,Except.bind]

private theorem lift_source (path : Provider.History p policy supply q initial pc s)
    (step_ : advance p policy ⟨q,pc,s⟩ [] m = .ok (.next ⟨q,k,s'⟩ [] m')) :
    advance p policy ⟨q,pc,s⟩ stack m = .ok (.next ⟨q,k,s'⟩ stack m') ∧ Provider.History p policy supply q initial k s' := by
  cases InstructionStep.observed step_ with
  | jump site => exact ⟨by simp [advance,site,pure,Except.pure],.jump path site⟩
  | op site taken => exact ⟨primitive site taken,.op path site taken⟩
  | refused site refused =>
    exact ⟨by simp [advance,site,refused,pure,Except.pure,bind,Except.bind],.windowRefused path site refused⟩

private theorem lift_running (step_ : w.step w.address current = .running dest) :
    Program.step texts w current stack = .running w dest stack := by
  cases found : w.fetch current.label with
  | none => simp [Worker.step,found] at step_
  | some block =>
    cases block <;> simp [Worker.step,found] at step_
    case transfer fragment =>
      cases value : fragment.exec w.address current.store <;> simp [value] at step_
      simp [Program.step,found,value,step_]

private theorem lift_return (step_ : w.step w.address current = .returned flag dest) :
    Program.step texts w current stack = Program.finish flag current.store stack := by
  cases found : w.fetch current.label with
  | none => simp [Worker.step,found] at step_
  | some block =>
    cases block <;> simp [Worker.step,found] at step_
    case ret ok => simp [Program.step,found,step_.1]
    case transfer fragment => cases value : fragment.exec w.address current.store <;> simp [value] at step_

private theorem lift {img : Image p root symbol u notes extra}
    (typed : Typing.WellTyped p root notes) (active : Active img policy f initial pc s store)
    (stack : Stack img policy f initial parents saved_)
    (ran : advance p policy ⟨f.proc,pc,s⟩ [] m = .ok mid) (ready : Workers.Prepared p root notes mid)
    (matched_ : Workers.RelatedBy (view (root,symbol) f) f.proc f.worker f.pcs f.worker.address m mid
      (f.worker.step f.worker.address ⟨Vive.C.label pc,store⟩)) :
    ∃ next, advance p policy ⟨f.proc,pc,s⟩ parents m = .ok next ∧
      Related img policy m next (Program.step u.definitions f.worker ⟨Vive.C.label pc,store⟩ saved_) := by
  generalize result : f.worker.step f.worker.address ⟨Vive.C.label pc,store⟩ = status at matched_
  cases matched_ with
  | next where_ live =>
    obtain ⟨first,hist⟩ := lift_source (stack := parents) active.history ran
    rw [lift_running result]
    exact ⟨_,first,.next ⟨active.member,where_,ready,live,hist⟩ stack⟩
  | done _ =>
    rw [lift_return result]
    cases InstructionStep.observed ran with
    | ret hit => exact returning typed active stack hit

theorem projected {img : Image p root symbol u notes extra}
    (found : f.projected? (root,symbol) = some leaf)
    (typed : Typing.WellTyped p root notes) (active : Active img policy f initial pc s store)
    (stack : Stack img policy f initial parents saved_) :
    ∃ next, advance p policy ⟨f.proc,pc,s⟩ parents m = .ok next ∧
      Related img policy m next (Program.step u.definitions f.worker ⟨Vive.C.label pc,store⟩ saved_) := by
  obtain ⟨cert,pcs⟩ := leaf
  have eq : view (root,symbol) f = WordDemand.project cert.demand.mask := by
    funext s
    simp [view,found]
  have step_ : Workers.Steps (view (root,symbol) f) p root notes f.proc policy initial f.worker f.pcs f.worker.address m := by
    rw [eq,←pcs]
    exact Low.steps cert (indexedMember f).distinct typed
  obtain ⟨_,ran,ready,same⟩ := step_ active.history.toRaw active.atPC active.source active.objects
  exact lift typed active stack ran ready same

theorem ordinary {img : Image p root symbol u notes extra} {block : Block}
    (full : f.projected? (root,symbol) = none)
    (src : f.proc.code[pc]? = some i) (tgt : f.worker.fetch (Vive.C.label pc) = some block)
    (rule : Rule notes img.retains.claims img.members f pc i block)
    (typed : Typing.WellTyped p root notes) (active : Active img policy f initial pc s store)
    (stack : Stack img policy f initial parents saved_) :
    ∃ next, advance p policy ⟨f.proc,pc,s⟩ parents m = .ok next ∧
      Related img policy m next (Program.step u.definitions f.worker ⟨Vive.C.label pc,store⟩ saved_) := by
  cases rule with
  | call b known valid =>
    simp only [Program.step,tgt]
    exact calling typed known src valid active stack
  | scalar basic =>
    have point : ScalarC.Workers.Point f.proc f.worker f.pcs pc := ⟨i,block,src,tgt,basic⟩
    have cells := active.objects.full full
    obtain ⟨_,ran,ready⟩ := Workers.progress_point (policy := policy) (m := m) point typed active.source cells
    apply lift typed active stack ran ready
    have eq : view (root,symbol) f = id := by funext s; simp [view,full]
    rw [eq]
    exact Workers.matched_point typed active.source active.history.toRaw point cells (indexedMember f).distinct ran

theorem matched (typed : Typing.WellTyped p root notes) (active : Active img policy f initial pc s store)
    (stack : Stack img policy f initial parents saved_) :
    ∃ next, advance p policy ⟨f.proc,pc,s⟩ parents m = .ok next ∧
      Related img policy m next (Program.step u.definitions f.worker ⟨Vive.C.label pc,store⟩ saved_) := by
  cases choice : f.projected? (root,symbol) with
  | some leaf => exact projected choice typed active stack
  | none =>
    obtain ⟨_,_,src,tgt,rule⟩ := img.blocks f active.member choice pc active.atPC
    exact ordinary choice src tgt (rule.resolve_right id) typed active stack

end ViveProofs.Renderer.Groups
