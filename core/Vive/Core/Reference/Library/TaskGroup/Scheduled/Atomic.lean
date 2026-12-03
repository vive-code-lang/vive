-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Port

/-! Replay a checked token method in its scheduled call frame.
    Its sole observed effect is the atomic operation that
    supplied the public result. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval Observe Selection)
open Interleaving.Hosted (Driver)
open Dialogue (Exchange)
variable {d : Driver σ}

open Cancellation (Emitted Response packed)
open Dialogue (Published visible)
variable {op : Cancellation.Operation} {id : UInt64}

private def note : Cancellation.Event → List Mark
  | .created _ => [.other]
  | e => [.atomic e]

private theorem detected (h : Emitted x e) : reported x = note e := by
  cases h <;> try rfl
  case load got =>
    change (match (_ : Option Value) with | some (.word n) => [Mark.atomic (.load _ n)] | _ => [.other]) = _
    rw [got]; rfl

variable (pub : Provider.Supplies p (oracle d) Published)
include pub

private theorem atomic (f : Atomic p dst op) (r : Selection p f.name)
    (actual : run d p policy f.proc (op.arguments id) log tag slots) :
    ∃ e, Response id op e (visible (op.arguments 0).size (.returned tag slots)) ∧ log = note e := by
  have path := r.replay f.found (by simp [f.ordinary]) quiet actual {}
  obtain ⟨_,raw⟩ := path.withLog Dialogue.emitted []
  obtain ⟨e,x,rfl,sent,resp⟩ := Cancellation.Operation.recorded f.cert (publication pub) raw
  have reports := (Cancellation.Operation.realized f.cert (publication pub) raw).replies f.cert.2.native
  rw [f.size] at resp
  refine ⟨e,resp,?_⟩
  have fold : ∀ (x : Exchange), Dialogue.Reported (port d) {} [] x {} log → log = reported x := by
    rintro ⟨target,args,ok,slots⟩ h
    cases target <;> try contradiction
    exact (real h).2
  exact (fold x reports.single).trans (detected sent)

theorem checked (f : Atomic p dst .check) (r : Selection p f.name)
    (actual : run d p policy f.proc (alone (packed id)) log tag slots) :
    ∃ w, tag = (w == 0) ∧ Prefix (alone (packed id)) slots ∧ log = [.atomic (.load id w)] := by
  obtain ⟨e,resp,seen⟩ := atomic (id := id) pub f r actual
  generalize eq : visible _ _ = result_ at resp
  cases resp
  obtain ⟨ok,returned⟩ := visible_prefix (expected := alone (packed id)) eq
  exact ⟨_,ok,returned,seen⟩

theorem signalled (f : Atomic p dst .request) (r : Selection p f.name)
    (actual : run d p policy f.proc (alone (packed id)) log tag slots) :
    tag = true ∧ Prefix (alone (packed id)) slots ∧ log = [.atomic (.set id)] := by
  obtain ⟨e,resp,seen⟩ := atomic (id := id) pub f r actual
  generalize eq : visible _ _ = result_ at resp
  cases resp
  obtain ⟨ok,returned⟩ := visible_prefix (expected := alone (packed id)) eq
  exact ⟨ok,returned,seen⟩

theorem tokenClone (f : Atomic p dst .clone) (r : Selection p f.name)
    (actual : run d p policy f.proc (raw (packed id)) log tag slots) :
    tag = true ∧ Prefix (duplicate (packed id)) slots ∧ log = [.atomic (.cloned id)] := by
  obtain ⟨e,resp,seen⟩ := atomic (id := id) pub f r actual
  generalize eq : visible _ _ = result_ at resp
  cases resp
  obtain ⟨ok,returned⟩ := visible_prefix (expected := duplicate (packed id)) eq
  exact ⟨ok,returned,seen⟩

theorem tokenRelease (f : Atomic p dst .release) (r : Selection p f.name)
    (actual : run d p policy f.proc (alone (packed id)) log tag slots) :
    tag = true ∧ Prefix (gone) slots ∧ log = [.atomic (.released id)] := by
  obtain ⟨e,resp,seen⟩ := atomic (id := id) pub f r actual
  generalize eq : visible _ _ = result_ at resp
  cases resp
  obtain ⟨ok,returned⟩ := visible_prefix (expected := gone) eq
  exact ⟨ok,returned,seen⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
