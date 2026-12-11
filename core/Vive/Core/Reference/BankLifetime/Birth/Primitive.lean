-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Typed
import Vive.Core.Reference.BankLifetime.Birth.Flow

namespace Vive.Core.Reference.BankLifetime
namespace Birth

open System (Row)
open Table (Flow)
open Scheduler (Activation World Task)
open Interleaving (hit)
open Interleaving.Hosted (Stored)
variable {p : Checked} {q : CheckedProc} {ss us : Slots} {rs ts : Array Row}
variable {a : Activation} {w z : World} {t : Task} {i y n : Nat}

inductive Advanced (p : Checked) (a : Activation) (w : World) (yes no : Nat) : Task → World → Prop
  | wait : Advanced p a w yes no (.active a) w
  | next {z : World} {held : Standard.Local} (tag : Bool) (width : rows.size = a.banks.size) (cursor : z.nextBank = w.nextBank)
      (flow : Flow (frame a.frame.slots a.banks (pending p a.frame.proc a.frame.pc)) w.nextBank
        (frame slots rows (pending p a.frame.proc (if tag then yes else no))) w.nextBank) :
      Advanced p a w yes no (.active {continued a (if tag then yes else no) slots rows with held := held}) z

theorem Body.advanced (body : Body p a.frame.proc) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (tag : Bool) (width : rs.size = a.banks.size) (cursor : z.nextBank = w.nextBank)
    (writes : Writes a.frame.slots a.banks ss rs (pending p a.frame.proc (if tag then y else n)) (targets p a.frame.proc op)) :
    Advanced p a w y n (.active (continued a (if tag then y else n) ss rs)) z :=
  .next tag width cursor (writes.flow (fun _ => body.pending_target site) (body.edges site tag))

theorem Body.denied (body : Body p a.frame.proc) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (cursor : z.nextBank = w.nextBank) : Advanced p a w y n (.active (continued a n a.frame.slots)) z :=
  body.advanced site false rfl cursor (unchanged (fun _ _ => .same _))

private theorem retained (plain : ordinary op || (destinations op).isSome)
    (run : runOp policy ss m op = .ok out) (post : Stored p q out.slots) (out_ : i ∉ targets p q op) :
    Grows ss[i]! out.slots[i]! := by
  rcases Bool.or_eq_true_iff.mp plain with raw | places
  · exact retains raw run i
  obtain ⟨ids,found⟩ := Option.isSome_iff_exists.mp places
  by_cases dst : i ∈ ids
  · have except : (targets p q op) = ids.filter (!nonOwning p q ·) := by
      unfold targets
      split <;> try contradiction
      rw [found]; rfl
    simp [except,dst] at out_
    exact fun _ _ o => (stored_nonOwning post out_ o).elim
  · exact results found run i dst

theorem Body.plain (body : Body p a.frame.proc) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (raw : ordinary op || (destinations op).isSome) (ran : Scheduler.active p cfg policy a w = .ok (t,z))
    (types : Linked.Each (Linked.Typed.shaped p) t) : Advanced p a w y n t z := by
  rw [step_ordinary raw site] at ran
  cases result : runOp policy a.frame.slots w.memory op <;> simp [result,Except.map] at ran
  obtain ⟨rfl,rfl⟩ := ran
  exact body.advanced site _ rfl rfl (unchanged (fun _ => retained raw result types))

private theorem erased (out_ : i ∉ next) : ¬needed next i (ss.set! i none)[i]! := by
  rw [CallInventory.value_eq_join (ss.set! i none),Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,if_pos rfl]
  split <;> simp [needed,out_,nonOwner]

theorem Body.drop (body : Body p a.frame.proc) (site : a.frame.proc.code[a.frame.pc]? = some (.step (.drop i) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advanced p a w y n t z := by
  have out_ : i ∉ pending p a.frame.proc a.frame.pc := by simpa [permitted,permits,pending] using body.operation site
  cases got : liveAt a.frame.slots i <;>
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,runOp,got,bind,Except.bind,pure,Except.pure] at ran
  split at ran <;> cases ran <;> refine body.advanced site true (by simp) rfl ?_
  · apply writing (fun _ h => Ownership.set_other _ _ h)
    intro r _ yes
    exact (erased (fun h => out_ ((body.edges site true) i h).1) yes).elim
  · exact unchanged (fun _ _ => Retains.set (by simp [Grows]) _)

private theorem install (others : ∀ (j : Nat), i ≠ j → us[j]! = ss[j]!) (defaultRow : Row) :
    let row := rs[i]?.getD defaultRow
    Writes ss rs us (rs.set! i {row with next := row.next+1,val := .owner row.next #[]}) next [i] := by
  apply writing others
  intro r at_ _
  simp [at_]

private theorem noIssue (others : ∀ (j : Nat), i ≠ j → us[j]! = ss[j]!) : Writes ss rs us rs next [i] := by
  apply unchanged
  intro j out_
  rw [others j (by simpa [eq_comm] using out_)]
  exact .same _

theorem Body.issue (body : Body p a.frame.proc) (kind : Issuer i op) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advanced p a w y n t z := by
  cases raw : runOp policy a.frame.slots w.memory op with
  | error msg =>
    cases kind <;> simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,raw,bind,Except.bind] at ran
    all_goals split at ran <;> cases ran; exact body.denied site rfl
  | ok out =>
    have rest := kind.others raw
    let remaining := pending p a.frame.proc (if out.ok then y else n)
    have made := install (rs := a.banks) (next := remaining) rest (Row.empty 0)
    cases kind <;> simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,raw,
      bind,Except.bind,pure,Except.pure] at ran
    all_goals
      split at ran
      · cases ran; exact body.denied site rfl
      · split at ran
        · cases ran
          refine body.advanced site out.ok (by simp) rfl ?_
          simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
          exact made
        · cases ran
          exact body.advanced site out.ok rfl rfl (noIssue rest)

end Birth

end Vive.Core.Reference.BankLifetime
