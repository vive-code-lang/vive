-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Banks.Calling
import Vive.Compiler.Service.Banks.Execution
import Vive.Core.Native.Instructions

/-!
# The bank operations selected by the service emitter

The bank argument expression denotes the reference call's actual slots.
The two expressions selected at a fork denote entries that record one
shared reservation. The count premises below compare the prepared worker
inventory with the resolved declarations.
-/
namespace Vive.Compiler.Service.Banks.Emission

open Core Native Reference Scheduler
open C.Service.Banks.Calling (Pointers Start race)

theorem arguments (e : Emitter) (banked : e.frames.banked name) (ids : List Nat) :
    ∃ ps : Pointers, e.bankActuals name ids = [ps.render] ∧ ps.indices = ids := by
  cases ids with
  | nil => exact ⟨.null,by simp [Emitter.bankActuals,banked,Pointers.render],rfl⟩
  | cons i rest =>
    by_cases span : i::rest = List.range' i (i::rest).length
    · refine ⟨.span i (i::rest).length,?_,span.symm⟩
      simp only [Emitter.bankActuals,banked,Bool.not_true,Bool.false_eq_true,if_false,beq_iff_eq,if_pos span,Pointers.render]
    · refine ⟨.vector _,?_,rfl⟩
      simp only [Emitter.bankActuals,banked,Bool.not_true,Bool.false_eq_true,if_false,beq_iff_eq,if_neg span,Pointers.render]
      rfl

theorem passes (e : Emitter) (banked : e.frames.banked name) (rows : Array System.Row)
    (valid : ∀ i ∈ ids, i < rows.size) :
    ∃ ps : Pointers, e.bankActuals name ids = [ps.render] ∧
      C.Service.Banks.gather (table rows) ps.indices = .ok (table (CallSlots.gather rows ids)) := by
  obtain ⟨ps,emit,eq⟩ := arguments e banked ids
  exact ⟨ps,emit,by rw [eq,passing rows ids valid]⟩

theorem fork_call (e : Emitter) (s : Parallel.Site) (right : Bool) (pair : String) (args : List String) :
    let l := e.frames.forkLocals s.left.name
    let r := e.frames.forkLocals s.right.name
    let name := if right then s.right.name else s.left.name
    e.forkCall s right pair args = (Start.choose l r right).render pair (e.toModule.symbol name) args := by
  cases right <;> simp only [Emitter.forkCall,Frames.forkCount,Start.choose,Bool.false_eq_true,if_false,if_true]
  all_goals split <;> first | rfl | split <;> rfl

theorem shared_launch {e : Emitter} {s : Parallel.Site} {a : Activation}
    (caller : a.frame.proc = e.proc)
    (ins : e.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (site : Parallel.site e.proc a.frame.pc = .ok s)
    (l : Machine.findProc e.graph s.left.name = .ok q) (r : Machine.findProc e.graph s.right.name = .ok u)
    (lc : e.frames.forkLocals s.left.name = q.decl.locals.length)
    (rc : e.frames.forkLocals s.right.name = u.decl.locals.length)
    (lh : ∀ i ∈ s.left.slots, i < a.banks.size) (rh : ∀ i ∈ s.right.slots, i < a.banks.size)
    (ran : Scheduler.active e.graph cfg policy a w = .ok (.joining parent s cut (.active left) (.active right),z)) :
    ∃ ls rs, C.Service.Banks.gather (table a.banks) s.left.slots = .ok ls ∧
      C.Service.Banks.gather (table a.banks) s.right.slots = .ok rs ∧
      ∀ during rightFirst, race ls rs (e.frames.forkLocals s.left.name) (e.frames.forkLocals s.right.name)
        w.nextBank.toUInt64 during rightFirst = (table left.banks,table right.banks,during z.nextBank.toUInt64) := by
  rw [←caller] at ins site
  obtain ⟨ls,rs,one,two,claimed⟩ := Execution.launched ins site l r lh rh ran
  exact ⟨ls,rs,one,two,fun during rightFirst => by rw [C.Service.Banks.Calling.race_eq,lc,rc,claimed]⟩

theorem moved {e : Emitter} {gate : Option (GuardedAccess e.proc e.elisions.descriptors)} {a : Activation} (reported : e.frames.reportBanks) (banked : e.banked)
    (caller : a.frame.proc = e.proc) (ins : e.proc.code[a.frame.pc]? = some (.step (.move src dst) y n))
    (typed : e.typeAt src = .ok ty) (live : liveAt a.frame.slots src = .ok value)
    (hs : src < a.banks.size) (hd : dst < a.banks.size) :
    let code := s!"vive_swap_banks({e.bank src}, {e.bank dst}); " ++ e.layout.transfer ty (e.place dst) (e.place src)
    Instructions.emitOp e plans a.frame.pc (.move src dst) y n mode gate narrow = .ok (code ++ " " ++ C.go y) ∧
      ∃ next, Scheduler.active e.graph cfg policy a w = .ok (.active next,w) ∧ next.frame.pc = y ∧
        C.Service.Banks.swap (table a.banks) src dst = .ok (table next.banks) := by
  rw [←caller] at ins
  refine ⟨?_,Execution.moved ins live hs hd⟩
  change (do
    let t ← e.typeAt src
    return (e.placeMove t src dst).render e.layout ++ " " ++ C.go y) = _
  rw [typed]
  simp [PlaceMove.render,Emitter.placeMove,reported,banked,Emitter.bank,String.append_assoc,bind,Except.bind,pure,Except.pure]

end Vive.Compiler.Service.Banks.Emission
