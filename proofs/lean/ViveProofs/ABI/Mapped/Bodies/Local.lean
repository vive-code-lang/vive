-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Local
import Vive.Core.Reference.InstructionStep
import ViveProofs.ABI.Mapped.Bodies.Division
import ViveProofs.ABI.Mapped.Bodies.Products
import ViveProofs.ABI.Mapped.Bodies.Index
import ViveProofs.ABI.Mapped.Bodies.Bounds

namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Body (Space Datum Cells Block)
variable {schema : Schema} {space : Space} {mem : Memory} {r : Row} {c : Cells} {s : Slots}
variable {w : Context} {p : Checked} {policy : RunPolicy}

theorem ordinary (site : w.proc.code[pc]? = some (.step op yes no))
    (ok : runOp policy s mem op = .ok e) :
    advance p policy ⟨w.proc,pc,s⟩ stack mem = .ok (.next ⟨w.proc,if e.ok then yes else no,e.slots⟩ stack e.mem) ∧
    RawStep w.proc policy pc s (if e.ok then yes else no) e.slots :=
  ⟨advance_of_runOp site ok,.op site ok⟩

/-- Every validated local pair advances to related frames. The input
record storage and logical byte regions are unchanged. -/
theorem transition (sized : s.size = w.proc.decl.slots.length) (current : Holds schema space mem r c s)
    (site : w.proc.code[pc]? = some ins) (path : Path w policy pc s) (pair_ : Local schema w pc r ins b) :
    ∃ k next cells, (advance p policy ⟨w.proc,pc,s⟩ stack mem = .ok (.next ⟨w.proc,k,next⟩ stack mem) ∧
      RawStep w.proc policy pc s k next) ∧
      b.execute space c w.worker.vars = some ⟨Vive.C.label k,cells⟩ ∧ w.active k ∧
      next.size = w.proc.decl.slots.length ∧ Holds schema space mem (w.row k) cells next := by
  cases pair_ with
  | jump at_ => exact ⟨_,s,c,⟨by simp [advance,site,pure,Except.pure],.jump site⟩,rfl,at_.1,sized,current.restrict at_.2⟩
  | clear at_ =>
    refine ⟨_,_,c,ordinary site (show runOp _ _ _ _ = .ok ⟨true,_,mem⟩ from rfl),rfl,at_.1,?_,?_⟩
    · simpa using sized
    · exact Holds.restrict (current.lost none) at_.2
  | drop passive live at_ =>
    exact ⟨_,_,c,ordinary site (dropped passive current live),rfl,at_.1,by simpa using sized,
      Holds.restrict (current.lost none) at_.2⟩
  | @move src t dst _ _ live room next =>
    obtain ⟨x,v,physical,source,paired⟩ := current.get live
    have ran : runOp policy s mem (.move src dst) = .ok ⟨true,(s.set! src none).set! dst (some v),mem⟩ := by
      simp [runOp,source,bind,Except.bind,pure,Except.pure]
    exact ⟨_,_,Body.put c dst x,ordinary site ran,by simp [Block.execute,Body.Expr.eval,Body.value,physical],next.1,by simpa using sized,
      Holds.restrict (Holds.overwrite (current.lost (i := src) none) (by simpa [sized] using room.1) paired) next.2⟩
  | checked input room yes no cert =>
    obtain ⟨flag,slots,cells,ran,jump,active,sz,paired⟩ := checked_step sized current input room yes no cert
    exact ⟨_,slots,cells,ordinary site ran,jump,active,sz,paired⟩
  | extract rule =>
    obtain ⟨flag,slots,cells,ran,jump,active,sz,paired⟩ := extract_step sized current rule
    exact ⟨_,slots,cells,ordinary site ran,jump,active,sz,paired⟩
  | inject arm room live target =>
    obtain ⟨logical,physical,ran,ok,sz,paired⟩ := inject_step current (sized ▸ room.1) arm live
    exact ⟨_,logical,physical,ordinary site ran,ok,target.1,sz.trans sized,paired.restrict target.2⟩
  | product rule target =>
    obtain ⟨logical,physical,ran,ok,sz,paired⟩ := product_step sized current rule
    exact ⟨_,logical,physical,ordinary site ran,by simp [Block.execute,ok],target.1,sz.trans sized,paired.restrict target.2⟩
  | project live inside room next =>
    obtain ⟨v,ran,read⟩ := project_step current live inside
    exact ⟨_,_,_,ordinary site ran,by simp [Block.execute,read],next.1,by simpa using sized,
      Holds.restrict (current.overwrite (sized ▸ room.1) (.word (n := v))) next.2⟩
  | divide checked =>
    obtain ⟨flag,slots,cells,ran,jump,active,sz,paired⟩ := divide_step path sized current checked
    exact ⟨_,slots,cells,ordinary site ran,jump,active,sz,paired⟩
  | assign a valid at_ =>
    obtain ⟨x,y,ev,run_,paired⟩ := computes path current a.computes
    have inside : a.dst < s.size := sized ▸ valid.1
    exact ⟨_,_,Body.put c a.dst x,ordinary site run_,by simp [Block.execute,ev],at_.1,by simpa using sized,
      Holds.restrict (current.overwrite inside paired) at_.2⟩
  | discard a at_ =>
    obtain ⟨_,y,_,run_,_⟩ := computes path current a.computes
    exact ⟨_,_,c,ordinary site run_,rfl,at_.1,by simpa using sized,Holds.restrict (current.lost (some y)) at_.2⟩
  | test h yes no =>
    obtain ⟨flag,ev,run_⟩ := decides current h
    cases flag with
    | false => exact ⟨_,s,c,ordinary site run_,by simp [Block.execute,ev],no.1,sized,current.restrict no.2⟩
    | true => exact ⟨_,s,c,ordinary site run_,by simp [Block.execute,ev],yes.1,sized,current.restrict yes.2⟩
  | @folded x z op dir y n left right seen at_ =>
    obtain ⟨a,_,lhs⟩ := current.word left
    obtain ⟨b,_,rhs⟩ := current.word right
    obtain ⟨_,visit⟩ := path.visit
    have decided := Renderer.Words.Branches.decided seen visit lhs rhs
    have took : runOp policy s mem (.cmp op x z) = .ok ⟨dir,s,mem⟩ := by
      simp [runOp,lhs,rhs,decided,bind,Except.bind,pure,Except.pure]
    exact ⟨_,s,c,ordinary site took,rfl,at_.1,sized,current.restrict at_.2⟩
  | @get src idx dst y n a valid yes no =>
    obtain ⟨v,i,atSrc,val,h⟩ := indexed current a dst
    split at h
    · rename_i lt
      obtain ⟨x,v',ev,run_,paired⟩ := h
      have inside : dst < s.size := sized ▸ valid.1
      exact ⟨_,_,Body.put c dst x,ordinary site run_,by simp [Block.execute,atSrc,val,show ¬v.count ≤ i from Nat.not_le_of_gt lt,ev],yes.1,by simpa using sized,
        Holds.restrict (current.overwrite inside paired) yes.2⟩
    · rename_i ge
      exact ⟨_,s,c,ordinary site h,by simp [Block.execute,atSrc,val,ge],no.1,sized,current.restrict no.2⟩
  | @elided src idx dst y n a valid skip yes =>
    obtain ⟨v,i,atSrc,val,h⟩ := indexed current a dst
    have inside := path.inside skip site current a atSrc val
    rw [if_pos inside] at h
    obtain ⟨x,v',ev,run_,paired⟩ := h
    have slot : dst < s.size := sized ▸ valid.1
    exact ⟨_,_,Body.put c dst x,ordinary site run_,by simp [Block.execute,Body.Expr.eval,atSrc,val,ev],
      yes.1,by simpa using sized,Holds.restrict (current.overwrite slot paired) yes.2⟩

end ViveProofs.ABI.Mapped.Bodies
