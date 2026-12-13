-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Plain
import ViveProofs.Renderer.Objects.Byte
import ViveProofs.Renderer.Objects.Integer
import ViveProofs.Renderer.Views.Group.Expressions

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open ScalarC.Workers (Formula Rendered)
open C.Objects.Machine (Block)
variable {ctx : Scope} {c : Cells} {s : Slots} {m : Memory}

theorem compute (h : Match ctx base m s c) (trace : Reference.History p policy q init pc s)
    (val : Words.Readable s f) (src : runOp policy s m (f.source d) = .ok out) (dst : ctx.address d = some target)
    (chosen : Rendered q pc ctx.words ctx.words f term) :
    Follows ctx base m c (writesSlot (f.source d)) out y n ((Block.assign target term y).eval ctx.vars c m.regions base) := by
  obtain ⟨num,value⟩ := Words.formula_reads_of val
  have reads : Words.OperandValues ctx.words (C.Objects.Machine.lookup ctx.vars c) s f :=
    fun _ _ _ _ arg read => h.arg read arg
  obtain ⟨ty,got⟩ := Words.Narrow.rendered_of (fun plan => plan.upper_on_visit trace.toRaw) reads
    (fun _ pos _ _ place read => ⟨.u64,reads _ pos place read⟩) chosen value
  rw [Words.formula_run value] at src
  cases src
  have index_ : writesSlot (f.source d) = some d := by cases f <;> rfl
  rw [index_]
  exact assigned h dst got

theorem transfer (h : Match ctx base m s c) (trace : Reference.History p policy q init pc s)
    (typed : Core.Typing.WellTyped p root notes) (here : Typed.Active p root notes policy q init pc s)
    (site : q.code[pc]? = some (.step op y n)) (rule : Rule q pc ctx (.step op y n) b)
    (src : runOp policy s m op = .ok out) :
    Follows ctx base m c (writesSlot op) out (C.label y) (C.label n) (b.eval ctx.vars c m.regions base) := by
  cases rule with
  | @move srcIdx _ dst _ k _ _ from_ to_ read write =>
    obtain ⟨v,live,last⟩ := Result.bind_ok src
    cases last
    obtain ⟨bits,holds,normal,loaded⟩ := h.number live read from_
    have cv : C.Objects.Machine.converted (C.Objects.Machine.ctype k) ((C.Objects.Machine.ctype k).convert bits.toNat) = .number bits := by
      rw [C.Objects.Machine.converted,convert_id (convert_range _ _),normal]
    have dest := (h.clear srcIdx).updated (Scope.bound to_) (by rw [write.1]; exact Holds.number holds normal)
    refine ⟨_,?_,dest,id,.set trivial⟩
    unfold ObjectC.Machine.Eval at loaded
    simp [Block.eval,loaded,C.Objects.Machine.put,Scope.typeAt write to_,cv,h.set to_]
  | integer spec => exact integer h spec src
  | plain spec => exact plainStep h spec src
  | @decided f a z yes no target plan edge =>
    obtain ⟨x,left,more⟩ := Result.bind_ok src
    obtain ⟨v,right,done_⟩ := Result.bind_ok more
    cases done_
    have same := Words.decided_edge plan trace.toRaw edge left right
    subst target
    refine ⟨c,?_,h,id,.same⟩
    cases f.eval x v <;> rfl
  | load plan bound layout => exact byteLoad trace plan bound layout h src
  | object ok format found => exact h.object ok format found src
  | compute w place expr =>
    obtain ⟨dst,form,rfl⟩ := w
    exact compute h trace (Views.Group.formulaReadable typed here form site) src place expr

end ViveProofs.Renderer.Objects
