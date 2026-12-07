-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Workers.Step
import ViveProofs.Renderer.Words.DivisionProgress

/-! Each reached scalar block can take its next step when the compiler's
    definite slots are present. Both branches maintain availability. -/

namespace ViveProofs.Renderer.Workers
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open ScalarC.Workers (Rule Copy)
variable {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {slots : Slots}
variable {graph : Checked} {root : String} {notes : Typing.Notes} {src dst pc yes no : Nat}
variable {x y : Arg} {op : IntOp} {held : Typing.Frame} {g : Typing.Env}

private theorem Supplied.move (h : Supplied held slots) :
    Supplied ((held.setIfInBounds dst assigned).setIfInBounds src .vacant)
      ((slots.set! src none).set! dst (some v)) := by
  intro j need range
  have inside : j < slots.size := by simpa using range
  by_cases output : dst = j
  · subst j
    exact ⟨v,by simp [Array.set!_eq_setIfInBounds,inside]⟩
  · have cleared := (h.write (v := v) (state := assigned)).clear (i := src) j need (by simpa using inside)
    simpa [Present, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, output] using cleared

private theorem copy_reads (op : Copy i src dst mv)
    (check : Typing.Reads g (Typing.retire g held i) i) : Typing.Holds held src true := by
  cases op with
  | duplicate => exact (check.2.1 (.read,src) (.head _)).1
  | move => exact (check.2.1 (.take,src) (.tail _ (.head _))).1.1

private theorem copy_supplies (op : Copy i src dst mv) (post : Supplied held slots) :
    Supplied (Typing.result g (Typing.retire g held i) i true) (copied slots mv src dst v) := by
  cases op with
  | duplicate => exact post.write
  | move => exact post.move

private theorem reads_integer (tx : ScalarC.Workers.ArgType w op.src x) (ty : ScalarC.Workers.ArgType w op.src y)
    (check : Typing.Reads g held (.scalar dst (.integer op x y)))
    (supplied : Supplied held slots) (live : Aligned w addr store slots) :
    ∃ a b, readInteger slots x = .ok a ∧ readInteger slots y = .ok b := by
  obtain ⟨a,left⟩ := live.readableArg tx (by
    rintro i rfl
    apply supplied
    apply check.1
    cases y with
    | lit _ => exact .head _
    | reg _ => exact .tail _ (.head _))
  obtain ⟨b,right⟩ := live.readableArg ty (by
    rintro i rfl
    apply supplied
    apply check.1
    cases x <;> exact .head _)
  exact ⟨a,b,left,right⟩

private theorem integer_supplies (supply : Supplied held slots) :
    Supplied (Typing.result g held (.scalar dst (.integer op x y)) true) (slots.set! dst (some v)) := by
  cases x <;> cases y <;> exact supply.write

private theorem refuses_integer (ev : op.eval a b = none) :
    Typing.refuses g pc ctx (.scalar dst (.integer op x y)) := by
  have checked : op.fn.checked := by
    obtain ⟨fn,r,d⟩ := op
    cases fn <;> first | rfl | simp +decide [IntOp.eval,IntFn.checked] at ev
  obtain ⟨f,vacancy⟩ := ctx
  cases vacancy <;> change (op.fn.checked && true) = true <;> rw [checked] <;> rfl

private theorem integer_progress (typed : Typing.WellTyped graph root notes)
    (ready : Ready graph root notes q pc slots) (live : Aligned w addr store slots)
    (hit : q.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (tx : ScalarC.Workers.ArgType w op.src x) (ty : ScalarC.Workers.ArgType w op.src y) :
    Progress graph root notes policy q pc slots m := by
  obtain ⟨a,b,readX,readY⟩ := reads_integer tx ty (ready.reads typed hit) ready.supplied live
  cases ev : op.eval a b with
  | none =>
    refine ⟨.next ⟨q,no,slots⟩ [] m,?_,ready.next typed hit (.refusal (refuses_integer ev)) ready.supplied⟩
    simp [advance,hit,runOp,scalarResult,readX,readY,ev,bind,Except.bind,pure,Except.pure]
  | some n =>
    refine ⟨.next ⟨q,yes,slots.set! dst (some (integerValue op.dst n))⟩ [] m,?_,
      ready.next typed hit .success (integer_supplies ready.supplied)⟩
    simp [advance,hit,runOp,scalarResult,readX,readY,ev,bind,Except.bind,pure,Except.pure]

theorem progress_point (proved : ScalarC.Workers.Point q w pcs pc)
    (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (live : Aligned w addr store slots) : Progress graph root notes policy q pc slots m := by
  obtain ⟨_,_,hit,_,rule⟩ := proved
  cases rule with
  | boolean h => exact Boolean.progress typed ready h hit live
  | division h => exact Words.Division.progress typed ready live hit h.1
  | word h => exact Words.progress typed ready live hit h
  | @ret ok =>
    exact ⟨.stop (.returned ok slots) m,by simp [advance,hit,pure,Except.pure],True.intro⟩
  | @jump k _ =>
    exact ⟨.next ⟨q,k,slots⟩ [] m,by simp [advance,hit,pure,Except.pure],
      ready.next typed hit .jump ready.supplied⟩
  | drop plain bound _ =>
    obtain ⟨ran,after_⟩ := drop_step (policy := policy) (m := m) typed ready hit plain bound live
    exact ⟨_,ran,after_⟩
  | @clear _ dst _ _ =>
    exact ⟨.next ⟨q,_,slots.set! dst none⟩ [] m,
      by simp [advance,hit,runOp,bind,Except.bind,pure,Except.pure],ready.next typed hit .success ready.supplied.clear⟩
  | integer ty _ _ _ => exact integer_progress typed ready live hit ty.2.2.2.1 ty.2.2.2.2
  | plainInteger ty _ _ =>
    obtain ⟨_,_,_,_,left,right⟩ := ty
    exact integer_progress typed ready live hit left right
  | @table i v yes no t _ var ty _ _ _ =>
    have read := ready.reads typed hit
    have need := (read.2.1 (.update,i) (.head _)).1.1
    obtain ⟨k,src,_⟩ := live.word var ty (ready.supplied _ need (live.bound var))
    cases found : t.words[k.toNat]? with
    | none =>
      have refuses : Typing.refuses (environment graph q notes) pc (point notes q pc) (.lookup i t) := by
        generalize point notes q pc = info
        obtain ⟨_,vacancy⟩ := info
        cases vacancy <;> rfl
      refine ⟨.next ⟨q,no,slots⟩ [] m,?_,ready.next typed hit (.refusal refuses) ready.supplied⟩
      simp [advance,hit,runOp,src,found,bind,Except.bind,pure,Except.pure]
    | some val =>
      refine ⟨.next ⟨q,yes,slots.set! i (some (.word val))⟩ [] m,?_,
        ready.next typed hit .success ready.supplied.replace⟩
      simp [advance,hit,runOp,src,found,bind,Except.bind,pure,Except.pure]
  | @copy _ src dst mv _ _ yes _ op from_ _ _ _ =>
    obtain ⟨v,found⟩ := (ready.supplied _ (copy_reads op (ready.reads typed hit)) (live.bound from_)).live
    refine ⟨.next ⟨q,yes,copied slots mv src dst v⟩ [] m,?_,
      ready.next typed hit .success (copy_supplies op ready.supplied)⟩
    cases op <;> simp [advance,hit,runOp,scalarResult,found,copied,bind,Except.bind,pure,Except.pure]

theorem progress (cert : ScalarC.Workers.Certificate q w) (atPC : pc ∈ cert.pcs)
    (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (live : Aligned w addr store slots) : Progress graph root notes policy q pc slots m :=
  progress_point (cert.sites pc atPC) typed ready live

end ViveProofs.Renderer.Workers
