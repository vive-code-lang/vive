-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Boolean.Worker
import ViveProofs.Renderer.Workers.Integer
import ViveProofs.Renderer.Workers.Tables
import ViveProofs.Renderer.Words.Step
import ViveProofs.Renderer.Words.Division

/-! One defined Reference step of a matched worker executes its entire
    C block and agrees on the successor, store and return status. -/

namespace ViveProofs.Renderer.Workers
open Vive.Core Native Reference Reference.Machine Arithmetic
open Vive.C.Scalar
open ScalarC.Workers (binding)
open ScalarC.Workers (layout HasType Types Copy Rule jump copy)

variable {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {slots : Slots}
variable {op : IntOp} {x y : Arg} {dst pc yes no : Nat} {m : Memory} {pcs : List Nat}

def copied (slots : Slots) (move : Bool) (src dst : Nat) (value : Value) : Slots :=
  (if move then slots.set! src none else slots).set! dst (some value)

private theorem copy_source (op : Copy i src dst move) (hit : q.code[pc]? = some (.step i yes no))
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    ∃ value, slots[src]? = some (some value) ∧ out = .next ⟨q,yes,copied slots move src dst value⟩ [] m := by
  cases h : liveAt slots src with
  | error e => cases op <;> simp [advance,hit,runOp,scalarResult,h,bind,Except.bind] at ran
  | ok value =>
    refine ⟨value,live_cell h,?_⟩
    cases op <;> simpa [advance,hit,runOp,scalarResult,h,bind,Except.bind,pure,Except.pure,copied] using ran.symm

private theorem transfer {src dst : Variable} (read : store (addr src.place) = some ⟨src.ty,some n,true⟩)
    (ready : store (addr dst.place) = some ⟨dst.ty,old,true⟩) (fit : dst.ty.Fits n) :
    (Fragment.mk [] [.assign (.outer dst.place) (.load (.outer src.place))] (Vive.C.label yes)).exec addr store =
      some ⟨Vive.C.label yes,writeVar store addr dst n⟩ := by
  simp [Fragment.exec_specified,execute,executeWith,Action.exec,State.enter,Expr.eval,State.lookup,read,State.write,ready,guard,
    convert_id fit, writeVar]

private theorem no_windows (plain : ∀ v ∈ q.decl.args, v.ty.isWindow = false) :
    Typing.returnedWindows (environment graph q notes) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro i inside
  have hi : i < q.decl.args.length := List.mem_range.mp inside
  have term := plain q.decl.args[i] (List.getElem_mem ..)
  simp [environment, Typing.env, Typing.Env.ty, Typing.Env.slot, Proc.slots,
    List.getElem?_append_left hi, hi, term]

private theorem release_scalar (p : Payload ty v n) : release v m = m := by
  have h := p.1
  cases v <;> simp [raw] at h <;> simp [release]

/-- A live scalar disposes of its logical value with no heap writes.
    The existing C cell is then free to hold a later value. -/
theorem drop_step (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (hit : q.code[pc]? = some (.step (.drop i) yes no))
    (plain : ∀ v ∈ q.decl.args, v.ty.isWindow = false) (bound : (binding w i).isSome)
    (live : Aligned w addr store slots) :
    advance graph policy ⟨q,pc,slots⟩ [] m = .ok (.next ⟨q,yes,slots.set! i none⟩ [] m) ∧
    Ready graph root notes q yes (slots.set! i none) := by
  have eq : Typing.retire (environment graph q notes) (point notes q pc).frame (.drop i) =
      (point notes q pc).frame := by simp [Typing.retire, no_windows plain]
  have read := ready.reads typed hit
  rw [eq] at read
  have need := (read.2.1 (.take,i) (.head _)).1.1
  obtain ⟨_,var⟩ := Option.isSome_iff_exists.mp bound
  obtain ⟨_,found⟩ := (ready.supplied _ need (live.bound var)).live
  obtain ⟨_,_,_,scalar⟩ := live.read var (live_cell found)
  constructor
  · simp [advance,hit,runOp,found,release_scalar scalar,bind,Except.bind,pure,Except.pure]
  · apply ready.next typed hit .success
    change Supplied (Typing.result _ (Typing.retire _ _ _) _ true) _
    rw [eq]
    exact ready.supplied.clear

theorem matched_point (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (point : ScalarC.Workers.Point q w pcs pc)
    (live : Aligned w addr store slots) (sep : Distinct w addr)
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    Related q w pcs addr m out (w.step addr ⟨Vive.C.label pc,store⟩) := by
  obtain ⟨_,_,hit,fetch,rule⟩ := point
  simp only [Worker.step,fetch]
  cases rule with
  | boolean h => simpa only [Worker.step,fetch] using Boolean.matched typed ready h hit fetch sep live ran
  | division h => simpa only [Worker.step,fetch] using Words.Division.matched h hit fetch sep live ran
  | word h => simpa only [Worker.step,fetch] using Words.matched typed ready visit h hit fetch sep live ran
  | ret =>
    simp [advance,hit,pure,Except.pure] at ran
    subst out
    exact .done live
  | jump next =>
    simp [advance,hit,pure,Except.pure] at ran
    subst out
    exact .next next live
  | drop plain bound next =>
    cases Except.ok.inj (ran.symm.trans (drop_step typed ready hit plain bound live).1)
    exact .next next (live.clear _)
  | clear next =>
    simp [advance,hit,runOp,bind,Except.bind,pure,Except.pure] at ran
    subst out
    exact .next next (live.clear _)
  | integer ty c ok err =>
    obtain ⟨_,exec,done⟩ := integer_step ty c ok err live sep hit ran
    simpa only [exec] using done
  | plainInteger ty c ok =>
    obtain ⟨_,exec,done⟩ := plain_step ty c ok live sep hit ran
    simpa only [exec] using done
  | @table _ _ _ _ _ stored var ty size ok err =>
    obtain ⟨_,exec,done⟩ := table_step (stored:=stored) var ty size ok err live sep hit ran
    simpa only [exec] using done
  | @copy _ _ _ move x y yes _ op left right same ok =>
    obtain ⟨_,get,rfl⟩ := copy_source op hit ran
    obtain ⟨n,src,fit,eq⟩ := live.read left get
    obtain ⟨old,dst⟩ := live.allocated right
    rw [same] at fit eq
    simp only [copy,transfer src dst fit]
    apply Related.next ok
    cases move with
    | false => exact live.put sep right fit eq
    | true => exact (live.clear _).put sep right fit eq

theorem matched_step (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (valid : ScalarC.Workers.Certificate q w) (atPC : pc ∈ valid.pcs)
    (live : Aligned w addr store slots) (sep : Distinct w addr)
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    Related q w valid.pcs addr m out (w.step addr ⟨Vive.C.label pc,store⟩) :=
  matched_point typed ready visit (valid.sites pc atPC) live sep ran

end ViveProofs.Renderer.Workers
