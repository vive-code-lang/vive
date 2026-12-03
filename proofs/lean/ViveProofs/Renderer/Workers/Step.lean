-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

private theorem checked_inputs
    (hit : q.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    ∃ a b, readInteger slots x = .ok a ∧ readInteger slots y = .ok b := by
  cases lhs : readInteger slots x with
  | error e => simp [advance,hit,runOp,scalarResult,lhs,bind,Except.bind] at ran
  | ok a =>
    cases rhs : readInteger slots y with
    | error e => simp [advance,hit,runOp,scalarResult,lhs,rhs,bind,Except.bind] at ran
    | ok b => exact ⟨a,b,rfl,rfl⟩

private theorem same_types (types : Types w op dst x y) : op.fn ≠ .cast → op.src = op.dst.rep := by
  rcases types.2.1 with cast | same
  · cases h : op.fn <;> simp +decide [h] at cast ⊢
  · exact fun _ => same

private theorem integer_step (types : Types w op dst x y)
    (c : ScalarC.Certificate (layout w) op x y dst (Vive.C.label yes) (Vive.C.label no) (some block))
    (onYes : yes ∈ pcs) (onNo : no ∈ pcs) (live : Aligned w addr store slots) (sep : Distinct w addr)
    (hit : q.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    ∃ s, block.exec addr store = some s ∧ Related q w pcs addr m out (.running s) := by
  obtain ⟨u,v,left,right⟩ := checked_inputs hit ran
  obtain ⟨a,ha,rfl⟩ := live.arg types.2.2.2.1 left
  obtain ⟨b,hb,rfl⟩ := live.arg types.2.2.2.2 right
  obtain ⟨destination,var,ty⟩ := Option.map_eq_some'.mp types.2.2.1
  obtain ⟨argX,argY,home⟩ := operands c.inputs
  change (binding w dst).map Variable.place = some c.args.dst at home
  rw [var] at home
  have homeEq : destination.place = c.args.dst := Option.some.inj home
  have writable : Writable store addr c.args.dst op.dst.rep := by
    obtain ⟨v,slot⟩ := live.allocated var
    exact ⟨v,by simpa [homeEq,ty] using slot⟩
  have input : Reads store addr c.args op.src op.dst.rep a b :=
    ⟨live.operand argX left ha, live.operand argY right hb, writable⟩
  have target := block_correct (yes := Vive.C.label yes) (no := Vive.C.label no)
    c.selected (same_types types) types.1 input
  rw [← Option.some.inj c.parsed] at target
  have logical := advance_integer (p := graph) (policy := policy) (stack := []) (mem := m)
    ⟨q,pc,slots⟩ hit types.1 ha hb left right
  cases Except.ok.inj (ran.symm.trans logical)
  refine ⟨_,target,?_⟩
  cases h : meaning op a b with
  | none => exact .next onNo live
  | some n =>
    have fit := meaning_range types.1 h
    have put := live.put sep var (show destination.ty.Fits n from ty.symm ▸ fit) (ty.symm ▸ stored fit)
    apply Related.next onYes
    simpa [writeVar, homeEq, ty, written, finish, successor] using put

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

theorem matched_point (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (point : ScalarC.Workers.Point q w pcs pc)
    (live : Aligned w addr store slots) (sep : Distinct w addr)
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    Related q w pcs addr m out (w.step addr ⟨Vive.C.label pc,store⟩) := by
  obtain ⟨_,_,hit,fetch,rule⟩ := point
  simp only [Worker.step,fetch]
  cases rule with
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
  | clear next =>
    simp [advance,hit,runOp,bind,Except.bind,pure,Except.pure] at ran
    subst out
    exact .next next (live.clear _)
  | integer ty c ok err =>
    obtain ⟨_,exec,done⟩ := integer_step ty c ok err live sep hit ran
    simpa only [exec] using done
  | table var ty size ok err =>
    obtain ⟨_,exec,done⟩ := table_step var ty size ok err live sep hit ran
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
