-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Workers.Storage
import ViveProofs.Renderer.Plain.Block

/-! The checked and unconditional integer worker rules use the
    corresponding physical operands and preserve slot alignment. -/

namespace ViveProofs.Renderer
open Vive.Core Native Reference Arithmetic
variable {op : IntOp}

def resultOf (dst : Nat) (domain : IntDomain) (s : Slots) (m : Memory) : Option Int → Effect
  | none => ⟨false,s,m⟩
  | some n => ⟨true,s.set! dst (some (integerValue domain (intWord n))),m⟩

theorem resolveInteger {P Q : Int → Prop} (valid : ScalarC.Workers.ValidDomain op.dst)
    (ran : runOp policy s m (.scalar dst (.integer op x y)) = .ok out)
    (lhs : ∀ w, readInteger s x = .ok w → ∃ a, w = intWord a ∧ InRange op.src a ∧ P a)
    (rhs : ∀ w, readInteger s y = .ok w → ∃ b, w = intWord b ∧ InRange op.rightRep b ∧ Q b) :
    ∃ a b, out = resultOf dst op.dst s m (meaning op a b) ∧ P a ∧ Q b := by
  cases left : readInteger s x with
  | error => simp [runOp,scalarResult,left,bind,Except.bind] at ran
  | ok u =>
    cases right : readInteger s y with
    | error => simp [runOp,scalarResult,left,right,bind,Except.bind] at ran
    | ok v =>
      obtain ⟨a,rfl,ha,l⟩ := lhs u left
      obtain ⟨b,rfl,hb,r⟩ := rhs v right
      refine ⟨a,b,?_,l,r⟩
      cases eq : meaning op a b <;>
        simpa [resultOf,runOp,scalarResult,left,right,eval_eq op a b valid ha hb,eq,bind,Except.bind,pure,Except.pure] using ran.symm

theorem commonType (cond_ : op.fn == .cast ∨ op.src = op.dst.rep) : op.fn ≠ .cast → op.src = op.dst.rep := by
  rcases cond_ with cast | same
  · cases h : op.fn <;> simp +decide [h] at cast ⊢
  · exact fun _ => same

end ViveProofs.Renderer

namespace ViveProofs.Renderer.Workers
open Vive.Core Native Reference Reference.Machine Arithmetic
open Vive.C.Scalar
open ScalarC.Workers (binding)
open ScalarC.Workers (layout HasType Types ArgType PlainTypes)

variable {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {slots : Slots}
variable {op : IntOp} {x y : Arg} {dst pc yes no : Nat} {m : Memory} {pcs : List Nat}

private theorem inputs (tx : ArgType w op.src x) (ty : ScalarC.Workers.RightType w op y) (live : Aligned w addr store slots)
    (hit : q.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    ∃ a b, InRange op.src a ∧ InRange op.rightRep b ∧ readInteger slots x = .ok (intWord a) ∧ readInteger slots y = .ok (intWord b) := by
  cases lhs : readInteger slots x with
  | error e => simp [advance,hit,runOp,scalarResult,lhs,bind,Except.bind] at ran
  | ok a =>
    cases rhs : readInteger slots y with
    | error e => simp [advance,hit,runOp,scalarResult,lhs,rhs,bind,Except.bind] at ran
    | ok b =>
      obtain ⟨u,hu,rfl⟩ := live.arg tx lhs
      by_cases count : op.fn.shifts
      · refine ⟨u,b.toNat,hu,?_,rfl,?_⟩
        · simpa [IntOp.rightRep,count] using (count_word b).1
        exact congrArg Except.ok (intWord_nat b).symm
      obtain ⟨v,hv,rfl⟩ := live.arg (ty.data count) rhs
      exact ⟨u,v,hu,by simpa [IntOp.rightRep,count] using hv,rfl,rfl⟩

private theorem target (t : HasType w dst ty) (home : (layout w).place dst = some place) :
    ∃ v, binding w dst = some v ∧ v.ty = ty ∧ v.place = place := by
  obtain ⟨v,loc,ty⟩ := Option.map_eq_some'.mp t
  change (binding w dst).map Variable.place = some place at home
  rw [loc] at home
  exact ⟨v,loc,ty,Option.some.inj home⟩

theorem same_types (types : ScalarC.Workers.TypesAt vars op dst x y) : op.fn ≠ .cast → op.src = op.dst.rep :=
  commonType types.2.1

theorem refusal_not_total (ha : InRange op.src a) (h : meaning op a b = none) : ¬ ScalarC.TotalCast op := by
  intro cast
  simp [meaning,checked,cast.1,Int.le_trans cast.2.1 ha.1,Int.le_trans ha.2 cast.2.2] at h

theorem integer_step (types : Types w op dst x y)
    (c : ScalarC.Certificate (layout w) op x y dst (Vive.C.label yes) (Vive.C.label no) (some block))
    (onYes : yes ∈ pcs ∨ block.next ≠ Vive.C.label yes) (onNo : no ∈ pcs ∨ ScalarC.TotalCast op)
    (live : Aligned w addr store slots) (sep : Distinct w addr)
    (hit : q.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    ∃ s, block.exec addr store = some s ∧ Related q w pcs addr m out (.running s) := by
  obtain ⟨a,b,ha,hb,left,right⟩ := inputs types.2.2.2.1 types.2.2.2.2 live hit ran
  obtain ⟨argX,argY,home⟩ := operands c.inputs
  obtain ⟨destination,var,ty,homeEq⟩ := target types.2.2.1 home
  have writable : Writable store addr c.args.dst op.dst.rep := by
    obtain ⟨v,slot⟩ := live.allocated var
    exact ⟨v,by simpa [homeEq,ty] using slot⟩
  have input : Reads store addr c.args op.src op.rightRep op.dst.rep a b :=
    ⟨live.operand argX left ha, live.operand argY right hb, writable⟩
  have target := block_correct (yes := Vive.C.label yes) (no := Vive.C.label no)
    c.selected (same_types types) types.1 input
  have execution := target
  rw [← Option.some.inj c.parsed] at target
  have logical := advance_integer (p := graph) (policy := policy) (stack := []) (mem := m)
    ⟨q,pc,slots⟩ hit types.1 ha hb left right
  cases Except.ok.inj (ran.symm.trans logical)
  refine ⟨_,target,?_⟩
  cases h : meaning op a b with
  | none => exact .next (onNo.resolve_right (refusal_not_total ha h)) live
  | some n =>
    have fit := meaning_range types.1 h
    have put := live.put sep var (show destination.ty.Fits n from ty.symm ▸ fit) (ty.symm ▸ stored fit)
    have next : block.next = Vive.C.label yes := by
      rw [Option.some.inj c.parsed, ScalarC.block]
      split
      · rename_i zero
        rw [ScalarC.block, if_pos zero, h] at execution
        exact congrArg Exit.label (Option.some.inj execution)
      · rfl
    apply Related.next (onYes.resolve_right (fun h => h next))
    simpa [writeVar, homeEq, ty, written, finish, successor] using put

theorem boolean_result (cmp : op.fn.compares) (h : meaning op a b = some n) : n = 0 ∨ n = 1 := by
  obtain ⟨fn,r,d⟩ := op
  cases fn <;> simp [IntFn.compares] at cmp
  all_goals simp only [meaning,Option.some.injEq] at h
  all_goals split at h <;> simp [←h]

private theorem storable (domain : Representable op.dst) (cmp : op.fn.compares → op.dst = .word)
    (h : meaning op a b = some n) :
    (ScalarC.Plain.resultType op).Fits n ∧ Payload (ScalarC.Plain.resultType op) (integerValue op.dst (intWord n)) n := by
  unfold ScalarC.Plain.resultType
  split
  · rename_i yes_
    rw [cmp yes_]
    exact ⟨(boolean_fits n).mpr (boolean_result yes_ h),rfl,fun _ => rfl⟩
  · have range := meaning_range domain h
    exact ⟨range,stored range⟩

theorem plain_step (types : PlainTypes w op dst x y)
    (c : ScalarC.Plain.Certificate (layout w) op x y dst (Vive.C.label yes) (some block))
    (onYes : yes ∈ pcs) (live : Aligned w addr store slots) (sep : Distinct w addr)
    (hit : q.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    ∃ s, block.exec addr store = some s ∧ Related q w pcs addr m out (.running s) := by
  obtain ⟨domain,shape,cmp,dest,tx,ty⟩ := types
  obtain ⟨a,b,ha,hb,left,right⟩ := inputs tx ty live hit ran
  obtain ⟨argX,argY,home⟩ := operands c.inputs
  obtain ⟨destination,var,ty_,homeEq⟩ := target dest home
  obtain ⟨old,slot⟩ := live.allocated var
  rw [homeEq,ty_] at slot
  have store_ (h : op.fn.compares = false) : ScalarC.Plain.resultType op = .fixed op.dst.rep := by
    simp [ScalarC.Plain.resultType,h]
  obtain ⟨n,answer,exec⟩ := Plain.runs (yes := Vive.C.label yes) c.selected shape store_
    (live.operandIn argX left ha []) (live.operandIn argY right hb []) slot
  rw [←Option.some.inj c.parsed] at exec
  have trace := advance_integer (p := graph) (policy := policy) (stack := []) (mem := m)
    ⟨q,pc,slots⟩ hit domain ha hb left right
  rw [answer] at trace
  cases Except.ok.inj (ran.symm.trans trace)
  refine ⟨_,exec,?_⟩
  obtain ⟨range,output⟩ := storable domain cmp answer
  have put := live.put sep var (ty_.symm ▸ range) (ty_.symm ▸ output)
  apply Related.next onYes
  simpa [writeVar,homeEq,ty_,Plain.effect,successor] using put

end ViveProofs.Renderer.Workers
