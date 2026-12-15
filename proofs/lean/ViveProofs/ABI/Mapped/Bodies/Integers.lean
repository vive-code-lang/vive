-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Values
import ViveProofs.ABI.Mapped.Bodies.Frames
import ViveProofs.ABI.Mapped.Bodies.Retention
import ViveProofs.Renderer.Plain.Evaluation
import ViveProofs.Arithmetic.Evaluation
import ViveProofs.Renderer.Workers.WordStorage

/-! The scalar integer proofs use the physical word cells in a mapped
frame. Each arithmetic refusal leaves every caller cell intact. -/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native Native.MappedC Native.MappedC.Bodies Reference Vive.C.Mapped
variable {schema : Schema} {space : Body.Space} {mem : Memory} {r : Row} {c : Body.Cells} {s : Slots}

theorem located {vs : Body.Vars} (var : destination vs i = some v) :
    v.ty = .u64 ∧ vs.address v.place = i ∧ vs.type? i = some .word := by
  obtain ⟨src,find_,hit⟩ := Option.bind_eq_some.mp var
  split at hit <;> try contradiction
  rename_i h
  cases Option.some.inj hit
  exact ⟨rfl,by change vs.address src.place = i; simp [Body.Vars.address,h.2],
    by simp [Body.Vars.type?,find_,h.1]⟩

theorem operand (current : Holds schema space mem r c s) (live : hasWord r x)
    (link : (homes vs).arg x = some term) (read : readArg s x = .ok w) :
    Renderer.Workers.WordVal ((Vive.C.Scalar.State.mk (Body.physical vs c) temps).lookup vs.address) term w := by
  obtain ⟨_,got,same⟩ := current.word live
  cases Except.ok.inj (same.symm.trans read)
  cases x with
  | lit a =>
    cases read
    cases Option.some.inj link
    exact Renderer.eval_literal (Renderer.word_range _)
  | reg i =>
    cases find_ : destination vs i with
    | none => simp [homes,home,Native.ScalarC.Homes.arg,find_] at link
    | some var =>
      simp [homes,home,Native.ScalarC.Homes.arg,find_] at link
      subst term
      change c i = _ at got
      obtain ⟨_,address,ty⟩ := located find_
      simp [Renderer.Workers.WordVal,Renderer.Eval,Vive.C.Scalar.Expr.eval,Vive.C.Scalar.State.lookup,
        address,Body.physical,ty,got,Body.payload]

private theorem asInteger {x : Arg} (read : readArg s x = .ok w) : readInteger s x = .ok w := by
  cases x with
  | lit _ => exact read
  | reg i =>
    unfold readArg at read
    obtain ⟨v,got,word⟩ := Result.bind_ok read
    cases v <;> try contradiction
    cases word
    simp [readInteger,got,bind,Except.bind,pure,Except.pure]

private theorem integer_run {op : IntOp} (h : Holds schema space mem r c s)
    (input : IntegerWords r op x y) (hx : (homes vs).arg x = some lhs) (hy : (homes vs).arg y = some rhs) :
    let get := (Vive.C.Scalar.State.enter temps (Body.physical vs c)).lookup vs.address
    ∃ a b, Renderer.Eval get (.cast (.fixed op.src) lhs) (.fixed op.src) a ∧
      Renderer.Eval get (.cast (.fixed op.rightRep) rhs) (.fixed op.rightRep) b ∧
      runOp policy s mem (.scalar d (.integer op x y)) = .ok (match Arithmetic.meaning op a b with
        | some n => ⟨true,s.set! d (some (.word (intWord n))),mem⟩
        | none => ⟨false,s,mem⟩) := by
  obtain ⟨src,dst,domain,left,right⟩ := input
  obtain ⟨a,_,readX⟩ := h.word left
  obtain ⟨b,_,readY⟩ := h.word right
  have other : op.rightRep = IntDomain.word.rep := by simp [IntOp.rightRep,src]
  let get := (Vive.C.Scalar.State.enter temps (Body.physical vs c)).lookup vs.address
  have rx : Renderer.Eval get (.cast (.fixed op.src) lhs) (.fixed op.src) a.toNat := by
    rw [src]; exact Renderer.eval_cast_eq (operand h left hx readX) (Renderer.word_range a)
  have ry : Renderer.Eval get (.cast (.fixed op.rightRep) rhs) (.fixed op.rightRep) b.toNat := by
    rw [other]; exact Renderer.eval_cast_eq (operand h right hy readY) (Renderer.word_range b)
  refine ⟨_,_,rx,ry,?_⟩
  have calc_ := Arithmetic.eval_eq op a.toNat b.toNat domain (Renderer.cast_range rx) (Renderer.cast_range ry)
  rw [Renderer.intWord_nat,Renderer.intWord_nat] at calc_
  have oct : (op.dst == .octet) = false := by
    generalize op.dst = d at *
    cases d with
    | mk rep _ _ => cases dst; rfl
  cases ans : Arithmetic.meaning op a.toNat b.toNat <;>
    simp [runOp,scalarResult,asInteger readX,asInteger readY,calc_,ans,integerValue,oct,bind,Except.bind,pure,Except.pure]

theorem plain_run {op : IntOp} (h : Holds schema space mem r c s)
    (input : IntegerWords r op x y) (sel : plain vs op x y = some rhs) :
    ∃ v, rhs.eval (Body.values vs c) = some v ∧ runOp policy s mem (.scalar d (.integer op x y)) =
      .ok ⟨true,s.set! d (some (.word (intWord ((ScalarC.Plain.resultType op).convert v.val)))),mem⟩ := by
  obtain ⟨_,hx,expr⟩ := Option.bind_eq_some.mp sel
  obtain ⟨_,hy,term⟩ := Option.bind_eq_some.mp expr
  obtain ⟨a,b,rx,ry,ran⟩ := integer_run (temps := []) (d := d) (policy := policy) h input hx hy
  have shape : ScalarC.Plain.Compatible op := .inr (.inr (input.1.trans input.2.1.symm))
  have dest (cond : op.fn.compares = false) : ScalarC.Plain.resultType op = .fixed op.dst.rep := by
    simp [ScalarC.Plain.resultType,cond]
  obtain ⟨n,meaning,v,ev,convert⟩ := Renderer.Plain.evaluates term shape dest rx ry
  exact ⟨v,ev,by simpa [meaning,convert] using ran⟩

theorem checked_step {w : Context} (size : s.size = w.proc.decl.slots.length) (h : Holds schema space mem r c s)
    (input : IntegerWords r op x y) (room : w.valid d .word) (yes : w.next ok (emit r d .word)) (no : w.next fail r)
    (cert : ScalarC.Certificate (homes w.worker.vars) op x y d (Vive.C.label ok) (Vive.C.label fail) (some frag)) :
    ∃ flag next cells,
      runOp policy s mem (.scalar d (.integer op x y)) = .ok ⟨flag,next,mem⟩ ∧
      (Body.Block.fragment frag).execute space c w.worker.vars = some ⟨Vive.C.label (if flag then ok else fail),cells⟩ ∧
      w.active (if flag then ok else fail) ∧ next.size = w.proc.decl.slots.length ∧
      Holds schema space mem (w.row (if flag then ok else fail)) cells next := by
  let vs : Body.Vars := w.worker.vars
  obtain ⟨hx,hy,place⟩ := Renderer.operands cert.inputs
  obtain ⟨a,b,rx,ry,ran⟩ := integer_run (temps := [.fixed op.dst.rep]) (d := d) (policy := policy) h input hx hy
  obtain ⟨v,found,target⟩ := Option.map_eq_some'.mp place
  obtain ⟨_,addr,decl⟩ := located found
  rw [target] at addr
  have slot : Renderer.Writable (Body.physical vs c) vs.address cert.args.dst op.dst.rep := by
    refine ⟨(c d).bind Body.payload,?_⟩
    simp [vs,Body.physical,addr,decl,input.2.1]; rfl
  have actual := Renderer.block_correct (yes := Vive.C.label ok) (no := Vive.C.label fail)
    cert.selected (fun _ => input.1.trans input.2.1.symm) input.2.2.1 ⟨rx,ry,slot⟩
  rw [←Option.some.inj cert.parsed] at actual
  cases result : Arithmetic.meaning op a b with
  | none =>
    refine ⟨false,s,c,by simpa [result] using ran,?_,no.1,size,h.restrict no.2⟩
    simp [Body.Block.execute,actual,Renderer.finish,result,Body.recovered]
  | some value =>
    refine ⟨true,_,_,by simpa [result] using ran,?_,yes.1,by simpa using size,
      Holds.restrict (h.overwrite (size ▸ room.1) (.word (n := intWord value))) yes.2⟩
    simp [Body.Block.execute,actual,Renderer.finish,result,Renderer.written,addr,Body.recover_write,Body.recovered]

end ViveProofs.ABI.Mapped.Bodies
