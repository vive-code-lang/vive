-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer.Equality
import ViveProofs.ABI.Mapped.Bodies.Bounds
import ViveProofs.Renderer.Words.Progress
import ViveProofs.Renderer.Words.Narrow

/-! One paired operation of the Reference machine and mapped C
interpreter, including field projection and short-circuit text tests. -/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference
open Vive.C.Mapped
open Vive.C.Mapped.Body (Space Datum Cells Expr Test)
variable {schema : Schema} {space : Space} {mem : Memory} {r : Row} {c : Cells} {s : Slots}

private theorem released (ws : List UInt64) (m : Memory) :
    (ws.map Value.word).foldr (fun v h => release v h) m = m := by
  induction ws with
  | nil => rfl
  | cons n ns ih => simp only [List.map_cons,List.foldr_cons,release,ih]

theorem dropped (passive : Logical.forgettable t) (current : Holds schema space mem r c s) (live : (dst,t) ∈ r) :
    runOp policy s mem (.drop dst) = .ok ⟨true,s.set! dst none,mem⟩ := by
  obtain ⟨_,_,_,have_,rep⟩ := current.get live
  cases rep <;> first | contradiction | simp [runOp,have_,release,released,bind,Except.bind,pure,Except.pure]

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

private theorem comparison (op : IR.Cmp) (a b : UInt64) : Vive.C.Mapped.Body.compare op a b = op.eval a b := by
  cases op <;> rfl

private theorem equal (u v : Bool) : (truth u == truth v) = (u == v) := by
  cases u <;> cases v <;> decide

private theorem different (u v : Bool) : (truth u != truth v) = (u != v) := by
  cases u <;> cases v <;> decide

private theorem masked (x k : UInt64) (small : k.toNat < 2^32) :
    (x.toUInt32 &&& k.toUInt32).toUInt64 = x &&& k := by
  have cap := Renderer.Words.LowBits.bounded_mask (a := x) (.inr small)
  rw [←UInt64.toUInt32_and]
  exact UInt64.toNat_inj.mp (by rw [UInt32.toNat_toUInt64,UInt64.toNat_toUInt32,Nat.mod_eq_of_lt cap])

theorem computes {w : Context} (path : Path w policy pc s) (current : Holds schema space mem r c s)
    (rule : Computes w pc schema r op dst ty e) :
    ∃ x y, e.eval space c w.worker.vars = some x ∧ runOp policy s mem op = .ok ⟨true,s.set! dst (some y),mem⟩ ∧
      Rep schema space mem ty (some x) (some y) := by
  cases rule with
  | set arg =>
    obtain ⟨n,phys,ref⟩ := current.word arg
    exact ⟨_,_,phys,by simp [runOp,bind,Except.bind,pure,Except.pure,ref],.word⟩
  | copy arg =>
    obtain ⟨x,y,phys,ref,rep⟩ := current.get arg
    exact ⟨x,y,phys,by simp [runOp,bind,Except.bind,pure,Except.pure,scalarResult,ref],rep⟩
  | flag arg =>
    obtain ⟨_,_,phys,ref,rep⟩ := current.get arg
    cases rep with
    | @flag b =>
      exact ⟨.word (truth b),_,by simp [Expr.eval,phys,truth],by simp [runOp,bind,Except.bind,pure,Except.pure,scalarResult,readArg,ref],.word⟩
  | @literal d b =>
    exact ⟨.flag b,.word (truth b),rfl,by simp [runOp,scalarResult,truth,bind,Except.bind,pure,Except.pure],.flag⟩
  | different hx hy =>
    obtain ⟨a,x,x'⟩ := current.boolean hx
    obtain ⟨b,y,y'⟩ := current.boolean hy
    refine ⟨.flag (a != b),.word (truth (a != b)),by simp [Expr.eval,x,y],?_,.flag⟩
    simp only [runOp,scalarResult,x',y',bind,Except.bind,pure,Except.pure,different]
    rfl
  | @mask32 i d k arg small =>
    obtain ⟨_,_,phys,ref,rep⟩ := current.get arg
    cases rep with
    | lowWord x =>
      refine ⟨.word (x &&& k),.word (x &&& k),?_,?_,.word⟩
      · simp only [Expr.eval,Body.word,Body.value,phys,bind,Option.bind,pure,UInt32.toUInt32_toUInt64,masked x k small]
      · simp [runOp,readArg,bind,Except.bind,pure,Except.pure,ref,IR.Bin.eval]
  | numeric f reads target | truncate f reads target =>
    have available : Renderer.Words.Readable s f := fun x h => by
      obtain ⟨k,_,source⟩ := current.word (reads x h)
      exact ⟨k,source⟩
    have args : Renderer.Words.OperandValues (homes w.worker.vars) (Body.values w.worker.vars c) s f :=
      fun x h {_ _} => operand current (reads x h)
    obtain ⟨k,read⟩ := Renderer.Words.formula_reads_of available
    obtain ⟨_,seen⟩ := path.visit
    obtain ⟨ty,got⟩ := Renderer.Words.Narrow.rendered_of (fun plan => plan.upper_on_visit seen) args
      (fun a h _ _ use slot => ⟨_,args a h use slot⟩) target read
    unfold Renderer.Eval at got
    first
    | exact ⟨.word k,.word k,by simp [Expr.eval,got,Renderer.intWord_nat],Renderer.Words.formula_run read,.word⟩
    | exact ⟨.word k.toUInt32.toUInt64,.word k,by simp [Expr.eval,got,Renderer.intWord_nat],Renderer.Words.formula_run read,.lowWord k⟩
  | length arg ext =>
    obtain ⟨n,load,len⟩ := current.extent arg ext
    obtain ⟨v,cell,sz⟩ := Option.bind_eq_some.mp load
    exact ⟨.word n,_,by simp [Expr.eval,cell,sz],by simp [runOp,bind,Except.bind,pure,Except.pure,len],.word⟩
  | field arg f =>
    obtain ⟨_,_,phys,ref,rep⟩ := current.get arg
    cases rep with
    | object _ members contents =>
      obtain ⟨x,read⟩ := members _ _ f
      have paired := contents _ _ _ f read
      obtain ⟨_,y,_,val⟩ := paired.present
      rw [val] at paired
      exact ⟨x,y,by simp [Expr.eval,phys,read.exact],
        by simp [runOp,bind,Except.bind,pure,Except.pure,hostOp,hostResult,ref,val,Vive.HostView.Operation.destination],paired⟩

private theorem textResult (left : liveAt s i = .ok (.byteView x)) (right : liveAt s j = .ok (.byteView y))
    (xs : bytes mem x = some a) (ys : bytes mem y = some b) :
    runOp policy s mem (.host (.textEq i j)) = .ok ⟨a == b,s,mem⟩ := by
  obtain ⟨_,l,rfl⟩ := Option.map_eq_some'.mp xs
  obtain ⟨_,r,rfl⟩ := Option.map_eq_some'.mp ys
  simp [runOp,bind,Except.bind,pure,Except.pure,hostOp,hostResult,IndexedBuffer.equalBytes_eq,readByteView,left,right,l,r]

theorem decides (current : Holds schema space mem r c s) (rule : Decides r op test) :
    ∃ flag, test.eval space c = some flag ∧ runOp policy s mem op = .ok ⟨flag,s,mem⟩ := by
  cases rule with
  | @cmp a _ op hx hy =>
    obtain ⟨x,u,u'⟩ := current.wordAt hx
    obtain ⟨y,v,v'⟩ := current.wordAt hy
    exact ⟨op.eval x y,by simp [Test.eval,u,v,comparison],by simp [runOp,bind,Except.bind,pure,Except.pure,u',v']⟩
  | flagEq hx hy =>
    obtain ⟨a,x,x'⟩ := current.boolean hx
    obtain ⟨b,y,y'⟩ := current.boolean hy
    exact ⟨a == b,by simp [Test.eval,x,y],by simp [runOp,x',y',equal,bind,Except.bind,pure,Except.pure]⟩
  | text hx hy =>
    obtain ⟨_,_,phys,ref,rep⟩ := current.get hx
    obtain ⟨_,_,phys',ref',rep'⟩ := current.get hy
    cases rep with
    | text _ _ lx vx =>
      cases rep' with
      | text _ _ ly vy =>
        exact ⟨_,by simp [Test.eval,phys,phys',Space.compared vx vy],textResult ref ref' lx ly⟩

end ViveProofs.ABI.Mapped.Bodies
