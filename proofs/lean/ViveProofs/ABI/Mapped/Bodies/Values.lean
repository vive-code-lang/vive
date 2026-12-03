-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Bodies.Frames

/-! One paired operation of the Reference machine and mapped C
interpreter, including field projection and short-circuit text tests. -/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference
open Vive.C.Mapped.Body (Space Datum Cells Expr Test)
variable {schema : Schema} {space : Space} {mem : Memory} {r : Row} {c : Cells} {s : Slots}

theorem dropped (current : Holds schema space mem r c s) (live : (dst,t) ∈ r) :
    runOp policy s mem (.drop dst) = .ok ⟨true,s.set! dst none,mem⟩ := by
  obtain ⟨_,_,_,have_,rep⟩ := current.get live
  cases rep <;> simp [runOp,have_,release,bind,Except.bind,pure,Except.pure]

private theorem wordOp (f : Vive.C.Mapped.Body.WordOp) (a b : UInt64) : f.eval a b = f.code.eval a b := by
  cases f <;> rfl

private theorem comparison (op : IR.Cmp) (a b : UInt64) : Vive.C.Mapped.Body.compare op a b = op.eval a b := by
  cases op <;> rfl

private theorem equal (u v : Bool) : (truth u == truth v) = (u == v) := by
  cases u <;> cases v <;> decide

private theorem different (u v : Bool) : (truth u != truth v) = (u != v) := by
  cases u <;> cases v <;> decide

theorem computes (current : Holds schema space mem r c s) (rule : Computes schema r op dst ty e) :
    ∃ x y, e.eval space c = some x ∧ runOp policy s mem op = .ok ⟨true,s.set! dst (some y),mem⟩ ∧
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
  | binary f hx hy =>
    obtain ⟨a,x,x'⟩ := current.wordAt hx
    obtain ⟨b,y,y'⟩ := current.wordAt hy
    exact ⟨.word (f.code.eval a b),_,by simp [Expr.eval,x,y,wordOp],by simp [runOp,bind,Except.bind,pure,Except.pure,x',y',IR.Bin.eval],.word⟩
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
  simp [runOp,bind,Except.bind,pure,Except.pure,hostOp,hostResult,readByteView,left,right,l,r]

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
