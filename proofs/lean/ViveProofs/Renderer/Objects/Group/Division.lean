-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Division
import Vive.Core.Native.ObjectC.Machine.Change
import ViveProofs.Renderer.Objects.Argument
import ViveProofs.Renderer.Words.Division

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native
open ObjectC.Machine (Scope Match Cells Change)
open ObjectC.Group (Assignable Divides)
open C.Objects.Machine (address project unpack fragment)
open C.Scalar (CType Expr)
open Words.Division (Room Outer)
variable {ctx : Scope} {x y : UInt64} {m : Memory} {c : Cells} {s : Slots}

private theorem operand (st : Match ctx base m s c) (src : ctx.words.arg a = some expr)
    (h : readArg s a = .ok x) : Outer (address ctx.vars) (project ctx.vars c) expr x := by
  intro temps
  cases a with
  | lit n =>
    cases src
    cases h
    exact eval_literal (word_range x)
  | reg i =>
    obtain ⟨v,read,got⟩ := Result.bind_ok h
    cases v <;> cases got
    obtain ⟨p,site,actual⟩ := Option.bind_eq_some.mp src
    cases actual
    obtain ⟨home,shape⟩ := Scope.access site
    obtain ⟨u,found,has⟩ := st.live (Scope.bound home) read
    rw [shape.1] at has
    cases has with
    | number item norm =>
      cases item
      obtain ⟨v,_,shared⟩ := projected (c:=c) shape home
      change (Expr.load (.outer p)).eval _ = _
      rw [Expr.eval]
      simp only [C.Scalar.State.lookup,position home,shared,found,Option.join]
      change (do return C.Scalar.Number.mk .u64 (← unpack .u64 (some (.number x)))) = _
      simp [unpack,Workers.word_cast,ObjectC.Machine.word_cast]

private theorem room (v : C.Scalar.Variable) (h : Assignable ctx i v) :
    Room (address ctx.vars) (project ctx.vars c) (some v) := by
  intro w eq
  cases eq
  obtain ⟨home,shape⟩ := Scope.access h.1
  exact ⟨h.2.1,writable shape h.2.2 home⟩

private theorem restorePair (u : Assignable ctx q d) (v : Assignable ctx r j) :
    C.Objects.Machine.restore c (Words.Division.dest (address ctx.vars) (project ctx.vars c) (some d) (some j) x y) =
      (c.set! q (some (.number (x/y)))).set! r (some (.number (x%y))) := by
  simp only [Words.Division.dest,Words.Division.save,Workers.writeVar,position (Scope.access u.1).1,
    position (Scope.access v.1).1,C.Objects.Machine.inserted,C.Objects.Machine.restored,ObjectC.Machine.word_cast]

theorem division {words : ScalarC.Workers.Bounds proc} (bound : Words.Narrow.Bounded words.get pc s)
    (st : Match ctx base m s c) (form : Divides words pc ctx q r a b yes no code)
    (ran : runOp policy s m (.divmod q r a b) = .ok out) :
    ∃ vals, out.mem = m ∧
      fragment ctx.vars c m.regions code = some (.running ⟨C.label (if out.ok then yes else no),vals,m.regions⟩) ∧
      Match ctx base m out.slots vals ∧ ∃ mid,Change c (some q) none mid ∧ Change mid (some r) none vals := by
  obtain ⟨l,h,d,j,left,right,quot,rem,width,eq⟩ := form
  generalize ScalarC.Workers.Division.small code = narrow at width eq
  cases eq
  obtain ⟨x,rx,remaining⟩ := Result.bind_ok ran
  obtain ⟨y,ry,_⟩ := Result.bind_ok remaining
  have did := Words.Division.worker_eval_of (ok:=C.label yes) (fail:=C.label no)
    (Words.Division.limits bound width rx ry) (room _ quot) (room _ rem)
    (Words.Division.compatible ry) (operand st left rx) (operand st right ry)
  by_cases zero : y = 0
  · simp [runOp,rx,ry,zero,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    refine ⟨_,rfl,?_,st,_,.same,.same⟩
    simp [fragment,did,Words.Division.effect,zero,C.Objects.Machine.restored]
  · simp [runOp,rx,ry,zero,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    have kept := (st.assigned quot.1 (x/y)).assigned rem.1 (x%y)
    refine ⟨_,rfl,?_,kept,_,.set (v:=.number (x/y)) trivial,.set (v:=.number (x%y)) trivial⟩
    simp [fragment,did,Words.Division.effect,zero,restorePair quot rem]

end ViveProofs.Renderer.Objects.Group
