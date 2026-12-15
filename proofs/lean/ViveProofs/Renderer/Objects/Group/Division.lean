-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Division
import Vive.Core.Native.ObjectC.Machine.Change
import ViveProofs.Renderer.Objects.Argument
import ViveProofs.Renderer.Words.Division

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native
open ObjectC.Machine (Scope Match Cells Change)
open ObjectC.Group (Assignable Divides)
open C.Objects.Machine (address project unpack fragment restore)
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

private theorem room (h : Assignable ctx i v) :
    Room (address ctx.vars) (project ctx.vars c) v := by
  intro w eq
  subst v
  obtain ⟨home,shape⟩ := Scope.access h.1
  exact ⟨h.2.1,writable shape h.2.2 home⟩

private theorem saved (st : Match ctx base m s (restore c store)) (h : Assignable ctx i v) (x : UInt64) :
    let out := restore c (Words.Division.save store (address ctx.vars) v x)
    Match ctx base m (s.set! i (some (.word x))) out ∧ Change (restore c store) (some i) none out := by
  cases v with
  | none =>
    refine ⟨⟨by simp [st.width],st.size,st.fits,?_⟩,.same⟩
    intro j item inside hit
    exact st.has inside (by simpa [Nat.ne_of_gt (Nat.lt_of_lt_of_le inside h)] using hit)
  | some v =>
    simp only [Words.Division.save,Workers.writeVar,position (Scope.access h.1).1,
      C.Objects.Machine.inserted,ObjectC.Machine.word_cast]
    exact ⟨st.assigned h.1 x,.set trivial⟩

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
    (Words.Division.limits bound width rx ry) (room quot) (room rem)
    (Words.Division.compatible ry) (operand st left rx) (operand st right ry)
  by_cases zero : y = 0
  · simp [runOp,rx,ry,zero,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    refine ⟨_,rfl,?_,st,_,.same,.same⟩
    simp [fragment,did,Words.Division.effect,zero,C.Objects.Machine.restored]
  · simp [runOp,rx,ry,zero,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    have start : Match ctx base m s (restore c (project ctx.vars c)) := by simpa [C.Objects.Machine.restored]
    obtain ⟨first,change⟩ := saved start quot (x/y)
    obtain ⟨last,second⟩ := saved first rem (x%y)
    rw [C.Objects.Machine.restored] at change
    refine ⟨_,rfl,?_,last,_,change,second⟩
    simp [fragment,did,Words.Division.effect,Words.Division.dest,zero]

end ViveProofs.Renderer.Objects.Group
