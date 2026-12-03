-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Tiling.Run
import ViveProofs.Renderer.Views.Counted.State
import ViveProofs.Renderer.Words.Snapshots

/-! The scoped column count is read from the incoming limit. The
    actual guard checks the initial column and the byte extent before
    starting a strip. Its false branch enters the ordinary body. -/
namespace ViveProofs.Renderer.Views.Tile
open Vive C.Views C.Views.Tiling Workers
open C.Views.Counted (operand constant)
variable {t : Strip} {x n size : UInt64} {get : C.Scalar.Lookup} {w : C.Views.Worker}

private theorem word (k : UInt64) : WordVal get (constant k) k := eval_literal (word_range k)

private theorem imported (neq : p ≠ C.Scalar.Place.name "aff_columns") (held : WordVal get (operand p) x) :
    WordVal (bindColumns get n) (operand p) x := by
  simpa [WordVal,Eval,operand,C.Scalar.Expr.eval,bindColumns,neq] using held

def Extents (get : C.Scalar.Lookup) (ls : List Limit) :=
  ∀ l ∈ ls, ∃ n, WordVal get (extent l.view) n

private theorem checks (idx : WordVal get (operand index) x) (bound : WordVal get columns n)
    (sizes : Extents get ls) (nz : ∀ l ∈ ls, l.stride ≠ 0) :
    ∃ b, Renderer.Test get (expected index ls) b ∧ (b = true → x = 0) := by
  induction ls with
  | nil =>
    have zero := (asWord idx).equal (asWord (word 0))
    have full := (eval_binary .gt bound (word 0)).trans (Words.gt n 0)
    exact ⟨_,eval_and zero full,fun h => beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1⟩
  | cons l ls ih =>
    obtain ⟨b,prior,ok⟩ := ih (fun _ h => sizes _ (.tail _ h)) (fun _ h => nz _ (.tail _ h))
    obtain ⟨size,view⟩ := sizes l (.head _)
    have enough := (eval_binary .ge view (word l.size)).trans (Words.ge size l.size)
    have at_ := (eval_binary .sub bound (word 1)).trans (Words.sub n 1)
    have last := (eval_binary .sub view (word l.size)).trans (Words.sub size l.size)
    have room := (eval_binary .div last (word l.stride)).trans (Words.Division.quotient (nz l (.head _)))
    have combined := eval_and (eval_and prior enough) ((asWord at_).le (asWord room))
    exact ⟨_,combined,fun h => ok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1⟩

theorem guard (match_ : t.shape vars) (lhs : WordVal get (operand t.loop.index) x) (av : Extents get t.limits) :
    ∃ b, C.Views.test (bindColumns get n) t.guard_ = some b ∧ (b = true → x = 0) := by
  have idx := imported (n:=n) match_.2.1 lhs
  have views : Extents (bindColumns get n) t.limits := by
    intro l mem
    obtain ⟨size,len⟩ := av l mem
    exact ⟨size,imported (by simp) len⟩
  have bound : WordVal (bindColumns get n) columns n := rfl
  obtain ⟨b,h,ok⟩ := checks idx bound views match_.2.2.2.2.1
  rw [match_.1]
  exact ⟨b,condition h,ok⟩

theorem opening (match_ : t.shape w.vars) (shape : t.loop.shape w i j)
    (left : readWord slots i = some x) (right : readWord slots j = some n) (len : Extents (lookup w.vars slots) t.limits) :
    t.open? (lookup w.vars slots) = some none ∨ ∃ c, t.open? (lookup w.vars slots) = some (some c) ∧
      CountedLoop.Tracked c w ⟨t.loop.head,slots,heap⟩ := by
  have pos := cell shape.1.1 left
  have col : value (lookup w.vars slots) (operand t.loop.limit) = some n := integer (cell shape.1.2.1 right)
  obtain ⟨go,pass,start⟩ := guard (n:=n) match_ pos len
  cases go
  · left
    simp [Strip.open?,col,pass]
  · have start := start rfl
    subst x
    right
    refine ⟨_,by simp only [Strip.open?,col,pass,Option.bind_eq_bind,Option.some_bind,↓reduceIte]; rfl,
      i,j,0,n,shape,shape.2.1,Nat.zero_le _,fun h => (h rfl).elim,?_,?_,?_,right,?_⟩
    · simp
    · simp
    · simpa [CountedLoop.borrowed,shape.2.2.1] using left
    · exact ⟨rfl,entering match_.2.2.1 (Nat.zero_le _)⟩


end ViveProofs.Renderer.Views.Tile
