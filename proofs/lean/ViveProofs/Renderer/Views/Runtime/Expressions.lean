-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Runtime.Expected
import ViveProofs.Renderer.Words.Algebra

/-! Evaluate the parsed helpers using the shared typed C scalar
    expression semantics, including short-circuit evaluation. -/
namespace ViveProofs.Renderer.Views.Runtime
open Vive.C.Scalar
open Vive.C.Views.Runtime
open Expected
open Renderer.Workers (word_cast)

abbrev WordAt (h : Helpers) (ctx : Bindings) (e : Expr) (x : UInt64) :=
  e.eval (lookup ctx) h = some (number x)

def TestAt (h : Helpers) (ctx : Bindings) (e : Expr) (b : Bool) :=
  ∃ n, e.eval (lookup ctx) h = some n ∧ (n.val != 0) = b

variable {h : Helpers} {ctx : Bindings} {e f : Expr} {x y : UInt64} {a b : Bool}

private theorem flag (b : Bool) : ((truth b).val != 0) = b := by cases b <;> rfl

private theorem nonzero (x : UInt64) : ((number x).val != 0) = (x != 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [number,←UInt64.toNat_inj]; omega

theorem WordAt.flag (hx : WordAt h ctx e x) : TestAt h ctx e (x != 0) := ⟨_,hx,nonzero x⟩

theorem TestAt.flag (v : e.eval (lookup ctx) h = some (truth b)) : TestAt h ctx e b := ⟨_,v,Runtime.flag b⟩

theorem WordAt.isZero (hx : WordAt h ctx e x) : TestAt h ctx (isZero e) (x == 0) := by
  apply TestAt.flag
  rw [Expected.isZero,Expr.eval,hx]
  have eq : ((number x).val == 0) = (x == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [number,←UInt64.toNat_inj]; omega
  change some (truth ((number x).val == 0)) = _
  rw [eq]

theorem TestAt.both (l : TestAt h ctx e a) (r : TestAt h ctx f b) : TestAt h ctx (.andAlso e f) (a && b) := by
  obtain ⟨u,left,rfl⟩ := l
  obtain ⟨v,right,rfl⟩ := r
  apply TestAt.flag
  rw [Expr.eval,left,right]
  simp only [bind,Option.bind,bne]
  cases (u.val == 0) <;> rfl

theorem TestAt.either (l : TestAt h ctx e a) (r : TestAt h ctx f b) : TestAt h ctx (.orElse e f) (a || b) := by
  obtain ⟨u,left,rfl⟩ := l
  obtain ⟨v,right,rfl⟩ := r
  apply TestAt.flag
  rw [Expr.eval,left,right]
  simp only [bind,Option.bind,bne]
  cases (u.val == 0) <;> rfl

theorem WordAt.cast (hx : WordAt h ctx e x) : WordAt h ctx (.cast .u64 e) x := by
  unfold WordAt
  rw [Expr.eval,hx]
  simp [converted,number,word_cast]

theorem WordAt.subOne (hx : WordAt h ctx e x) : WordAt h ctx (dec e) (x-1) := by
  unfold WordAt dec
  rw [Expr.eval,hx]
  exact Words.sub x 1

private theorem binary_ {result : Number} (hx : WordAt h ctx e x) (hy : WordAt h ctx f y)
    (out : binary op (number x) (number y) = some result) :
    Expr.eval (lookup ctx) (.binary op e f) h = some result := by
  rw [Expr.eval,hx,hy]
  exact out

theorem WordAt.add (hx : WordAt h ctx e x) (hy : WordAt h ctx f y) : WordAt h ctx (.binary .add e f) (x+y) :=
  binary_ hx hy (Words.add x y)
theorem WordAt.sub (hx : WordAt h ctx e x) (hy : WordAt h ctx f y) : WordAt h ctx (.binary .sub e f) (x-y) :=
  binary_ hx hy (Words.sub x y)
theorem WordAt.band (hx : WordAt h ctx e x) (hy : WordAt h ctx f y) : WordAt h ctx (.binary .band e f) (x &&& y) :=
  binary_ hx hy (Words.band x y)
theorem WordAt.bor (hx : WordAt h ctx e x) (hy : WordAt h ctx f y) : WordAt h ctx (.binary .bor e f) (x ||| y) :=
  binary_ hx hy (Words.bor x y)

theorem WordAt.eq (hx : WordAt h ctx e x) (hy : WordAt h ctx f y) : TestAt h ctx (.binary .eq e f) (x == y) := by
  apply TestAt.flag
  apply binary_ hx hy
  change some (truth (CType.u64.convert x.toNat == CType.u64.convert y.toNat)) = _
  rw [word_cast,word_cast]
  have eq : ((x.toNat : Int) == (y.toNat : Int)) = (x == y) := by
    apply Bool.eq_iff_iff.mpr
    simp [←UInt64.toNat_inj]; omega
  rw [eq]

theorem WordAt.le (hx : WordAt h ctx e x) (hy : WordAt h ctx f y) : TestAt h ctx (.binary .le e f) (decide (x ≤ y)) := by
  apply TestAt.flag
  apply binary_ hx hy
  change some (truth (CType.u64.convert x.toNat ≤ CType.u64.convert y.toNat)) = _
  rw [word_cast,word_cast]
  simp [UInt64.le_iff_toNat_le]

theorem WordAt.lt (hx : WordAt h ctx e x) (hy : WordAt h ctx f y) : TestAt h ctx (.binary .lt e f) (decide (x < y)) := by
  apply TestAt.flag
  apply binary_ hx hy
  change some (truth (CType.u64.convert x.toNat < CType.u64.convert y.toNat)) = _
  rw [word_cast,word_cast]
  simp [UInt64.lt_iff_toNat_lt]

theorem maximum : WordAt h ctx limit 0xffffffffffffffff := rfl
theorem TestAt.ret (test : TestAt h ctx e b) : (Body.ret e).eval h ctx = some (b,ctx) := by
  obtain ⟨v,read,rfl⟩ := test
  rw [Body.eval,read]
  rfl

theorem TestAt.branch (test : TestAt h ctx e b) :
    (Body.branch e yes no).eval h ctx = if b then yes.eval h ctx else no.eval h ctx := by
  obtain ⟨v,read,rfl⟩ := test
  rw [Body.eval,read]
  rfl

theorem WordAt.bind (read : WordAt h ctx e x) :
    (Body.bind target .word e more).eval h ctx = more.eval h ((target,number x)::ctx) := by
  rw [Body.eval,read]
  simp [Vive.C.Scalar.Header.Formal.assign,number,converted,word_cast]

theorem TestAt.bind (read : TestAt h ctx e b) :
    (Body.bind target .flag e more).eval h ctx = more.eval h ((target,truth b)::ctx) := by
  obtain ⟨v,read,rfl⟩ := read
  rw [Body.eval,read]
  rfl

end ViveProofs.Renderer.Views.Runtime
