-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Map

/-! A map preserving the three scalar operations and view lengths transports evaluated C expressions and complete runs of each labeled assignment block. Only successful tests in the symbolic algebra constrain the concrete comparison. -/
namespace Vive.C.Callback.Workers

structure Preserves (f : Map W V X Y) (a : Algebra W V) (b : Algebra X Y) : Prop where
  value : ∀ n, b.word n = f.word (a.word n)
  extent : ∀ v, b.length (f.view v) = f.word (a.length v)
  plus : ∀ x y, b.plus (f.word x) (f.word y) = f.word (a.plus x y)
  times : ∀ x y, b.times (f.word x) (f.word y) = f.word (a.times x y)
  cmp : ∀ p x y ok, a.test p x y = some ok → b.test p (f.word x) (f.word y) = some ok

namespace Preserves
variable {f : Map W V X Y} {a : Algebra W V} {b : Algebra X Y} (h : Preserves f a b)
include h

theorem val (t : Term) : t.eval b (f.store s) = (t.eval a s).map f.word := by
  induction t with
  | word n => simp [Term.eval,h.value]
  | cell i => simp [Term.eval,f.deref]
  | length i =>
    rw [Term.eval,Term.eval,show (f.store s i).bytes? = (s i).bytes?.map f.view from f.bytes_read _]
    cases (s i).bytes? <;> simp [h.extent]
  | plus x y p q | times x y p q =>
    rw [Term.eval,Term.eval,p,q]
    cases x.eval a s <;> cases y.eval a s <;> simp [h.plus,h.times]

theorem compare (run_ : branch a s p x y = some tag) : branch b (f.store s) p x y = some tag := by
  unfold branch at *
  obtain ⟨v,hx,h'⟩ := Option.bind_eq_some.mp run_
  obtain ⟨w,hy,end_⟩ := Option.bind_eq_some.mp h'
  simp [h.val,hx,hy,h.cmp _ _ _ _ end_]

theorem writes (xs : List Assignment) : assign b (f.store s) xs = (assign a s xs).map f.store := by
  induction xs generalizing s with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨i,t⟩ := pair
    simp only [assign,h.val]
    cases t.eval a s with
    | none => rfl
    | some v =>
      change assign b (put (f.store s) i (f.cell (.word v))) rest = _
      rw [f.set,ih]
      rfl

theorem extraction (run_ : extract a s i tag dst yes no = some (l,r)) :
    extract b (f.store s) i tag dst yes no = some (l,f.store r) := by
  obtain ⟨v,test,next_⟩ := Option.bind_eq_some.mp run_
  simp only [extract,h.compare test]
  cases v
  · obtain ⟨_,ok,got⟩ := Option.bind_eq_some.mp next_
    cases got; simp [ok]
  · obtain ⟨_,ok,got⟩ := Option.bind_eq_some.mp next_
    cases got; simp [h.writes,ok]

end Preserves

end Vive.C.Callback.Workers
