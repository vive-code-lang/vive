-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Affine
import ViveProofs.Renderer.Motion.Linear

/-! Both the shifted and multiplied forms are interpreted as
    C expressions. Equal coefficients yield the same word for
    every value of the base, including all modular overflows. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Vive.Core.Native.ScalarC.Workers (wordBinary)
open Words (number)
variable {a : Address} {s : Store} {v : UInt64} {q : Form} {e : Expr}

abbrev readForm (q : Form) (v : UInt64) := q.eval fun _ => v

private theorem combine (op : Vive.Core.Loops.Linear.binary f l r = some q)
    (left : x.eval env = some (number (readForm l v))) (right : y.eval env = some (number (readForm r v))) :
    (wordBinary f x y).eval env = some (number (readForm q v)) := by
  have calc_ : readForm q v = f.eval (readForm l v) (readForm r v) := Vive.Core.Loops.Linear.binary_eval op _
  rw [calc_]
  cases f <;> try contradiction
  case add => exact (eval_binary .add left right).trans (Words.add _ _)
  case sub => exact (eval_binary .sub left right).trans (Words.sub _ _)
  case mul => exact (eval_binary .mul left right).trans (Words.mul _ _)
  case shl => exact (eval_binary .shl left (Words.eval_masked right)).trans (Words.shl _ _)

theorem affine (facts : Facts n a s) (form : Affine p n e q) (base : s (a p) = some (cell v)) :
    e.eval (get a s) = some (number (readForm q v)) := by
  induction form with
  | atom => simpa [readForm,Vive.Core.Loops.Linear.eval,atom] using load (ops := .specified) base
  | fixed n => simpa [readForm,Vive.Core.Loops.Linear.eval,fixed] using constant (env := get a s) n
  | saved hit _ ih =>
    obtain ⟨_,stored,val⟩ := (facts.saved _ hit).value
    exact (load stored).trans (val.symm.trans ih)
  | copied hit _ ih =>
    obtain ⟨_,stored,val⟩ := (facts.saved _ hit).value
    exact (val.trans (load stored).symm).trans ih
  | binary _ _ _ op l r => exact combine op l r

theorem coefficients (q : Form) (v : UInt64) : readForm q v = slope q * v + q.offset := by
  cases h : q.atom <;> simp [readForm,Vive.Core.Loops.Linear.eval,h,slope]

theorem equivalent (facts : Facts n a s) (eq : Equivalent n m e) (stored : Stored a s m) : e.eval (get a s) = m.expr.eval (get a s) := by
  cases eq with
  | linear f form same =>
    obtain ⟨x,base,_⟩ := (equation f).mp stored
    change _ = f.expr.eval (get a s)
    rw [affine facts form base,coefficient f x base,coefficients,same.1,same.2]
    rfl

end ViveProofs.Renderer.Motion
