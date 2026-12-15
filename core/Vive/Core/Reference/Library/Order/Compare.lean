-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Order.Slots

/-! Each selected predicate is uniform on one path. Bound tests
    read the status of the argument before its first failed guard.
    The order predicates use the mathematical values of the words. -/
namespace Vive.Core.Reference.Library.Order

open Adapter
variable {q : Operation} {d : Domain} {k : Case q d}

private theorem low (x : Input k) (use : q.uses i) (h : seen i k.val = some s) :
    IR.Cmp.le.eval d.minimum.toUInt64 ((env k x).scalar (rank d i)) = decide (s ≠ .low) := by
  rw [keyOf]
  simp only [IR.Cmp.eval,d.lo_test,d.above,testOf (path k x) use h]
private theorem high (x : Input k) (use : q.uses i) (h : seen i k.val = some s) :
    IR.Cmp.le.eval ((env k x).scalar (rank d i)) d.maximum.toUInt64 = decide (s ≠ .high) := by
  rw [keyOf]
  simp only [IR.Cmp.eval,d.hi_test,d.below,testOf (path k x) use h]

private def bounds (k : Case q d) (op : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (env k) op a b) := match op,a,b with
  | .le,.lit w,.ref m =>
    let i := m.arg
    match h : seen i k.val with
    | some u =>
      if p : q.uses i ∧ w = d.minimum.toUInt64 ∧ m = rank d i then
        some ⟨decide (u ≠ .low),fun x => by
          change IR.Cmp.le.eval w ((env k x).scalar m) = _
          rw [p.2.1,p.2.2]; exact low x p.1 h⟩ else none
    | none => none
  | .le,.ref m,.lit w =>
    let i := m.arg
    match h : seen i k.val with
    | some u =>
      if p : q.uses i ∧ w = d.maximum.toUInt64 ∧ m = rank d i then
        some ⟨decide (u ≠ .high),fun x => by
          change IR.Cmp.le.eval ((env k x).scalar m) w = _
          rw [p.2.1,p.2.2]; exact high x p.1 h⟩ else none
    | none => none
  | _,_,_ => none

private structure Trial where
  op : IR.Cmp
  a : Mark
  b : Mark
private def firstTest (q : Operation) (d : Domain) : Trial := match q with
  | .min false | .max true | .less => ⟨.lt,rank d .x,rank d .y⟩
  | .min true | .max false => ⟨.lt,rank d .y,rank d .x⟩
  | .same => ⟨.eq,.raw .x,.raw .y⟩
  | .within => ⟨.le,rank d .y,rank d .x⟩
private def lastTest (d : Domain) : Trial := ⟨.le,rank d .x,rank d .z⟩
private def Trial.eval (t : Trial) (x : Input k) := t.op.eval ((env k x).scalar t.a) ((env k x).scalar t.b)
private theorem lt_ (x : Input k) (i j) :
    IR.Cmp.lt.eval ((env k x).scalar (rank d i)) ((env k x).scalar (rank d j)) =
    decide (d.read (x.val.arg i) < d.read (x.val.arg j)) := by
  rw [keyOf,keyOf]
  simp only [IR.Cmp.eval,Domain.read,Domain.rank,lower]
private theorem le_ (x : Input k) (i j) :
    IR.Cmp.le.eval ((env k x).scalar (rank d i)) ((env k x).scalar (rank d j)) =
    decide (d.read (x.val.arg i) ≤ d.read (x.val.arg j)) := by
  rw [keyOf,keyOf]
  simp only [IR.Cmp.eval,Domain.read,Domain.rank,atMost]
private theorem eq_ (d : Domain) (x y) : IR.Cmp.eq.eval x y = decide (d.read x = d.read y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,beq_iff_eq,decide_eq_true_eq]; exact inject d.isSigned x y
private theorem tried (x : Input k) : (firstTest q d).eval x = test q d x.val := by
  cases q
  · cases ‹Bool›
    · exact lt_ x .x .y
    · exact lt_ x .y .x
  · cases ‹Bool›
    · exact lt_ x .y .x
    · exact lt_ x .x .y
  · exact eq_ d x.val.x x.val.y
  · exact lt_ x .x .y
  · exact le_ x .y .x
private theorem second (x : Input k) : (lastTest d).eval x = upper d x.val := le_ x .x .z

private def trial (k : Case q d) (t : Trial) (ok : Bool) (h : ∀ x : Input k, t.eval x = ok)
    (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (env k) op a b) :=
  if eq : op = t.op ∧ a = .ref t.a ∧ b = .ref t.b then
    some ⟨ok,fun x => by obtain ⟨rfl,rfl,rfl⟩ := eq; exact h x⟩ else none

private theorem decisions (x : Input k) (h : k.val = .pass a b) : test q d x.val = a ∧ upper d x.val = b := by
  have known := path k x
  rw [h] at known; exact known.2

private def check (k : Case q d) (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (env k) op a b) :=
  match h : k.val with
  | .pass p r =>
    trial k (firstTest q d) p (fun x => (tried x).trans (decisions x h).1) op a b <|>
      trial k (lastTest d) r (fun x => (second x).trans (decisions x h).2) op a b
  | _ => none

def compare (k : Case q d) (op : IR.Cmp) (a b : Number Mark) :=
  bounds k op a b <|> check k op a b

end Vive.Core.Reference.Library.Order
