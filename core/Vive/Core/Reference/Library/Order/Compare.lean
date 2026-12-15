-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Order.Slots

/-! Each selected predicate is uniform on one path. Bound tests
    read the status of the argument before its first failed guard.
    The order predicates use the mathematical values of the words. -/
namespace Vive.Core.Reference.Library.Order

open Adapter
variable {q : Operation} {d : Domain} {k : Case q d}

private def status? (k : Case q d) (m : Mark) :
    Option {s : Status // ∀ x : Input k, (env k x).scalar m = d.rank (x.request.arg m.arg) ∧
      d.status (x.request.arg m.arg) = s} :=
  if h : q.uses m.arg ∧ m = rank d m.arg then
    match e : seen m.arg k.val with
    | some s => some ⟨s,fun x => ⟨(congrArg (env k x).scalar h.2).trans (keyOf k x _),testOf x h.1 e⟩⟩
    | none => none
  else none

private def bounds (k : Case q d) (op : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (env k) op a b) := match op,a,b with
  | .le,.lit w,.ref m => do
    if eq : w = d.minimum.toUInt64 then
      let ⟨s,known⟩ ← status? k m
      return ⟨decide (s ≠ .low),fun x => by
        simp only [Env.number,IR.Cmp.eval,eq,(known x).1,(d.bounds _).1,(known x).2]⟩
    none
  | .le,.ref m,.lit w => do
    if eq : w = d.maximum.toUInt64 then
      let ⟨s,known⟩ ← status? k m
      return ⟨decide (s ≠ .high),fun x => by
        simp only [Env.number,IR.Cmp.eval,eq,(known x).1,(d.bounds _).2,(known x).2]⟩
    none
  | _,_,_ => none

def operand (f : IR.Cmp) (d : Domain) (i : ArgName) : Mark :=
  if f = .eq then .raw i else rank d i

theorem evaluates (x : Input k) (f : IR.Cmp) (i j : ArgName) :
    f.eval ((env k x).scalar (operand f d i)) ((env k x).scalar (operand f d j)) =
      (Trial.mk f i j).value d x.request := by
  have raw (a : ArgName) : (env k x).scalar (.raw a) = x.request.arg a := rfl
  cases f <;> apply Bool.eq_iff_iff.mpr <;>
    simp [operand,raw,keyOf,IR.Cmp.eval,Trial.value,Domain.read,Domain.rank,lower,atMost,←inject d.isSigned]

private def trial (k : Case q d) (t : Trial) (ok : Bool) (h : ∀ x : Input k, t.value d x.request = ok)
    (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (env k) op a b) :=
  if eq : op = t.op ∧ a = .ref (operand t.op d t.a) ∧ b = .ref (operand t.op d t.b) then
    some ⟨ok,fun x => by obtain ⟨rfl,rfl,rfl⟩ := eq; exact (evaluates x ..).trans (h x)⟩ else none

private theorem decisions (x : Input k) (h : k.val = .pass a b) : test q d x.request = a ∧ upper q d x.request = b := by
  have known := path k x
  rw [h] at known; exact known.2

private def check (k : Case q d) (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (env k) op a b) :=
  match h : k.val with
  | .pass p r =>
    trial k (first q) p (fun x => (decisions x h).1) op a b <|>
      if use : q = .within then
        trial k last r (fun x => by simpa only [upper,if_pos use] using (decisions x h).2) op a b
      else none
  | _ => none

def compare (k : Case q d) (op : IR.Cmp) (a b : Number Mark) :=
  bounds k op a b <|> check k op a b

end Vive.Core.Reference.Library.Order
