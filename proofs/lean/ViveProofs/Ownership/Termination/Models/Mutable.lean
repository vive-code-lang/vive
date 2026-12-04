-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Catalog

/-!
# Mutations returning an updated collection

A receiver and up to two scalar arguments determine the
model request. The first public slot carries the updated
receiver under its original representation on either exit.
An optional vacant slot receives an additional payload.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.Adapter (Call Arity Implementation)

structure Receiver (α : Type) where
  cell : Cell
  request : cell.Ty → UInt64 → UInt64 → RunPolicy → Memory → α

def arguments (c : Cell) (n : Arity) (extra : Bool) : Fields :=
  let base := match n with | .zero => [c] | .one => [c,.word] | .two => [c,.word,.word]
  if extra then base ++ [.vacant] else base

def request (c : Cell) (n : Arity) (extra : Bool) (v : c.Ty) (a b : UInt64) : Slots :=
  let base := match n with
    | .zero => #[c.make v]
    | .one => #[c.make v,some (.word a)]
    | .two => #[c.make v,some (.word a),some (.word b)]
  if extra then base.push none else base

private theorem values (c : Cell) (n : Arity) (extra : Bool) (d : Data (arguments c n extra)) :
    ∃ v a b, encoded (arguments c n extra) d = request c n extra v a b := by
  cases n <;> cases extra
  case zero.false | zero.true => exact ⟨d.1,0,0,rfl⟩
  case one.false | one.true => exact ⟨d.1,d.2.1,0,rfl⟩
  case two.false | two.true => exact ⟨d.1,d.2.1,d.2.2.1,rfl⟩

def Receivable (receiver : Receiver α) (n : Arity) (extra : Bool) (spec : α → Call) :=
  ∀ v a b policy m, let raw := spec (receiver.request v a b policy m)
    raw.policy = policy ∧ raw.initial = m ∧ raw.args = request receiver.cell n extra v a b

def Retained (cell : Cell) (spec : α → Call) := ∀ r, ∃ v, Library.Prefix #[cell.make v] (spec r).out

theorem retaining {c : Cell} {spec : α → Call} (ok : Keeps l) (v : α → c.Ty)
    (same : ∀ x, (spec x).out[0]! = c.make (v x)) : Retained c (l.spec spec) := by
  intro x
  refine ⟨v x,?_⟩
  have post := ok.prefix_ (spec x)
  rw [same] at post
  exact post

def mutation (receiver : Receiver α) (n : Arity) (extra : Bool)
    (reader : (g : Checked) → (q : CheckedProc) → Option (Implementation spec g q))
    (pre : Receivable receiver n extra spec) (post : Retained receiver.cell spec) : Entry :=
  fromCatalog ⟨arguments receiver.cell n extra,fun _ => [receiver.cell]⟩ reader (by
    intro data policy m
    obtain ⟨v,a,b,same⟩ := values receiver.cell n extra data
    let r := receiver.request v a b policy m
    obtain ⟨init,mem,args⟩ := pre v a b policy m
    obtain ⟨x,shape⟩ := post r
    exact ⟨r,init,mem,args.trans same.symm,(x,()),shape⟩)

end ViveProofs.Ownership.Termination.Models
