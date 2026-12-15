-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Calls
import Vive.C.Scalar.Invocation

/-!
# Calls with pointers to private scalar temporaries

A plain value or pointer argument uses the ordinary scalar passing
rule. The shared argument reader recognizes an address of a scalar
compound literal initialized from the caller's variable. The receiving
formal must be a pointer to that type. Its fresh cell is initialized by value
and remains private to that call. Only the direct pointer arguments
belong to the saved referent map, so a child's writes to a temporary
cannot alter the source object.
-/

namespace Vive.C.Floating

open Scalar (Variable Address Store CType)

structure WorkerCall extends Scalar.Invocation where
  copies : List (Nat × CType)
  deriving DecidableEq, Repr

namespace Parser

private def argument (ts : Scalar.Tokens) : Option ((Scalar.Actual × Option CType) × Scalar.Tokens) := do
  if let some (ty,p,tail) := Scalar.Parser.scalarTemporary ts then return ((⟨p,false⟩,some ty),tail)
  let (v,tail) ← Scalar.Parser.actual ts
  return ((v,none),tail)

def invocation (ts : Scalar.Tokens) : Option (WorkerCall × Scalar.Tokens) := do
  let (s,rest) ← Scalar.Parser.invocationWith argument ts
  let copies := s.args.zipIdx.filterMap fun (a,j) => a.2.map (j,·)
  return (⟨⟨s.symbol,s.args.map Prod.fst,s.yes,s.no⟩,copies⟩,rest)

end Parser

namespace WorkerCall
variable (c : WorkerCall)

abbrev usable (j : Nat) (v : Variable) := ∀ ty ∈ (c.copies.lookup j).toList, v.ty = ty ∧ v.pointer = true

def borrowed (j : Nat) (v : Variable) := v.pointer && (c.copies.lookup j).isNone

def transferred (params : List Variable) (addr : Address) (store : Store) : Store := fun i => do
  let v ← params[i]?
  guard (decide (c.usable i v))
  let x ← c.args[i]?
  x.pass {v with pointer := c.borrowed i v} addr store

abbrev supply : Scalar.ArgumentReader := fun _ => c.transferred

abbrev accepts (params : List Variable) (addr : Address) (store : Store) :=
  c.toInvocation.accepts params addr store c.supply

abbrev enter (params : List Variable) (fresh : Store) (addr : Address) (store : Store) :=
  c.toInvocation.enter params fresh addr store c.supply

theorem direct (params : List Variable) (addr : Address) (store : Store) (plain : c.copies = []) :
    c.transferred params addr store = c.toInvocation.transferred params addr store := by
  funext i
  simp [transferred,Scalar.Invocation.transferred,plain,usable,borrowed,guard]
  cases params[i]? <;> cases c.args[i]? <;> rfl

end WorkerCall

end Vive.C.Floating
