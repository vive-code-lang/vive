import Vive.Core.Check.CallTyping.Arguments

namespace NominalKey
open Vive.Core

/-- An ordinary call cannot use a nominal value in a slot with a different
    role, for arbitrary procedures, slot positions, names, and parameters. -/
theorem refuseDifferentRole {p : Proc} {indices : List Nat} {formals : List (Nat × Ty)}
    {i : Nat} {actual expected : String} {actualParams expectedParams : List Ty}
    (positions : formals.map Prod.fst = indices) (formal : (i, .named expected expectedParams) ∈ formals)
    (slot : p.slots[i]!.ty = .named actual actualParams) (different : actual ≠ expected) :
    checkCallArgs (.ofProc p) indices formals ≠ .ok () := by
  intro accepted
  have typed := (checkCallArgs_named positions accepted formal).1
  rw [slot] at typed
  exact different (Ty.named.inj typed).1

end NominalKey

#print axioms NominalKey.refuseDifferentRole
