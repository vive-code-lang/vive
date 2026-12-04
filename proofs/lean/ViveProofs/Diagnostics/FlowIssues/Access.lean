-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.FlowIssues.Message

/-! Place checks precede the first input with a live mutable window. -/
namespace ViveProofs.Diagnostics.FlowIssues
open Vive.Core

open Check Check.Flow

def reads (op : Op) := op.foldOperands [] (fun xs role i => match role with
  | .read | .update | .address | .actual => i :: xs
  | _ => xs) (fun xs _ => xs)

def guarded (op : Op) := !(op matches .returnOctets .. | .object (.restore ..))

def window (c : Config) (pc : Nat) (s : Live) (root : Nat) :=
  let note := c.scope.loanNote pc s (fun j st => c.slots[j]!.ty.isExclusiveView && st.retains root)
  Cause.window root c.slots[root]!.name note

def places (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) : Result Unit :=
  match c.places with
  | some ps => checkPlaceAccess c.scope pc ps s loans op
  | none => .ok ()

def barrier (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (xs : List Nat) : CheckedStep Unit :=
  match xs.find? (loans.mutableRoots.contains ·) with
  | none => .ok ()
  | some i => .error (window c pc s i)

def access (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) : CheckedStep Unit := do
  (places c pc s loans op).mapError Cause.place
  if guarded op then barrier c pc s loans (reads op) else .ok ()

private def checkOne (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (i : Nat) (_ : Unit) :
    Result (ForInStep Unit) := do
  if loans.mutableRoots.contains i then c.scope.decl.atInstruction pc (throw ((window c pc s i).text c.scope.decl))
  return .yield ()

private theorem scan (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (xs : List Nat) :
    forIn xs () (checkOne c pc s loans) = publish c.scope.decl pc (barrier c pc s loans xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons]
    simp only [barrier,List.find?_cons,checkOne]
    cases loans.mutableRoots.contains i
    · exact ih
    · rfl

private theorem guard_ (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) :
    (if !loans.mutableRoots.isEmpty && guarded op then forIn (reads op) () (checkOne c pc s loans) else .ok ()) =
    publish c.scope.decl pc (if guarded op then barrier c pc s loans (reads op) else .ok ()) := by
  cases empty : loans.mutableRoots.isEmpty
  · simp only [Bool.not_false, Bool.true_and]
    split
    · exact scan ..
    · rfl
  have absent : (reads op).find? (loans.mutableRoots.contains ·) = none :=
    List.find?_eq_none.mpr (fun _ _ => Bool.eq_false_iff.mp (Std.HashMap.contains_of_isEmpty empty))
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, barrier, absent, ite_self]
  rfl

private theorem unit (r : Result Unit) : (r >>= fun _ => pure ()) = r := by cases r <;> rfl

private theorem runtime (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) :
    Check.Flow.access c pc s loans op =
      (c.scope.decl.atInstruction pc (places c pc s loans op) >>= fun _ =>
        if !loans.mutableRoots.isEmpty && guarded op then forIn (reads op) () (checkOne c pc s loans) else .ok ()) := by
  unfold Check.Flow.access places
  cases c.places <;> simp only [pure_bind,bind_pure,unit] <;> rfl

theorem access_eq (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) :
    Check.Flow.access c pc s loans op = publish c.scope.decl pc (access c pc s loans op) := by
  rw [runtime,access,publish_bind,←guard_]
  cases places c pc s loans op <;> rfl

end ViveProofs.Diagnostics.FlowIssues
