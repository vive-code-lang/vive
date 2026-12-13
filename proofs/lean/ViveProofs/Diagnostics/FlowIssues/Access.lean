-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.FlowIssues.Message

/-! Report the first conflict with a named lender, a place or a mutable window. -/
namespace ViveProofs.Diagnostics.FlowIssues
open Vive.Core

open Check Check.Flow

def guarded (op : Op) := !(op matches .returnOctets .. | .object (.restore ..))

def window (c : Config) (pc : Nat) (s : Live) (root : Nat) :=
  let note := c.scope.loanNote pc s (fun j st => c.slots[j]!.ty.isExclusiveView && st.retains root)
  Cause.window root c.slots[root]!.name note

def anchors (c : Config) (s : Live) (op : Op) : CheckedStep Unit :=
  if c.returnedWindows.isEmpty then .ok () else
    match WindowOrigins.retained? (fun i => (c.scope.slot i).name)
        (fun i => (c.scope.slot i).origins) s (Typing.endingSlots op) c.returnedWindows c.lenders.val with
    | some i => .error (.anchor i (c.scope.slot i).name)
    | _ => .ok ()

private theorem anchors_eq (c : Config) (pc : Nat) (s : Live) (op : Op) :
    checkAnchors c pc s op = publish c.scope.decl pc (anchors c s op) := by
  unfold checkAnchors anchors
  generalize WindowOrigins.retained? _ _ _ _ _ _ = child
  cases c.returnedWindows.isEmpty <;> cases child <;> rfl

def places (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) : Result Unit :=
  match c.places with
  | some ps => checkPlaceAccess c.scope pc ps s loans op
  | none => .ok ()

def barrier (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) (xs : List Nat) : CheckedStep Unit :=
  match xs.findSome? (loans.exclusiveRoot? c.places c.slots s op) with
  | none => .ok ()
  | some i => .error (window c pc s i)

def access (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) : CheckedStep Unit := do
  anchors c s op
  (places c pc s loans op).mapError Cause.place
  if guarded op then barrier c pc s loans op (inspectionInputs op) else .ok ()

private def checkOne (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) (src : Nat) (_ : Unit) :
    Result (ForInStep Unit) := do
  if let some i := loans.exclusiveRoot? c.places c.slots s op src then
    c.scope.decl.atInstruction pc (throw ((window c pc s i).text c.scope.decl))
  return .yield ()

private theorem scan (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) (xs : List Nat) :
    forIn xs () (checkOne c pc s loans op) = publish c.scope.decl pc (barrier c pc s loans op xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons]
    simp only [barrier,List.findSome?_cons,checkOne]
    cases loans.exclusiveRoot? c.places c.slots s op i
    · exact ih
    · rfl

theorem reported {loans : PlaceLoans} (hit : loans.exclusiveRoot? sites slots s op src = some root) :
    loans.mutableRoots.contains root ∧ (src = root ∨ ∃ ps, sites = some ps ∧ ps.inspects op src root) := by
  unfold PlaceLoans.exclusiveRoot? at hit
  split at hit
  · rename_i held; cases hit; exact ⟨(Bool.and_eq_true_iff.mp held).1,.inl rfl⟩
  cases sites with
  | none => contradiction
  | some ps =>
    simp only [Option.bind] at hit
    split at hit <;> try contradiction
    have selected := List.find?_some hit
    exact ⟨Std.HashMap.mem_iff_contains.mp (Std.HashMap.mem_keys.mp (List.mem_of_find?_eq_some hit)),
      .inr ⟨ps,rfl,(Bool.and_eq_true_iff.mp selected).2⟩⟩

private theorem guard_ (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) :
    (if !loans.mutableRoots.isEmpty && guarded op then forIn (inspectionInputs op) () (checkOne c pc s loans op) else .ok ()) =
    publish c.scope.decl pc (if guarded op then barrier c pc s loans op (inspectionInputs op) else .ok ()) := by
  cases empty : loans.mutableRoots.isEmpty
  · simp only [Bool.not_false, Bool.true_and]
    split
    · exact scan ..
    · rfl
  have absent : (inspectionInputs op).findSome? (loans.exclusiveRoot? c.places c.slots s op) = none := by
    refine List.findSome?_eq_none_iff.mpr fun src _ => ?_
    cases h : loans.exclusiveRoot? c.places c.slots s op src
    · rfl
    have has := (reported h).1
    rw [Std.HashMap.contains_of_isEmpty empty] at has
    contradiction
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, barrier, absent, ite_self]
  rfl

private theorem unit (r : Result Unit) : (r >>= fun _ => pure ()) = r := by cases r <;> rfl

private theorem runtime (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) :
    Check.Flow.access c pc s loans op =
      (checkAnchors c pc s op >>= fun _ =>
       c.scope.decl.atInstruction pc (places c pc s loans op) >>= fun _ =>
        if !loans.mutableRoots.isEmpty && guarded op then forIn (inspectionInputs op) () (checkOne c pc s loans op) else .ok ()) := by
  unfold Check.Flow.access places checkOne
  cases c.places <;> simp only [pure_bind,bind_pure,unit] <;> rfl

theorem access_eq (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) :
    Check.Flow.access c pc s loans op = publish c.scope.decl pc (access c pc s loans op) := by
  simp only [runtime,access,publish_bind,anchors_eq,←guard_]
  cases places c pc s loans op <;> rfl

end ViveProofs.Diagnostics.FlowIssues
