-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.State
import Vive.C.Scalar.Restore

namespace Vive.C.Objects.Machine
open Scalar (CType Place Cell Fragment)
open Core (intWord)

/-- Import a normalized integer cell into the scoped expression
    machine. Signed values use sign-extended words in the frame. -/
def unpack (ty : CType) : Option Datum → Option Int
  | some (.number bits) =>
    let value := ty.convert bits.toNat
    if intWord value = bits then some value else none
  | _ => none

def address (vs : Vars) (p : Place) := (index vs p).getD vs.length

def project (vs : Vars) (s : Slots) : Scalar.Store := fun i => do
  let v ← vs[i]?
  let ty := ctype (← Storage.named v.ty)
  return ⟨ty,unpack ty s[i]?.join,!v.constant⟩

abbrev external (old : Option Datum) (next : Option Cell) :=
  Scalar.external (fun n => Datum.number (intWord n)) old next

/-- Copy the post-statement values back to their declared slots.
    Scoped temporaries are private to the fragment evaluator. -/
def restore (s : Slots) (st : Scalar.Store) :=
  Scalar.restore (fun n => Datum.number (intWord n)) s st

def fragment (vs : Vars) (s : Slots) (m : Memory) (f : Scalar.Fragment) : Option Status := do
  let out ← f.exec (address vs) (project vs s)
  return .running ⟨out.label,restore s out.store,m⟩

theorem external_project (vs : Vars) (s : Slots) (i : Nat) (h : i < s.size) :
    external s[i] (project vs s i) = s[i] := by
  unfold project
  cases vs[i]? with
  | none => rfl
  | some v =>
    simp only [bind,Option.bind,pure,Option.pure_def]
    cases Storage.named v.ty with
    | none => rfl
    | some k =>
      simp only [external,Scalar.external,Option.bind,getElem?_pos s i h,Option.join]
      cases s[i] with
      | none => rfl
      | some val =>
        cases val <;> try rfl
        unfold unpack
        dsimp only
        split <;> simp_all
        rename_i _ _ _ h_
        rw [←h_.2]; exact h_.1

theorem restored : restore s (project vs s) = s :=
  Scalar.restored (external_project vs s)

theorem inserted (store : Scalar.Store) (i : Nat) (t : CType) (n : Int) :
    restore s (Scalar.put store i ⟨t,some n,true⟩) = (restore s store).set! i (some (.number (intWord n))) :=
  Scalar.inserted (number:=fun x => Datum.number (intWord x)) store i t n

theorem replaced (i : Nat) (t : CType) (n : Int) :
    restore s (Scalar.put (project vs s) i ⟨t,some n,true⟩) = s.set! i (some (.number (intWord n))) := by
  rw [inserted,restored]

end Vive.C.Objects.Machine
