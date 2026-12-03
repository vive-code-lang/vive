-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Forest

/-! A refusal arises at the current request, inside its selected
    instance, or after finishing an earlier tree. A refusal during
    selection retains the call-site diagnostic and active path. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment

inductive Fault (path : String) (fs : DeclarationFamilies) (row : ExpandedRow) (active : List String) : String → Prop
  | request (invoke : Invokes row) (bad : Refused path fs row active msg) : Fault path fs row active msg
  | render (invoke : Invokes row) (ok : Call path fs row active u)
      (bad : Failed u (indentation row) u.family.body.size msg) : Fault path fs row active msg

inductive Rejected (path : String) (fs : DeclarationFamilies) : List Pending → String → Prop
  | first (bad : Fault path fs row active msg) : Rejected path fs ((row,active)::xs) msg
  | child (ok : Ready path fs row a u kids) (bad : Rejected path fs (under (u.name::a) kids) msg) :
      Rejected path fs ((row,a)::xs) msg
  | later (first : Forest path fs [x] [tree]) (bad : Rejected path fs xs msg) : Rejected path fs (x::xs) msg

theorem Rejected.append (h : Rejected path fs ps msg) (rest : List Pending) : Rejected path fs (ps++rest) msg := by
  induction h with
  | first bad => exact .first bad
  | child ready bad _ => exact .child ready bad
  | later tree _ ih => exact .later tree ih

def Outcome (path : String) (fs : DeclarationFamilies) (ps : List Pending) :=
  (∃ ts, Forest path fs ps ts) ∨ ∃ msg, Rejected path fs ps msg

theorem Outcome.join (a : (∃ t, Forest path fs [x] [t]) ∨ ∃ msg, Rejected path fs [x] msg)
    (b : Outcome path fs xs) : Outcome path fs (x::xs) := by
  rcases a with ⟨t,tree⟩|⟨msg,bad⟩
  · rcases b with ⟨ts,more⟩|⟨msg,bad⟩
    · exact .inl ⟨t::ts,tree.append more⟩
    · exact .inr ⟨msg,.later tree bad⟩
  · exact .inr ⟨msg,bad.append xs⟩

def Single (path : String) (fs : DeclarationFamilies) (p : Pending) :=
  (∃ t, Forest path fs [p] [t]) ∨ ∃ msg, Rejected path fs [p] msg

theorem outcome_of_each (ps : List Pending) (each : ∀ x ∈ ps, Single path fs x) : Outcome path fs ps := by
  induction ps with
  | nil => exact .inl ⟨[],.empty⟩
  | cons x xs ih => exact Outcome.join (each _ (.head _)) (ih (List.forall_mem_cons.mp each).2)

end Fragment

end ViveProofs.Parser.Family
