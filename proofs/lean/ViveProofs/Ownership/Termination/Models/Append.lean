-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Transfer
import ViveProofs.Ownership.Termination.Models.Schema

/-!
# Preserving both vectors across an append

The request's two initialized owners each have ordered word
contents and a representable capacity at least their length.
The supplied worker reserves room before consuming the source.
The library proof gives a finite ordinary execution for every
policy, including an allocation refusal, and valid resulting
owners in both public positions.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning)
open Results (Nominal Contract Profile Place Agrees)
open Ownership.Divergence (Busy)
open Exact.Paths (Walk Move Focus Outside)

variable {src : Meaning} {owner : Nominal}

open Library.WordVector (Buffer)
open Library.WordVector.Transfer.Request (append append_refused sourceValid)

namespace Append

def roles := [contains vector 0,contains vector 1]
def condition : Contract := ⟨shape roles, fun _ => shape roles⟩

theorem vectors (ready : Agrees (shape roles) represented xs) (sz : xs.size = 2) :
    ∃ vec donor : Buffer, vec.Valid ∧ donor.Valid ∧ xs = #[some vec.owner,some donor.owner] := by
  have valid := agreed.mp ready
  obtain ⟨vec,v,a⟩ := holds_vector.mp (valid (contains vector 0) (by simp [roles]))
  obtain ⟨donor,d,b⟩ := holds_vector.mp (valid (contains vector 1) (by simp [roles]))
  exact ⟨vec,donor,v,d,pair sz a b⟩

theorem joined (x : Request) : x.joined.Valid := by
  cases ok : x.ok with
  | true => exact (append ok).1
  | false => rw [(append_refused ok).1]; exact x.destValid

def visible (s : Exact.Signature) := s.width = 2 ∧ s.projection.contains 0 ∧ s.projection.contains 1
instance : Decidable (visible s) := by unfold visible; infer_instance

theorem output {x : Request} (seen : visible s) (prefix_ : Library.Prefix (spec x).out slots) :
    Agrees (shape roles) represented (s.projection.project slots) := by
  apply agreed.mpr
  simp [Satisfies,roles]
  constructor
  · apply holds_vector.mpr
    refine ⟨x.joined,joined x,?_⟩
    rw [Exact.Projection.slot,if_pos seen.2.1,prefix_.read 0 (by simp [spec])]
    rfl
  · apply holds_vector.mpr
    refine ⟨x.remainder,(sourceValid x).1,?_⟩
    rw [Exact.Projection.slot,if_pos seen.2.2,prefix_.read 1 (by simp [spec])]
    rfl

theorem valid (proof : Library.Adapter.Implementation spec src.suppliers q)
    (seen : visible (src.program.contracts name))
    (lookup : Machine.findProc src.suppliers name = .ok q) (local_ : q.decl.nativeLeaf = none) :
    Implements src represented name condition := by
  intro args before width
  obtain ⟨v,d,hv,hd,rfl⟩ := vectors before (width.trans seen.1)
  apply implements lookup local_
  intro policy mem
  let r : Request := ⟨d,hd,⟨v,hv⟩,policy,mem⟩
  obtain ⟨slots,run,view⟩ := proof.executes r
  exact ⟨r.ok,slots,r.final,_,run,output seen view⟩

def offer : LibraryCheck := fun src name => do
  if seen : visible (src.program.contracts name) then
    match lookup : Machine.findProc src.suppliers name with
    | .error _ => none
    | .ok q =>
      if ready : q.decl.nativeLeaf.isNone then
        let proof ← check src.suppliers q
        return ⟨condition,valid proof seen lookup (Option.isNone_iff_eq_none.mp ready)⟩
      none
  else none

end Append

end ViveProofs.Ownership.Termination.Models
