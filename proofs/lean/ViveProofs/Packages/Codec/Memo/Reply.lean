-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Command

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (AdmissionReport AdmissionRequest Product Admitted)
open Vive.Compiler.Package.MemoFile (Contents response)
open ViveProofs.Json (Object object field? get get_set get_merge)

private theorem fields (r : AdmissionReport) :
    Object (toJson r) ∧ field? (toJson r) "image" = some (toJson r.image) ∧ field? (toJson r) "cachedBodies" = none := by
  have v : Object (toJson r) := object _
  refine ⟨v,?_,?_⟩
  all_goals conv => lhs; arg 1; unpack_reader
  all_goals rw [get]; rfl

private theorem extra (p : Admitted) (r : AdmissionRequest) :
    Object (p.metadata r) ∧ field? (p.metadata r) "image" = none ∧ field? (p.metadata r) "cachedBodies" = none := by
  refine ⟨object _,?_,?_⟩
  all_goals unfold Admitted.metadata
  all_goals simp only [Id.run,bind,pure,Id.instMonad]
  all_goals split <;> split <;> rw [ViveProofs.Json.get] <;> rfl

def partialImage (p : Product) (c : Contents) (inc : Bool) :=
  {p.image with members := members (publication p c inc)}

private theorem bodyFields (p : Product) (c : Contents) (inc : Bool) :
    let ns := omissions (publication p c inc)
    Object (sent p c inc) ∧ field? (sent p c inc) "image" = some (toJson (partialImage p c inc)) ∧
      field? (sent p c inc) "cachedBodies" = if inc then some (toJson ns.toArray) else none := by
  let val : AdmissionReport := {p.toAdmissionReport with image := partialImage p c inc}
  let data := toJson val
  let ns := omissions (publication p c inc)
  have first : Object data ∧ field? data "image" = some (toJson (partialImage p c inc)) ∧
        field? data "cachedBodies" = none := fields val
  have send_ : sent p c inc = if inc then data.setObjVal! "cachedBodies" (toJson ns.toArray) else data := rfl
  rw [send_]
  split
  · exact ⟨first.1.set ..,by rw [get_set first.1];exact first.2.1,by rw [get_set first.1];rfl⟩
  · exact first

variable (r : AdmissionRequest) (c : Contents) (p : Admitted)

theorem reply_image : (reply r c p).getObjValAs? Image "image" = .ok (image (partialImage p.product c (incremental r))) := by
  obtain ⟨left,ok,_⟩ := bodyFields p.product c (incremental r)
  obtain ⟨right,missing,_⟩ := extra p r
  change fromJson? ((field? ((sent ..).mergeObj _) "image").getD Json.null) = _
  rw [get_merge left right,missing,ok]
  exact read_image _

theorem absent (valid : Aligned prod) : omissions (publication prod c false) = [] := by
  obtain ⟨_,_,rows⟩ := inventory (inc := false) (c := c) valid
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro n mem
  obtain ⟨x,seen,omitted_⟩ := List.mem_filterMap.mp mem
  unfold OutputRow.omitted at omitted_
  split at omitted_
  · rename_i yes
    rw [(rows _ seen).2] at yes
    have := (skipped yes).1
    contradiction
  · contradiction

def names (j : Json) := ((j.getObjValAs? (List String) "cachedBodies").toOption).getD []

theorem reply_names (valid : Aligned p.product) :
    names (reply r c p) = omissions (publication p.product c (incremental r)) := by
  obtain ⟨left,_,ok⟩ := bodyFields p.product c (incremental r)
  obtain ⟨right,_,missing⟩ := extra p r
  change ((fromJson? (α := List String) ((field? ((sent ..).mergeObj _) "cachedBodies").getD Json.null)).toOption).getD [] = _
  rw [get_merge left right,missing,ok]
  cases inc : incremental r
  · rw [absent c valid];rfl
  · let ns := omissions (publication p.product c true)
    change ((fromJson? (α := List String) (toJson ns.toArray)).toOption).getD [] = _
    change ((fromJson? (α := List String) (toJson ns)).toOption).getD [] = _
    rw [Roundtrip.restored];rfl

end ViveProofs.Packages.Codec.Memo
