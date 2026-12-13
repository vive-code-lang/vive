-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Bodies

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (AdmissionRequest Admitted Member Body admitSources invokeReference)
open Vive.Compiler.Package.MemoFile (Contents)
open Diagnostics.Editor (Returned)

variable {r : AdmissionRequest} {c : Contents} {p : Admitted}

/-- Reconstructing the complete archive is equivalent to preserving
    the body for each name explicitly deferred by the producer. -/
theorem restoration_iff (ok : Returned (admitSources req deps prior overlay) u p v) :
    restore saved (reply r c p) = .ok (image p.product.image) ↔
      Reusable saved (publication p.product c (incremental r)) := by
  refine ⟨?_,reply_restored ok⟩
  intro restored_
  let xs := publication p.product c (incremental r)
  unfold restore at restored_
  rw [reply_image,reply_names _ _ _ (aligned ok)] at restored_
  have eq := congrArg Vive.Compiler.Package.Unit.members (Except.ok.inj restored_)
  change (((xs.map OutputRow.member).map member).map (fill saved (omissions xs))) = p.product.image.members.map member at eq
  obtain ⟨_,same,h⟩ := inventory (c := c) (inc := incremental r) (aligned ok)
  rw [←same] at eq
  simp only [List.map_map,Function.comp_def] at eq
  intro x seen skip
  have id_ := (h x seen).1
  have omits : x.worker.signature.name ∈ omissions xs :=
    List.mem_filterMap.mpr ⟨x,seen,by simp [OutputRow.omitted,skip,id_]⟩
  have data := congrArg Member.body (List.map_eq_map_iff.mp eq x seen)
  simpa [fill,member,procedure,OutputRow.member,skip,omits,id_] using data

theorem prior_projected (u : Image) (name : String) : priorBody (image u) name = (priorBody u name).map body := by
  unfold priorBody image
  simp only [findDecl?_eq,List.find?_map]
  change ((u.members.find? (fun x => x.signature.name == name)).map member).bind _ = _
  cases u.members.find? (fun x => x.signature.name == name) <;> rfl

private theorem data {x y : Option Body} : toJson x = toJson y ↔ x.map body = y.map body := by
  constructor
  · intro eq
    have got := congrArg (fromJson? (α := Option Body)) eq
    rw [read_body.option,read_body.option] at got
    exact Except.ok.inj got
  · intro eq
    rw [←write_body.option x,←write_body.option y,eq]

/-- Check only the workers whose bodies would be supplied from the
    previous image, comparing their complete serialized instructions,
    frame metadata and source information. -/
def reusable (saved : Image) (rows : List OutputRow) : Bool := rows.all fun row =>
  if row.header.omitBody then
    let previous := toJson (priorBody saved row.entry.1)
    let current := toJson row.worker.body
    @decide (previous = current) (Text.Json.equal previous current)
  else true

theorem reusable_iff (saved : Image) (rows : List OutputRow) : reusable saved rows ↔ Reusable (image saved) rows := by
  unfold reusable Reusable
  simp only [List.all_eq_true,prior_projected]
  constructor
  · intro yes row seen miss
    have got := yes row seen
    simp only [miss,↓reduceIte,decide_eq_true_eq] at got
    exact data.mp got
  · intro ok row seen
    split
    · rename_i miss
      have eq := data.mpr (ok row seen miss)
      letI := Text.Json.equal (toJson (priorBody saved row.entry.1)) (toJson row.worker.body)
      exact decide_eq_true eq
    · rfl

theorem checked_iff (saved : Image) (ok : Returned (admitSources req deps prior overlay) u p v) :
    reusable saved (publication p.product c (incremental r)) ↔
      restore (image saved) (reply r c p) = .ok (image p.product.image) :=
  (reusable_iff ..).trans (restoration_iff ok).symm

theorem reference {names : String → Option String} (saved : Image) (files : Serialized deps) (ok : Returned (admitSources req deps prior overlay) u p v)
    (bodies : reusable saved (publication p.product c (incremental r))) (fuel : Nat) :
    (restore (image saved) (reply r c p) >>= fun next => invokeReference (next :: deps) root ins fuel bytes names) =
      invokeReference (p.product.image :: deps) root ins fuel bytes names := by
  have equal := Issued.loaded_reference (ins := ins) (fuel := fuel) (bytes := bytes) (names := names) files ok root
  have deps_ : deps.map image = deps := Except.ok.inj ((reopen_image deps).symm.trans (reopen_eq files))
  rw [reopen_image,List.map_cons,deps_] at equal
  rw [(checked_iff _ ok).mp bodies]
  exact equal

end ViveProofs.Packages.Codec.Memo
