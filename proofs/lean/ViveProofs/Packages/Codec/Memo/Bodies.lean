-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Reply

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (AdmissionRequest Admitted Member Body admitSources)
open Vive.Compiler.Package.MemoFile (Contents)
open Diagnostics.Editor (Returned)

def priorBody (u : Image) (n : String) :=
  (findDecl? u.members (·.signature.name) n).bind (·.body)

def fill (prior : Image) (ns : List String) (m : Member) : Member :=
  if m.body.isNone && ns.contains m.signature.name then {m with body := priorBody prior m.signature.name} else m

/-- Model a driver attaching a previous body under its package and
    procedure name to an explicitly deferred member. -/
def restore (prior : Image) (doc : Json) : Result Image := do
  let u ← doc.getObjValAs? Image "image"
  return {u with members := u.members.map (fill prior (names doc))}

def Reusable (u : Image) (xs : List OutputRow) :=
  ∀ x ∈ xs, x.header.omitBody → priorBody u x.entry.1 = (member x.worker).body

theorem present (ok : Returned (admitSources req deps prior overlay) u p v)
    (m : x ∈ p.product.image.members) : x.body.isSome := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pub⟩ := Publication.admitted (Loader.admitted_product ok)
  obtain ⟨_,_,h⟩ := pub.fromSource x m
  rw [h.body];rfl

private theorem filled {xs : List OutputRow} {x : OutputRow} (hit : x ∈ xs)
    (id_ : x.entry.1 = x.worker.signature.name) (has_ : x.worker.body.isSome)
    (ok : Reusable prior xs) :
    fill prior (omissions xs) (member x.member) = member x.worker := by
  by_cases skipped_ : x.header.omitBody
  · have copy := ok x hit skipped_
    have use_ : x.worker.signature.name ∈ omissions xs :=
      List.mem_filterMap.mpr ⟨x,hit,by simp [OutputRow.omitted,skipped_,id_]⟩
    rw [id_] at copy
    have n : (member x.member).signature.name = x.worker.signature.name := by
      simp [member,procedure,OutputRow.member,skipped_]
    have no : (member x.member).body = none := by simp [member,OutputRow.member,skipped_]
    unfold fill; simp only [n,no,Option.isNone_none, Bool.true_and, List.contains_iff_mem, use_, ↓reduceIte, copy]
    simp [OutputRow.member,skipped_,member]
  · have has' : (member x.worker).body.isSome := by simpa [member] using has_
    have live : (member x.worker).body.isNone = false := by cases e : (member x.worker).body <;> simp_all
    simp [fill,OutputRow.member,skipped_,live]

variable {r : AdmissionRequest} {c : Contents} {p : Admitted}

theorem reply_restored (ok : Returned (admitSources req deps prior overlay) u p v)
    (fallback : Reusable saved (publication p.product c (incremental r))) :
    restore saved (reply r c p) = .ok (image p.product.image) := by
  let xs := publication p.product c (incremental r)
  have h := aligned ok
  obtain ⟨_,workers,choose⟩ := inventory (c := c) (inc := incremental r) h
  have items : ((members xs).map member).map (fill saved (omissions xs)) = p.product.image.members.map member := by
    rw [←workers]
    simp only [members,List.map_map]
    apply List.map_congr_left
    intro x seen
    exact filled seen (choose x seen).1 (present ok (workers ▸ List.mem_map.mpr ⟨x,seen,rfl⟩)) fallback
  unfold xs at items
  unfold restore
  rw [reply_image,reply_names _ _ _ h]
  simp only [bind,Except.bind,partialImage,image,items]
  rfl

def Distinct (xs : List Member) := (xs.map (·.signature.name)).Nodup

private theorem unique (h : Distinct ms) : Distinct (ms.map member) := by
  unfold Distinct; rw [List.map_map]; exact h

theorem available_body (ok : Returned (admitSources req deps prior overlay) u p v)
    (seen : x ∈ publication p.product c inc) : priorBody (image p.product.image) x.entry.1 = (member x.worker).body := by
  have names_ := (Packages.Memo.coherent Packages.Memo.ordinary (Loader.admitted_product ok)).1
  obtain ⟨_,workers,choose⟩ := inventory (c := c) (inc := inc) (aligned ok)
  have m : x.worker ∈ p.product.image.members := workers ▸ List.mem_map.mpr ⟨x,seen,rfl⟩
  have found := findDecl?_named (unique names_) (List.mem_map.mpr ⟨x.worker,m,rfl⟩)
  rw [(choose x seen).1]
  change (findDecl? (p.product.image.members.map member) (·.signature.name) (member x.worker).signature.name).bind _ = _
  rw [found];rfl

theorem available (ok : Returned (admitSources req deps prior overlay) u p v) :
    Reusable (image p.product.image) (publication p.product c inc) := fun _ h _ => available_body ok h

/-- If no body is omitted the driver can start with any store. -/
theorem complete_reply (ok : Returned (admitSources req deps prior overlay) u p v) (no : incremental r = false)
    (saved : Image) : restore saved (reply r c p) = .ok (image p.product.image) := by
  apply reply_restored ok
  obtain ⟨_,_,choices⟩ := inventory (inc := incremental r) (c := c) (aligned ok)
  intro x hit yes
  rw [(choices x hit).2] at yes
  have e := (skipped yes).1
  rw [no] at e; contradiction

/-- Recover the same complete image from the cold archive on an
    unchanged incremental rebuild, including every deferred body. -/
theorem repeatable (cold : Returned (admitSources r.toSourceRequest deps [] overlay) u a v)
    (read_ : Receipt a.product.cache docs) :
    ∃ b, Returned (admitSources r.toSourceRequest deps read_.contents.previous.toList overlay) u b v ∧
      Cost.Cache.result b.product = Cost.Cache.result a.product ∧
      restore (image a.product.image) (reply r read_.contents b) = .ok (image a.product.image) := by
  obtain ⟨next,run,eq,_⟩ := reopen_source cold read_
  refine ⟨_,run,eq,?_⟩
  have same := congrArg Vive.Compiler.Package.AdmissionReport.image eq
  change next.image = a.product.image at same
  rw [←same]
  exact reply_restored run (available run)

end ViveProofs.Packages.Codec.Memo
