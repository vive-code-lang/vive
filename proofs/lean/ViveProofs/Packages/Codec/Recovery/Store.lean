-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Receipt
import ViveProofs.Packages.Codec.Memo.Bodies

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Memo (OutputRow publication)
open Vive.Compiler.Package (SourceRequest Admitted admitSources Body)
open Vive.Compiler.Package.MemoFile (Contents Entry read decode)
open Diagnostics.Editor (Returned)

/-- Each header with source metadata names a complete worker in the
    corresponding package image. Its body is determined by the two
    retained strings alone, even if that body was originally omitted. -/
def Installed (c : Contents) (saved : Image) :=
  ∀ n txt metadata prev frame tags, c.encoded[n]? = some (txt,metadata) →
    (Std.HashMap.ofList c.previous.toList)[n]? = some prev → decode txt = .ok (n,frame,some tags) →
    ∃ b, Memo.priorBody saved n = some b ∧ materialize txt prev.key.encode = .ok (n,b)

variable {c : Contents} {p : Admitted}

theorem Producer.issued (cert : Producer req deps c p inc) (state : Memo.Frozen c)
    (run : Returned (admitSources req deps c.previous.toList overlay) u p v) :
    ∃ next, read (Memo.lines (publication p.product c inc)).toArray = .ok next ∧
      Installed next (image p.product.image) := by
  obtain ⟨next,done,_,lookup⟩ := Memo.located _ (fun r m => labeled (cert.labels r m))
  refine ⟨next,done,?_⟩
  intro n txt info prev frame attrs found worker meta
  obtain ⟨row,member_,same,rfl,key⟩ := lookup n _ _ _ found worker
  obtain ⟨b,body_,stored_⟩ := cert.materialized run state member_ _ _ _ meta
  have earlier := Memo.available_body run member_
  change Memo.priorBody _ _ = row.worker.body.map body at earlier
  rw [body_,same] at earlier
  rw [same,key] at stored_
  exact ⟨body b,earlier,stored_⟩

private theorem selected {row : OutputRow} (data : Labeled inc row)
    (chosen : row.header = Memo.prepare product c inc row.entry row.worker) (missing : row.header.omitBody) :
    ∃ info tags, c.encoded[row.entry.1]? = some (row.header.text,info) ∧
      decode row.header.text = .ok (row.entry.1,row.entry.2.toSavedFrame,some tags) := by
  rw [chosen] at missing
  obtain ⟨inc_,_,b,_,_,got,has_,_⟩ := Memo.skipped missing
  obtain ⟨raw,h⟩ := Memo.earlier missing
  rw [←chosen] at h
  obtain ⟨j,attrs⟩ := Option.isSome_iff_exists.mp has_
  refine ⟨raw,j,h,?_⟩
  rw [data]
  simp [header,inc_,got,attrs]

/-- On a newly omitted row, the producer copies both bytestrings.
    Equal inputs to materialization force the stored and newly
    elaborated physical bodies to agree. -/
theorem Producer.reuses (cert : Producer req deps c p inc) (state : Memo.Frozen c)
    (run : Returned (admitSources req deps c.previous.toList overlay) u p v)
    (prior : Installed c saved) : Memo.Reusable saved (publication p.product c inc) := by
  obtain ⟨_,_,packets⟩ := Memo.inventory (c := c) (inc := inc) (Memo.aligned run)
  intro row hit use_
  obtain ⟨info,tags,encoded_,header_⟩ := selected (cert.labels row hit) (packets row hit).2 use_
  obtain ⟨b,current,code⟩ := cert.materialized run state hit _ _ _ header_
  obtain ⟨_,_,_,_,_,_,_,_,_,key⟩ := cert.original run state hit
  obtain ⟨prev,was,same⟩ := key use_
  obtain ⟨saved_,present,got⟩ := prior _ _ _ _ _ _ encoded_ was header_
  rw [same,got] at code
  have value := (Prod.mk.inj (Except.ok.inj code)).2
  rw [present,value]
  change _ = row.worker.body.map body
  rw [current];rfl

end ViveProofs.Packages.Codec.Recovery
