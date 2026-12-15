-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Reuse

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (command SourceRequest AdmissionRequest Admitted admitSources)
open Vive.Compiler.Package.MemoFile (Contents)
open Diagnostics.Editor (Returned)
open Cost.Cache (Request History)

theorem Inputs.unique (a : Inputs path r deps c u v) (b : Inputs path r' deps' c' u v') :
    r = r' ∧ deps = deps' ∧ c = c' ∧ v = v' := by
  obtain ⟨_,_,x,y,z⟩ := a
  obtain ⟨_,_,x',y',z'⟩ := b
  cases x.symm.trans x'
  cases y.symm.trans y'
  cases z.symm.trans z'
  exact ⟨rfl,rfl,rfl,rfl⟩

def WritesReply (output : String) (r : AdmissionRequest) (c : Contents) (p : Admitted) (u v : IO.RealWorld) :=
  ∃ mid, Written output (publication p.product c (incremental r)) u mid ∧
    Returned (IO.FS.writeFile output (Vive.JsonOutput.document (reply r c p))) mid () v

theorem with_request (get : Inputs input req deps c u t)
    (issued_ : Returned (admitSources req.toSourceRequest deps c.previous.toList) t p s) :
    Returned (command ["admit",input,output]) u 0 v ↔ WritesReply output req c p s v := by
  rw [command_iff]
  constructor
  · rintro ⟨_,_,_,_,_,_,mid,seen,ok,h,k⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := get.unique seen
    cases issued_.symm.trans ok
    exact ⟨mid,h,k⟩
  · rintro ⟨mid,h,k⟩
    exact ⟨req,deps,c,p,t,s,mid,get,issued_,h,k⟩

/-- The previous filename selects a memo for the command; the loader
    takes that memo as a separate input to the given source request. -/
theorem old_path (r : SourceRequest) (path) (deps old overlay) :
    admitSources {r with previous := path} deps old overlay = admitSources r deps old overlay := rfl

variable {req : AdmissionRequest}

/-- Re-importing the saved rows at the cold run's source state gives
    the same full image. The successful command writes its own memo and
    compact reply, whose omitted bodies are recoverable by name from
    that original image. -/
theorem rebuild (cold : Returned (admitSources {req.toSourceRequest with previous := none} deps []) start a stop)
    (reader : Receipt a.product.cache docs)
    (got : Inputs input req deps reader.contents u start) :
    ∃ b, (Returned (command ["admit",input,output]) u 0 v ↔ WritesReply output req reader.contents b stop v) ∧
      Cost.Cache.result b.product = Cost.Cache.result a.product ∧
      restore (image a.product.image) (reply req reader.contents b) = .ok (image a.product.image) := by
  rw [old_path] at cold
  obtain ⟨b,ran,result_,body_⟩ := repeatable cold reader
  exact ⟨b,with_request got ran,result_,body_⟩

/-- Earlier headers find the correct saved frame, and every newly
    printed header passes the frame reader. The produced memo, when
    read back, is an authentic history of this checked source. -/
theorem save_history (get : Inputs input req deps c u t)
    (ok : Returned (admitSources req.toSourceRequest deps c.previous.toList) t p s)
    (history : History (job req.toSourceRequest deps p) c.previous.toList)
    (fresh : Printable p c (incremental req)) :
    ∃ r, certify p.product.cache (lines (publication p.product c (incremental req))).toArray = .ok r ∧
      History (job req.toSourceRequest deps p) r.contents.previous.toList := by
  have yes := saved_frames get.coherent ok fresh
  cases h : certify p.product.cache (lines (publication p.product c (incremental req))).toArray
  · rw [h] at yes;contradiction
  · rename_i out;exact ⟨out,rfl,out.history (issued ok history)⟩

end ViveProofs.Packages.Codec.Memo
