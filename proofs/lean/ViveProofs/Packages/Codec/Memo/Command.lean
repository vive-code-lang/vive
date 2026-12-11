-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Writer
import ViveProofs.Packages.Codec.Memo.Replay
import ViveProofs.Packages.Codec.Memo.Reload

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (command admitRequest AdmissionRequest Admitted admitSources readImage)
open Vive.Compiler.Package.MemoFile (Contents load)
open Text.Files (attempt attempted fetch)
open Diagnostics.Editor (Returned)

local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

def incremental (req : AdmissionRequest) := req.reuseBodies.getD false

def reply (req : AdmissionRequest) (c : Contents) (p : Admitted) :=
  (sent p.product c (incremental req)).mergeObj (p.metadata req)

private def admit (input output : String) : IO PUnit := do
  let data ← admitRequest input output
  IO.FS.writeFile output data.compress
  return

private theorem call (input output : String) : command ["admit",input,output] = attempt (admit input output) := by
  simp only [command,attempt,bind_pure]
  rfl

def Inputs (path : String) (request : AdmissionRequest) (deps : List Image) (c : Contents) (u v : IO.RealWorld) :=
  ∃ s t, Returned (fetch path) u request s ∧ Returned (request.imports.mapM readImage) s deps t ∧ Returned (load request.previous) t c v

theorem Inputs.coherent (h : Inputs path req deps c u v) : Coherent c := by
  obtain ⟨_,_,_,_,ran⟩ := h
  exact (file ran).2

theorem Inputs.serialized (h : Inputs path req deps c u v) : Serialized deps := by
  obtain ⟨_,_,_,read_,_⟩ := h
  obtain ⟨_,_,loaded⟩ := (Text.Files.images ..).mp read_
  exact Text.serialized loaded

theorem command_iff (input output : String) :
    Returned (command ["admit",input,output]) u 0 v ↔
      ∃ req deps c p start stop mid,
        Inputs input req deps c u start ∧
        Returned (admitSources req.toSourceRequest deps c.previous.toList) start p stop ∧
        Written output (publication p.product c (incremental req)) stop mid ∧
        Returned (IO.FS.writeFile output (reply req c p).compress) mid () v := by
  rw [call,attempted]
  unfold admit admitRequest
  simp only [Returned.then_,Returned.given]
  constructor
  · rintro ⟨data,t,⟨req,s,read_,deps,a,libs,c,b,loaded,r,d,ok,p,f,writes,rfl,rfl⟩,_,_,put,_,rfl⟩
    obtain ⟨sent_,rfl⟩ := (published ..).mp writes
    exact ⟨req,deps,c,r,b,d,f,⟨s,a,read_,libs,loaded⟩,ok,sent_,put⟩
  · rintro ⟨req,deps,c,p,start,stop,mid,⟨s,t,get,libs,load_⟩,ok,sent_,saved⟩
    have write := (published output p.product c (incremental req)).mpr ⟨sent_,rfl⟩
    exact ⟨reply req c p,mid,⟨req,s,get,deps,t,libs,c,start,load_,p,stop,ok,_,mid,write,rfl,rfl⟩,(),v,saved,True.intro,rfl⟩

def Printable (p : Admitted) (c : Contents) (inc : Bool) :=
  ∀ row ∈ publication p.product c inc, Recoverable row.header

instance : Decidable (Printable p c inc) := by unfold Printable; infer_instance

theorem aligned (ran : Returned (admitSources r deps prior overlay) u p v) : Aligned p.product := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,report,_⟩ :=
    Packages.Memo.admitted Packages.Memo.ordinary (Loader.admitted_product ran)
  exact report.cache

theorem saved_frames (state : Coherent c) (ran : Returned (admitSources r deps c.previous.toList overlay) u p v)
    (fresh : Printable p c inc) :
    (certify p.product.cache (lines (publication p.product c inc)).toArray).isOk :=
  receipt (aligned ran) state (carries Packages.Memo.ordinary ordinary (Loader.admitted_product ran)) fresh

end ViveProofs.Packages.Codec.Memo
