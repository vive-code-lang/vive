-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Request
import ViveProofs.Packages.Codec.Text.Batch
import ViveProofs.Packages.Codec.Selection.Package
import Vive.Compiler.Package.Command

namespace ViveProofs.Packages.Codec.Text
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Diagnostics.Editor (Returned)
open Vive.Compiler.Package (command RunRequest invokeReference readByteFiles BytePayloads)
namespace Files
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

def attempt (action : IO PUnit) : IO UInt32 := do
  try action; return 0
  catch e => IO.eprintln (toString e); return 1

private def perform (input : String) : IO Json := do
  let r : RunRequest ← fetch input
  let units ← r.packages.mapM fetch
  let bytes ← readByteFiles r.byteFiles
  IO.ofExcept (invokeReference units r.root r.inputs r.entryRanges (bytes := bytes))

private def run (input output : String) : IO PUnit := do
  let data ← perform input
  IO.FS.writeFile output data.compress
  return

theorem command_eq (input output : String) : command ["run",input,output] = attempt (run input output) := by
  simp only [command,attempt,bind_pure]
  congr 2
  unfold run perform
  simp only [bind_assoc]
  rfl

theorem attempted {action : IO PUnit} : Returned (attempt action) u 0 v ↔ Returned action u () v := by
  unfold attempt
  simp only [bind_pure]
  constructor
  · intro yes
    rcases Returned.caught yes with passed | ⟨_,_,failed⟩
    · obtain ⟨_,_,done,rest⟩ := Returned.then_.mp passed
      obtain ⟨_,rfl⟩ := Returned.given.mp rest
      exact done
    · obtain ⟨_,_,_,rest⟩ := Returned.then_.mp failed
      have eq := (Returned.given.mp rest).1
      contradiction
  · intro ran
    unfold Returned at *
    change EStateM.tryCatch (EStateM.bind action _) _ u = _
    unfold EStateM.tryCatch EStateM.bind
    rw [ran]; rfl

def response (bytes : BytePayloads) (r : RunRequest) (us : List Image) :=
  invokeReference us r.root r.inputs r.entryRanges (bytes := bytes)

theorem run_iff (input output : String) :
    Returned (command ["run",input,output]) u 0 v ↔
    ∃ req docs bytes reply mid last, Captured RunRequest.packages input u req docs mid ∧
      Returned (readByteFiles req.byteFiles) mid bytes last ∧
      applyTo (response bytes) req docs = .ok reply ∧ Returned (IO.FS.writeFile output reply.compress) last () v := by
  rw [command_eq,attempted]
  constructor
  · intro done
    obtain ⟨reply,last,sent,writes⟩ := Returned.then_.mp done
    obtain ⟨_,_,out,finish⟩ := Returned.then_.mp writes
    obtain ⟨_,rfl⟩ := Returned.given.mp finish
    obtain ⟨req,_,got,more⟩ := Returned.then_.mp sent
    obtain ⟨units,mid,files,more⟩ := Returned.then_.mp more
    obtain ⟨bytes,_,loaded,more⟩ := Returned.then_.mp more
    obtain ⟨ok,rfl⟩ := Returned.lifted.mp more
    obtain ⟨text,one,left⟩ := (file _).mp got
    obtain ⟨docs,many,right⟩ := (all _ _).mp files
    refine ⟨req,docs,bytes,reply,mid,_,⟨text,_,one,left,many⟩,loaded,?_,out⟩
    unfold applyTo
    rw [right]
    exact ok
  · rintro ⟨req,docs,bytes,reply,mid,last,⟨text,t,one,left,many⟩,loaded,yes,out⟩
    obtain ⟨units,us,ran⟩ := Result.bind_ok yes
    have sent : Returned (perform input) u reply last := Returned.then_.mpr
      ⟨req,t,(file _).mpr ⟨text,one,left⟩,Returned.then_.mpr
        ⟨units,mid,(all _ _).mpr ⟨docs,many,us⟩,Returned.then_.mpr
          ⟨bytes,last,loaded,Returned.lifted.mpr ⟨ran,rfl⟩⟩⟩⟩
    exact Returned.then_.mpr ⟨reply,last,sent,Returned.then_.mpr ⟨_,v,out,rfl⟩⟩

theorem result (r : RunRequest) (inputs : Select.Supplies us) (checked : Batch archive us docs) :
    applyTo (response bytes) r docs = response bytes r us := by
  have decoded : docs.mapM read = reopen us := checked.trans (reopen_image us).symm
  unfold applyTo
  rw [decoded]
  exact Select.reference_call inputs _

/-- After reading the certified images, the command reads any named bytes
    and writes the direct Reference result for those exact payloads. -/
theorem run_issued (inputs : Select.Supplies us) (files : Captured RunRequest.packages input u r docs mid)
    (checked : (certifyAll archive us docs).isOk) :
    Returned (command ["run",input,output]) u 0 v ↔
    ∃ bytes last reply, Returned (readByteFiles r.byteFiles) mid bytes last ∧
      invokeReference us r.root r.inputs r.entryRanges (bytes := bytes) = .ok reply ∧
      Returned (IO.FS.writeFile output reply.compress) last () v := by
  have eq (bytes : BytePayloads) := result (bytes := bytes) r inputs ((certifyAll_iff ..).mp checked)
  rw [run_iff]
  constructor
  · rintro ⟨req,ds,bytes,reply,t,last,got,read_,loaded,written⟩
    obtain ⟨rfl,rfl,rfl⟩ := files.unique got
    rw [eq] at loaded
    exact ⟨bytes,last,reply,read_,loaded,written⟩
  · rintro ⟨bytes,last,reply,read_,ran,send⟩
    exact ⟨r,docs,bytes,reply,mid,last,files,read_,(eq bytes).trans ran,send⟩

end Files

end ViveProofs.Packages.Codec.Text
