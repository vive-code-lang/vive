-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Request
import ViveProofs.Packages.Codec.Text.Batch
import ViveProofs.Packages.Codec.Selection.Package
import Vive.Compiler.Package.Command

namespace ViveProofs.Packages.Codec.Text
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Diagnostics.Editor (Returned)
open Vive.Compiler.Package (command RunRequest invokeReference)
namespace Files
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

def attempt (action : IO PUnit) : IO UInt32 := do
  try action; return 0
  catch e => IO.eprintln (toString e); return 1

private def perform (input : String) : IO Json := do
  let r : RunRequest ← fetch input
  let units ← r.packages.mapM fetch
  IO.ofExcept (invokeReference units r.root r.inputs r.entryRanges)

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

def response (r : RunRequest) (us : List Image) := invokeReference us r.root r.inputs r.entryRanges

theorem run_iff (input output : String) :
    Returned (command ["run",input,output]) u 0 v ↔
    ∃ req docs reply mid, Captured RunRequest.packages input u req docs mid ∧
      applyTo response req docs = .ok reply ∧ Returned (IO.FS.writeFile output reply.compress) mid () v := by
  rw [command_eq,attempted]
  constructor
  · intro done
    obtain ⟨reply,mid,sent,writes⟩ := Returned.then_.mp done
    obtain ⟨_,_,out,finish⟩ := Returned.then_.mp writes
    obtain ⟨_,rfl⟩ := Returned.given.mp finish
    obtain ⟨req,ds,h,result⟩ := (processing RunRequest.packages response input).mp sent
    exact ⟨req,ds,reply,mid,h,result,out⟩
  · rintro ⟨req,ds,reply,mid,h,result,out⟩
    have first := (processing RunRequest.packages response input).mpr ⟨req,ds,h,result⟩
    exact Returned.then_.mpr ⟨reply,mid,first,Returned.then_.mpr ⟨_,v,out,rfl⟩⟩

theorem result (r : RunRequest) (inputs : Select.Supplies us) (checked : Batch archive us docs) :
    applyTo response r docs = response r us := by
  have decoded : docs.mapM read = reopen us := checked.trans (reopen_image us).symm
  unfold applyTo; rw [decoded]
  exact Select.reference_call inputs _

/-- When the captured texts certify the issued images, successful
    execution is equivalent to the direct Reference result and its
    completed write. This includes execution from the public command. -/
theorem run_issued (inputs : Select.Supplies us) (files : Captured RunRequest.packages input u r docs mid)
    (checked : (certifyAll archive us docs).isOk) :
    Returned (command ["run",input,output]) u 0 v ↔
    ∃ reply, invokeReference us r.root r.inputs r.entryRanges = .ok reply ∧
      Returned (IO.FS.writeFile output reply.compress) mid () v := by
  have eq := result r inputs ((certifyAll_iff ..).mp checked)
  rw [run_iff]
  constructor
  · rintro ⟨req,ds,reply,t,got,loaded,written⟩
    obtain ⟨rfl,rfl,rfl⟩ := files.unique got
    rw [eq] at loaded
    exact ⟨reply,loaded,written⟩
  · rintro ⟨reply,ran,send⟩
    exact ⟨r,docs,reply,mid,files,eq.trans ran,send⟩

end Files

end ViveProofs.Packages.Codec.Text
