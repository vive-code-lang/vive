-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Rendering

namespace ViveProofs.Packages.Codec.Text
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (command emit writeNative renderRequest NativeFiles)
open Diagnostics.Editor (Returned)
namespace Files
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

private theorem emit_eq (input output : String) : command ["emit",input,output] = attempt (discard (emit input output)) := by
  simp only [command,attempt,bind_pure]
  congr 2
  change (discard (emit input output) >>= pure) = _
  simp only [bind_pure]

private theorem exists_unit (p : PUnit → Prop) : (∃ x, p x) ↔ p () :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨(),h⟩⟩

theorem publish_iff (path : String) (p : NativeFiles) :
    Returned (writeNative path p) u () v ↔
      ∃ a b, Returned (IO.FS.writeFile path p.code) u () a ∧
        Returned (IO.FS.writeFile (path ++ ".remarks") (Vive.JsonOutput.document (toJson p.remarks))) a () b ∧
        match p.header with
        | none => b = v
        | some text => Returned (IO.FS.writeFile (path ++ ".h") text) b () v := by
  unfold writeNative
  simp only [Returned.then_, exists_unit]
  cases h : p.header <;> simp [h, Returned.given, and_assoc, exists_and_left] <;> rfl

private theorem discarded (f : IO α) : Returned (discard f) u () v ↔ ∃ r, Returned f u r v := by
  change Returned (f >>= fun _ => pure ()) u () v ↔ _
  rw [Returned.then_]
  simp

theorem emit_iff (input output : String) :
    Returned (command ["emit",input,output]) u 0 v ↔
    ∃ doc files mid, Returned (contents input) u doc mid ∧
      rendered doc = .ok files ∧ Returned (writeNative output files) mid () v := by
  rw [emit_eq,attempted,discarded]
  unfold emit Vive.JsonInput.readFile
  simp only [Returned.then_,Returned.lifted]
  constructor
  · rintro ⟨_,j,s,⟨doc,_,get,parse,rfl⟩,⟨files,split⟩,_,⟨product,rfl⟩,_,_,out,finish⟩
    obtain ⟨_,rfl⟩ := Returned.given.mp finish
    refine ⟨doc,files,_,get,?_,out⟩
    simp [rendered,bind,Except.bind,Except.map,parse,product]
  · rintro ⟨doc,files,s,get,ok,out⟩
    cases parse : Vive.JsonInput.parse doc with
    | error e => simp [rendered,bind,Except.bind,Except.map,parse] at ok
    | ok j =>
      cases h : renderRequest j with
      | error e => simp [rendered,bind,Except.bind,Except.map,parse,h] at ok
      | ok pair =>
        rcases pair with ⟨p,b⟩
        simp [rendered,bind,Except.bind,Except.map,parse,h] at ok
        cases ok
        exact ⟨_,j,s,⟨doc,s,get,parse,rfl⟩,(_,b),s,⟨h,rfl⟩,_,v,out,rfl⟩

theorem emission (get : Returned (contents input) u doc mid) (result : rendered doc = data) :
    Returned (command ["emit",input,output]) u 0 v ↔
      ∃ files, data = .ok files ∧ Returned (writeNative output files) mid () v := by
  rw [emit_iff]
  constructor
  · rintro ⟨_,p,_,captured,ok,saved⟩
    cases get.symm.trans captured
    exact ⟨p,result.symm.trans ok,saved⟩
  · rintro ⟨p,ok,saved⟩
    exact ⟨doc,p,mid,get,result.trans ok,saved⟩

open Vive.Compiler.Package (render renderState NativeProduct)

theorem emit_issued (get : Returned (contents input) u doc mid) (ok : (certify native r doc).isOk) :
    Returned (command ["emit",input,output]) u 0 v ↔
      ∃ p, (render (recipe r)).map NativeProduct.files = .ok p ∧ Returned (writeNative output p) mid () v :=
  emission get (one ok)

theorem emit_group (get : Returned (contents input) u doc mid) (ok : (certify group rs doc).isOk) :
    Returned (command ["emit",input,output]) u 0 v ↔
      ∃ p, renderState (rs.map recipe) = .ok p ∧ Returned (writeNative output p) mid () v :=
  emission get (grouped ok)

end Files

end ViveProofs.Packages.Codec.Text
