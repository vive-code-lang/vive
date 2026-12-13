-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Files
import Vive.Compiler.Package.Command

namespace ViveProofs.Packages.Codec.Text
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Diagnostics.Editor (Returned)
namespace Files
variable {α β : Type} [FromJson α]

/-- A successful request read and the subsequent reads of its
    package files, in the order specified by that request. -/
def Captured (paths : α → List String) (input : String) (u : IO.RealWorld) (req : α) (docs : List String) (v : IO.RealWorld) :=
  ∃ text mid, Returned (contents input) u text mid ∧ read text = .ok req ∧ Returned ((paths req).mapM contents) mid docs v

theorem Captured.unique {paths : α → List String} (h : Captured paths input u r ds v) (k : Captured paths input u t es w) :
    r = t ∧ ds = es ∧ v = w := by
  obtain ⟨_,_,a,p,b⟩ := h
  obtain ⟨_,_,x,q,y⟩ := k
  cases a.symm.trans x
  cases p.symm.trans q
  cases b.symm.trans y
  exact ⟨rfl,rfl,rfl⟩

open Vive.Compiler.Package (readImage decodeImage)

private theorem decoded (j : Json) (x : α) :
    Returned (decodeImage j) u x v ↔ Returned (IO.ofExcept (fromJson? j)) u x v := by
  unfold decodeImage Vive.Compiler.Package.decodeImage?
  cases fromJson? (α := α) j <;> simp [Except.mapError]

private theorem imageReads (paths : List String) (xs : List Image) :
    Returned (paths.mapM readImage) u xs v ↔ Returned (paths.mapM fetch) u xs v := by
  letI : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))
  induction paths generalizing xs u v with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mapM_cons, Returned.then_, ih, readImage, fetch, decoded]

theorem images (paths : List String) (xs : List Image) :
    Returned (paths.mapM readImage) u xs v ↔
      ∃ docs, Returned (paths.mapM contents) u docs v ∧ docs.mapM read = .ok xs :=
  (imageReads paths xs).trans (all paths xs)

def process (paths : α → List String) (f : α → List Image → Result β) (input : String) : IO β := do
  let req ← fetch input
  let units ← (paths req).mapM readImage
  IO.ofExcept (f req units)

def applyTo (f : α → List Image → Result β) (r : α) (docs : List String) : Result β := docs.mapM read >>= f r

theorem processing (paths : α → List String) (f : α → List Image → Result β) (input : String) :
    Returned (process paths f input) u reply v ↔ ∃ req docs, Captured paths input u req docs v ∧ applyTo f req docs = .ok reply := by
  constructor
  · intro success
    obtain ⟨req,_,got,more⟩ := Returned.then_.mp success
    obtain ⟨units,_,files,finish⟩ := Returned.then_.mp more
    obtain ⟨sent,rfl⟩ := Returned.lifted.mp finish
    obtain ⟨d,one,left⟩ := (file _).mp got
    obtain ⟨ds,many,right⟩ := (images _ _).mp files
    refine ⟨req,ds,⟨d,_,one,left,many⟩,?_⟩
    unfold applyTo; rw [right];exact sent
  · rintro ⟨req,docs,⟨d,mid,get,ran,all_⟩,yes⟩
    obtain ⟨units,us,reply⟩ := Result.bind_ok yes
    exact Returned.then_.mpr ⟨req,mid,(file _).mpr ⟨d,get,ran⟩,Returned.then_.mpr
      ⟨units,v,(images _ _).mpr ⟨docs,all_,us⟩,Returned.lifted.mpr ⟨reply,rfl⟩⟩⟩
end Files

end ViveProofs.Packages.Codec.Text
