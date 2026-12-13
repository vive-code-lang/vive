-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project
import ViveProofs.Text.Prefix

/-! A captured package document recovers its on-disk path from its qualified diagnostic key. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects
open Vive.Editor
open Vive.Compiler.Package (SourceRequest)
open Vive.Surface.Frame.LocatedMessage (Address render)
open _root_.System (FilePath)

theorem starts (a b : String) : (a ++ b).startsWith a :=
  (Text.startsWith_iff ..).mpr ⟨b.toList,by simp⟩

theorem dropped (a b : String) : (a ++ b).drop a.length = b := by
  apply String.ext
  rw [Text.drop_eq]
  exact List.drop_left

theorem suffix (line : Nat) (addr : Address) (why : String) :
    ∃ tail : String, ∀ f : String, render (some f) line addr why = f ++ ":" ++ tail := by
  have text (s : String) : toString s = s := rfl
  cases addr with
  | token col => exact ⟨s!"{line}:{col}: {why}",by intro f; simp [text,render,String.append_assoc]⟩
  | row => exact ⟨s!"{line}: {why}",by intro f; simp [text,render,Vive.Source.lineLocation,String.append_assoc]⟩

theorem qualified_path (r : SourceRequest) (disk : String) :
    Project.onDisk r (r.identity ++ "/" ++ disk) = (FilePath.mk r.directory / disk).toString := by
  have width : r.identity.length + 1 = (r.identity ++ "/").length := by rw [String.length_append]; rfl
  unfold Project.onDisk
  rw [if_pos (starts ..),width,dropped]

theorem relative_path (r : SourceRequest) (disk : String) (raw : ¬disk.startsWith (r.identity ++ "/")) :
    Project.onDisk r disk = (FilePath.mk r.directory / disk).toString := by
  unfold Project.onDisk
  rw [if_neg raw]

theorem document_key (r : SourceRequest) (file disk : String)
    (path : (FilePath.mk r.directory / file).toString = r.directory ++ "/" ++ disk) :
    Project.documentKey r file = r.identity ++ "/" ++ disk ∧
    Project.onDisk r (Project.documentKey r file) = (FilePath.mk r.directory / disk).toString := by
  have width : r.directory.length + 1 = (r.directory ++ "/").length := by rw [String.length_append]; rfl
  have key : Project.documentKey r file = r.identity ++ "/" ++ disk := by
    unfold Project.documentKey
    rw [path,width,dropped]
    rfl
  exact ⟨key,by rw [key,qualified_path]⟩

theorem local_claim {r : SourceRequest} (mem : disk ∈ r.logicalFiles) :
    disk ∈ Project.locations r active ∧ Project.documentKey r disk ∈ Project.locations r active ∧
      (FilePath.mk r.directory / disk).toString ∈ Project.locations r active := by
  unfold Project.locations
  simp only [List.mem_flatMap]
  repeat' apply And.intro
  all_goals exact ⟨disk,by simp [mem],by simp⟩

end Projects

end ViveProofs.Diagnostics.Editor
