-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project
import ViveProofs.Text.Prefix

/-! Raw manifest paths and package-qualified labels retain their own meanings even when they have the same spelling. -/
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
  cases addr with
  | token col => exact ⟨s!"{line}:{col}: {why}",by intro f; simp [render,String.append_assoc];rfl⟩
  | row => exact ⟨s!"{line}: {why}",by intro f; simp [render,String.append_assoc];rfl⟩
  | declaration => exact ⟨s!" line {line}: {why}",by intro f; simp [render,String.append_assoc];rfl⟩

theorem qualified_path (r : SourceRequest) (disk : String) :
    Project.onDisk r (r.identity ++ "/" ++ disk) = (FilePath.mk r.directory / disk).toString := by
  have width : r.identity.length + 1 = (r.identity ++ "/").length := by rw [String.length_append]; rfl
  unfold Project.onDisk
  rw [if_pos (starts ..),width,dropped]

theorem relative_path (r : SourceRequest) (disk : String) (raw : ¬disk.startsWith (r.identity ++ "/")) :
    Project.onDisk r disk = (FilePath.mk r.directory / disk).toString := by
  unfold Project.onDisk
  rw [if_neg raw]

private theorem longer {disk key : String} (prefix_ : disk.startsWith key) (tail : String) : (disk ++ tail).startsWith key := by
  obtain ⟨xs,eq⟩ := (Text.startsWith_iff ..).mp prefix_
  change disk.data = key.data ++ xs at eq
  exact (Text.startsWith_iff ..).mpr ⟨xs ++ tail.toList,by simp [eq]⟩

theorem standard_label (r : SourceRequest) (root : FilePath) (e : IO.Error) : r.logicalIssue root false e = e := by
  cases e <;> rfl

/-- A manifest spelling which begins with the package's own qualifier
    is anchored at the real package root during the logical phase.
    The identical spelling in a Core diagnostic resolves through
    `qualified_path`. -/
theorem lexical_path {r : SourceRequest} (member : disk ∈ r.logicalFiles) (relative : ¬(FilePath.mk disk).isAbsolute)
    (prefix_ : disk.startsWith (r.identity ++ "/")) :
    r.logicalIssue root true (.userError (render (some disk) line addr why)) =
      .userError (render (some (root.toString ++ "/" ++ disk)) line addr why) := by
  obtain ⟨tail,fmt⟩ := suffix line addr why
  rw [fmt,fmt]
  have owned := longer (longer prefix_ ":") tail
  have claimed : r.logicalFiles.any (fun f => !(FilePath.mk f).isAbsolute && (disk ++ ":" ++ tail).startsWith (f ++ ":")) :=
    List.any_eq_true.mpr ⟨disk,member,by simp [relative,starts]⟩
  simp only [SourceRequest.logicalIssue,owned,claimed,Bool.and_true,↓reduceIte]
  rw [String.append_assoc,String.append_assoc]
  simp only [String.append_assoc]

theorem local_claim {r : SourceRequest} (mem : disk ∈ r.logicalFiles) :
    disk ∈ Project.locations r active ∧ Project.documentKey r disk ∈ Project.locations r active ∧
      (FilePath.mk r.directory / disk).toString ∈ Project.locations r active := by
  unfold Project.locations
  simp only [List.mem_flatMap]
  repeat' apply And.intro
  all_goals exact ⟨disk,by simp [mem],by simp⟩

end Projects

end ViveProofs.Diagnostics.Editor
