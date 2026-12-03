-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Group
import ViveProofs.Renderer.Groups.Entering
import ViveProofs.Renderer.Low

/-! In a group the caller's C frame is exact at every call and receives
    only the child's formals. A leaf can use a different representation
    for private locals without affecting the suspended frames. -/
namespace ViveProofs.Renderer.Groups
open Vive.Core Reference Native
open Vive.C.Scalar
open ScalarC.Group
variable {f : Member p texts} {root : Key} {s : Slots} {store : Store} {pc : Nat}

def view (root : Key) (f : Member p texts) (s : Slots) : Slots :=
  match f.projected? root with
  | none => s
  | some leaf => WordDemand.project leaf.val.demand.mask s

abbrev Cells (root : Key) (f : Member p texts) (store : Store) (s : Slots) := Stored f store (view root f s)

theorem exact_root (f : Member p texts) (eq : f.key = root) : f.projected? root = none := by
  simp [Member.projected?,eq]

/-- A projected certificate has no calls that suspend its frame. -/
theorem exact_call (root : Key) (hit : f.proc.code[pc]? = some (.step (.call name ts args lends) yes no)) :
    f.projected? root = none := by
  cases h : f.projected? root with
  | none => rfl
  | some leaf =>
    obtain ⟨_,bad,_⟩ := leaf.val.demand.reads_at hit
    cases bad

theorem view_size (root : Key) (f : Member p texts) (s : Slots) : (view root f s).size = s.size := by
  unfold view
  split
  · rfl
  · simp [WordDemand.project]

theorem view_at (root : Key) (f : Member p texts) (s : Slots) (formal : i < f.proc.decl.args.length) :
    (view root f s)[i]? = s[i]? := by
  unfold view
  split
  · rfl
  · rename_i leaf _
    exact leaf.val.demand.returned_arg formal

theorem Cells.start (h : Stored f store s) : Cells root f store s := by
  unfold Cells view
  split
  · exact h
  · rename_i leaf _
    exact Low.aligned leaf.val h

theorem Cells.bound (h : Cells root f store s) (var : ScalarC.Workers.binding f.worker i = some v) :
    i < s.size := by
  simpa only [view_size] using Workers.Aligned.bound h var

theorem Cells.full (h : Cells root f store s) (plain : f.projected? root = none) : Stored f store s := by
  simpa only [Cells,view,plain,id_eq] using h

theorem Cells.at_call (h : Cells root f store s) (hit : f.proc.code[pc]? = some (.step (.call name ts args lends) yes no)) :
    Stored f store s := h.full (exact_call root hit)

end ViveProofs.Renderer.Groups
