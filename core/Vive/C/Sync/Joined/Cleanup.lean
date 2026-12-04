-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Replies

/-! The four parent releases after the launch gate. Each clone and each original handle is consumed, on both launch outcomes. The eventual public result comes from the selected path before cleanup. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Library
open Runtime (Installed Profiles driver)
open Scheduled (Note)
variable {p : Core.Checked} {q : Core.CheckedProc} {lib : Installed text}
variable {pt : Point} {s : State}

def retired (t k : UInt64) := [dropped k,dropped k,dropped t,dropped t]

structure Cleanup (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) (res : Cell) where
  first_ : Visit p q pt .release
  other : Visit p q (first_.next true) .release
  child : Visit p q (other.next true) .releaseToken
  root : Visit p q (child.next true) .releaseToken
  done_ : Finish p q (root.next true) true #[res]

def cleanup? (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) (res : Cell) : Option (Cleanup p q pt res) := do
  let a ← visit? p q pt .release
  let b ← visit? p q (a.next true) .release
  let x ← visit? p q (b.next true) .releaseToken
  let y ← visit? p q (x.next true) .releaseToken
  let end_ ← finish? p q (y.next true) true #[res]
  return ⟨a,b,x,y,end_.down⟩

theorem Cleanup.ran (v : Cleanup p q pt res) (profile : Profiles p) (ran : run (driver lib e) p q pt s log tag slots) :
    log = retired s.token s.count ∧ tag = true ∧ Prefix ((env s).slots #[res]) slots := by
  obtain ⟨_,rfl,a⟩ := v.first_.sent profile ran rfl
  obtain ⟨_,rfl,b⟩ := v.other.sent profile a rfl
  obtain ⟨_,rfl,x⟩ := v.child.sent profile b rfl
  obtain ⟨_,rfl,y⟩ := v.root.sent profile x rfl
  obtain ⟨rfl,done_⟩ := finished v.done_ y
  exact ⟨rfl,done_⟩

end Vive.C.Sync.Joined
