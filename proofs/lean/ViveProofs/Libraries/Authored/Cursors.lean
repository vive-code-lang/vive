-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Cursors

/-! A client can fork the opened byte interval, perform arbitrary
    front and back reads and peeks, then publish the trial. Failed
    operations and peeks have zero effect on either endpoint. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Cursors
open Reference.Library.ByteCursor
variable (lib : Inventory files)
def octets := [Ty.named "Octets" []]
structure Family where
  begin_ : Worker lib "byte_cursor_open" [] (Catalog.Cursors.create false)
  fork_ : Worker lib "cursor_fork" octets Catalog.Cursors.duplicate
  commit_ : Worker lib "cursor_commit" octets Catalog.Cursors.publish
  size : Worker lib "cursor_len" octets Catalog.Cursors.distance
  steps : (back move : Bool) → Worker lib (Catalog.Cursors.name back move) [] (Catalog.Cursors.byte back move)
def certify : Result (Family lib) := do
  let initial ← Worker.read lib "byte_cursor_open" [] _
  let fork ← Worker.read lib "cursor_fork" octets _
  let commit ← Worker.read lib "cursor_commit" octets _
  let size ← Worker.read lib "cursor_len" octets _
  let steps ← Worker.both fun back => Worker.both fun move =>
    Worker.read lib (Catalog.Cursors.name back move) [] (Catalog.Cursors.byte back move)
  return ⟨initial,fork,commit,size,steps⟩

variable {lib}
def Runs (c : Family lib) (s : State) : List Command → Prop
  | [] => True
  | e::es => (c.steps e.back e.move).runs (e.packet s) ∧ Runs c (e.next s) es
theorem executes (c : Family lib) (s : State) (es : List Command) : Runs c s es := by
  induction es generalizing s with
  | nil => trivial
  | cons e es ih => exact ⟨(c.steps e.back e.move).executes (e.request s),ih _⟩

structure History (c : Family lib) (s : State) (es : List Command) : Prop where
  initial : c.begin_.runs (s.call (s.fields none) true (s.fields s.range.slot))
  forked : c.fork_.runs (fork s)
  commands : Runs c s es
  committed : c.commit_.runs (publish s (final s es).range)
  size : c.size.runs (count (final s es))
  positions : Interval.Motion s.range (final s es).range (consumed false s es) (consumed true s es)

theorem Family.trial (c : Family lib) (s : State) (ok : s.valid) (es : List Command) : History c s es := by
  have first := c.begin_.executes s
  change c.begin_.runs (initial false s) at first
  simp only [initial,ok,decide_true,↓reduceIte] at first
  have last := c.commit_.executes (Trial.mk s (final s es).range)
  change c.commit_.runs (commit ⟨s,(final s es).range⟩) at last
  rw [can_commit s ok] at last
  exact ⟨first,c.fork_.executes s,executes c s es,last,c.size.executes _,(trajectory s ok es).2⟩
end Cursors

end ViveProofs.Libraries.Authored
