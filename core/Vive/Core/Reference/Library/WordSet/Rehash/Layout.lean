-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Slots

/-! Render a loop frame from the abstract input and
    accumulator. Scratch registers are supplied by the
    preceding selected segment. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash
variable {K : Type} [Key K]

open Adapter
open WordDeque (Image)
def layout (d : Bool) (r : Input K) (s : Slots) (row cells dir : Value) (i j : UInt64) (mem : Memory) : Flow.Site Slots Memory :=
  ⟨pc d,frame d (fun n => s[n]!) (some row) (some r.t.dir.owner) (word (mask r.t.cap)) (word r.t.top.toUInt64)
    (word (r.t.links vacant)) (word r.cap.toUInt64) (some cells) (some dir) (word (mask r.cap))
    (word (dirs r.cap).toUInt64) (word i) (word j),mem⟩
private theorem render (d : Bool) (r : Input K) (t : Table K) (row : Image K) (i k s m) (source rows directory : Obj)
    (a b : Number Mark) (n) (saved : Slots) :
    let e := vars r t row i k s m
    (mid d source rows directory (.word a) (.word b) n).eval (e.withSaved saved)=
      layout d r saved (e.object source) (e.object rows) (e.object directory) (e.number a) (e.number b) (m n) := by
  cases d <;> simp only [Flow.Site.eval,mid,layout,frame,Env.slots,List.map_toArray,List.map_cons,List.map_nil] <;> rfl

theorem state (x : Cursor d K) : (scheme K).invariant.state (visit x) =
    layout d x.src x.saved x.orig.storage x.acc.row.storage x.acc.dir.owner x.i.toUInt64 x.acc.top.toUInt64 (x.src.staged d) := by
  rw [next_state]
  exact render d x.src x.acc x.orig x.i x.key x.saved (local_ x).memory .src .cells .dir (.ref .i) (.ref .j) 0 x.saved

theorem setup (x : Input K) (d) (s) :
    (mid d (if d then .src else .old) .cells .dir zero zero 2).eval ((pre x d).withSaved s) =
      layout d x s (if d then x.t.row.extend x.cap else x.t.row).storage
        (x.first d).row.storage (x.first d).dir.owner 0 0 (x.staged d) := by
  have h := render d x (x.first d) (x.t.row.extend x.cap) 0 default #[] (pre x d).memory
    (if d then .src else .old) .cells .dir (.lit 0) (.lit 0) 2 s
  cases d <;> exact h

theorem nextGap (x : Cursor false K) (s) :
    (mid false .src .cells .dir (reg .inc) (reg .j) 0).eval ((local_ x).withSaved s) =
      layout false x.src s x.orig.storage x.acc.row.storage x.acc.dir.owner (encode x.i) x.acc.top.toUInt64 (x.src.staged false) :=
  render false x.src x.acc x.orig x.i x.key x.saved (local_ x).memory .src .cells .dir (.ref .inc) (.ref .j) 0 s

theorem nextKey (x : Cursor d K) (s) :
    (mid d (if d then .src else .taken) .put .meta (reg .inc) (reg .add) 0).eval ((local_ x).withSaved s) =
      layout d x.src s (if d then x.orig else x.orig.take x.i).storage
        (x.acc.row.put x.acc.top x.key).storage (Supply.prepend x.acc x.key).owner
        (encode x.i) (encode x.acc.top) (x.src.staged d) := by
  have h := render d x.src x.acc x.orig x.i x.key x.saved (local_ x).memory
    (if d then .src else .taken) .put .meta (.ref .inc) (.ref .add) 0 s
  cases d <;> exact h

end Vive.Core.Reference.Library.WordSet.Rehash
