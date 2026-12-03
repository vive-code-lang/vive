-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Reader

/-! Infer the loop invariant from the prelude and an ordinary backedge.
    Positions retaining a parameter, length, literal or vacancy can be
    named in the invariant. Others carry their exact prior value until
    the next assignment. Every path is checked again with this layout. -/
namespace Vive.Core.Reference.Library.Bytes.Walk.Symbolic
open Adapter

def fixed : Sym → Bool
  | .word (.ref (.param _)) | .word (.lit _) | .object .parent | .vacant | .saved _ => true
  | _ => false

private theorem unchanged (d : Point s) (saved : Slots) (v : Sym) (h : fixed v) :
    ((env d).withSaved saved).value v = (env (Point.start d.req saved)).value v := by
  cases v with
  | vacant | saved _ => rfl
  | object a => cases a <;> first | rfl | contradiction
  | word a =>
    cases a with
    | lit _ => rfl
    | ref f => cases f <;> first | rfl | contradiction

structure Layout where
  pc : Nat
  index : Nat
  base : Frame
  known : ∀ v ∈ base.toList, fixed v

namespace Layout
variable (l : Layout)

def state (pos : Number Mark) := l.base.set! l.index (.word pos)
def inst (r : Request) (i : UInt64) (saved : Slots) :=
  ((env (Point.start r saved)).slots l.base).set! l.index (word i)

theorem atIndex (d : Point s) (n : Number Mark) (saved : Slots) :
    ((env d).withSaved saved).slots (l.state n) = l.inst d.req ((env d).number n) saved := by
  have same : ((env d).withSaved saved).slots l.base = (env (Point.start d.req saved)).slots l.base := by
    apply Array.toList_inj.mp
    simp only [Env.slots,Array.toList_map]
    exact List.map_congr_left fun v member => unchanged d saved v (l.known v member)
  rw [state,Env.put,same]
  cases n <;> rfl

theorem current (d : Point s) :
    (env d).slots (l.state (.ref .offset)) = l.inst d.req d.i.toUInt64 d.saved := l.atIndex d _ d.saved

def entry (l : Layout) (q : CheckedProc) (r : Request) (i : Nat) (saved : Slots) : Machine.Frame :=
  ⟨q,l.pc,l.inst r i.toUInt64 saved⟩

def infer? (p : Checked) (q : CheckedProc) (head index : Nat) : Option Layout := do
  let start ← (reader p none).prelude? q head input
  let trial := start.out.set! index (num .offset)
  let lap ← (reader p (some .next)).segment? q head head trial (again := true)
  let base := start.out.mapIdx fun i v => if fixed v && lap.out[i]? = some v then v else .saved i
  if h : ∀ v ∈ base.toList, fixed v then return ⟨head,index,base,h⟩
  none

end Layout
end Vive.Core.Reference.Library.Bytes.Walk.Symbolic
