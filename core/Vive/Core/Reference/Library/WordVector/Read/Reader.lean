-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Find.Kernel

/-! A search caller reports the first matching position or its presence.
    Both projections use the same checked worker. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Read
open Adapter

private abbrev Input (s : Bool) := Adapter.Sample (fun r : Request => r.vec.found r.key) s
private inductive Mark where | key | pos
  deriving DecidableEq

private abbrev Slot := Symbol Mark (Payload Mark Unit)
private abbrev Frame := Structured Mark Unit
private def view : Slot := .object (.ref (.atom ()))
private def reg (v : Mark) : Slot := .word (.ref v)
private def lit (n : UInt64) : Slot := .word (.lit n)

private def values (r : Request) : Env Mark Unit where
  scalar
    | .key => r.key
    | .pos => (r.vec.position r.key).toUInt64
  object _ := r.vec.owner
  policy := r.policy
  memory _ := r.mem
  units := r.vec.position r.key
private abbrev environment (r : Request) := (values r).structured
private abbrev env (s : Bool) (x : Input s) := environment x.val

private def reply (tag payload : Slot) : Frame := #[view,reg .key,tag,payload]
private def args := reply .vacant .vacant

private def out (q : Query) (s : Bool) := match q with
  | .find => if s then reply (lit 0) (reg .pos) else reply (lit 1) (lit 0)
  | .contains => reply (lit 0) (lit (if s then 1 else 0))

private theorem output (q : Query) (x : Input s) : (env s x).slots (out q s) = q.output x.val := by
  have eq : x.val.vec.found x.val.key = s := x.property
  cases q <;> cases s <;> simp only [out,Query.output,Query.answer,eq] <;> rfl

private def find (d : Find.Certificate p proc) : Summary (env s) p (entry (env s) proc args) m :=
  ⟨true,out .find s,m,d.cost,false,fun x => by
    have run := d.finds x.val
    rw [←output .find x] at run
    exact run,by intro h; contradiction⟩

def cases_ (p : Checked) (q : Query) : Cases q.call Bool Mark (Payload Mark Unit) p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify r := r.vec.found r.key
  world := env
  pattern s := ⟨args,true,out q s,0⟩
  meaning _ x := by
    unfold Pattern.eval Query.call
    rw [←output q x]
    rfl
  reader s := {
    worker proc f _ := do
      if h : f = args then return h ▸ find (← Find.certify? p proc)
      none
    primitive := structured? (fun x : Input s => values x.val) }

def certify? (p : Checked) (proc : CheckedProc) (q : Query) : Option (Certificate p proc q) := do
  if shape : Shape proc then
    return ⟨shape,← (cases_ p q).certify? proc⟩
  none

end Read

end Vive.Core.Reference.Library.WordVector
