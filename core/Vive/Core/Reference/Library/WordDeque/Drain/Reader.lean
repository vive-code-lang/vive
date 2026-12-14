-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Open
import Vive.Core.Reference.Library.WordDeque.Drain.Dispose.Reader

/-! Select a proof for each declared drain method. Open and
    finish move one owner into a tagged result. Release settles
    the backing once after closing the gap. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

namespace Dispose
private def choice_ (b : Bool) : Slot :=
  .object (.tuple [.word (.lit (if b then 1 else 0)),.atom (if b then .original else .ring)])
private def pattern (b : Bool) : Pattern Unit Part := ⟨raw,true,#[.vacant,choice_ b],0⟩

def finishPaths [DecidableEq Instr] (p : Checked) : Cases (finish (α:=α)) Bool Unit Part p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  classify := Read.classify
  world := env false
  pattern := pattern
  meaning b x := by
    cases b
    · simp only [finish,closeResult,if_neg (Read.done x)]; rfl
    · simp only [finish,closeResult,if_pos (Read.live x)]; rfl
  reader b := {worker := closing p b,primitive := structured? (values false)}
def releasePaths [DecidableEq Instr] (p : Checked) : Cases (discard (α:=α)) Bool Unit Part p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  classify := Read.classify
  world := env true
  pattern _ := ⟨acquire .original,true,#[.vacant,zero,zero],3⟩
  meaning _ _ := rfl
  reader b := {worker := disposal p b,primitive := dropping true b}
end Dispose

private def inspect? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) :
    (q : Operation) → Option (Implementation (q.spec (α:=UInt64)) p proc)
  | .create => (Open.paths p).certify? proc
  | .len => Read.length? p proc
  | .next s => Read.next? p proc s (some .pair)
  | .finishEmpty => (Dispose.finishPaths p).certify? proc
  | .release => (Dispose.releasePaths p).certify? proc

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  if h : q.shape proc then (inspect? p proc q).map (Certificate.mk h) else none

end Drain

end Vive.Core.Reference.Library.WordDeque
