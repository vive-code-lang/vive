-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Prefix.Model
import Vive.Core.Reference.Library.Adapter.Contract

namespace Vive.Core.Reference.Library.PackedKey.Prefix
open Adapter
abbrev Slot := Symbol F Part
private def reg (f : F) : Slot := .word (.ref f)
private def row (v : Slot) := #[.object (.ref (.tuple [.atom (),.word (.ref size)])),reg index,reg stop,v]
private def source (v : Slot) := #[.object (.ref (.atom ())),reg index,reg count,v]
private def pattern (s : Option Bool) : Pattern F Part :=
  ⟨row .vacant,s.isSome,row (s.elim .vacant fun b => reg (result b)),0⟩

private theorem meaning (s : tree.Leaf) (x : Given s) :
    (pattern s.out).eval (world s x)=x.val.spec := by
  rw [route x]
  unfold Input.spec
  by_cases h : x.val.valid
  · rw [if_pos h,decide_eq_true h,if_pos h,←read _ h];rfl
  · rw [if_neg h,decide_eq_false h,if_neg h];rfl

private def worker (p : Checked) (s : tree.Leaf) : Summarize (world s) p := fun q f m => do
  if h : s.out.isSome ∧ f=source .vacant then
    let c ← Span.certify? p q
    return ⟨true,source (reg raw),m,c.cost,false,fun x => by
      have ok := ready x h.1
      let w := x.val.span ok
      have eq : (world s x).slots (source (reg raw))=w.args (word w.value) := by
        change w.args (word x.val.raw)=_
        rw [Input.raw,dif_pos ok]
      unfold entry;dsimp only
      rw [h.2,eq]
      exact c.executes w,by intro no;contradiction⟩
  none

def paths (p : Checked) : Cases Input.spec tree.Leaf F Part p :=
  ⟨tree.leaves.attach,by intro s;simp,Formula.choose tree values,world,fun s=>pattern s.out,meaning,
   fun s=>{Formula.reader p values tree s with
     primitive:=structured? (fun (x : Given s) => symbols x.val)
     worker:=worker p s}⟩
def certify? (p : Checked) (q : CheckedProc) := (paths p).certify? q

def rule := Adapter.Raw.rule "Vive.Core.Reference.Library.PackedKey.Prefix.Input.spec"
  "A packed key with exactly ceil(byte count / 8) words"
  "Returns the first eight bytes of the selected interval in big-endian order, zero-padded on the right"
  "Refuses an empty, reversed or out-of-range interval"
  "Preserves the key and memory" "constant" Input.spec certify?
end Vive.Core.Reference.Library.PackedKey.Prefix
