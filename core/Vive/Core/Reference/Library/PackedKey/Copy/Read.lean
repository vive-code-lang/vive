-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Proof
import Vive.Core.Reference.Library.PackedKey.Copy.Move
import Vive.Core.Reference.Library.PackedKey.Copy.Fragments
import Vive.Core.Reference.Library.Adapter.Contract
import Vive.Core.Reference.Library.Adapter.Forward

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter

private def reader (p : Checked) (s : tree.Leaf) : Reader (world s) p :=
  {Formula.reader p env tree s with
   worker:=fragments p s
   primitive:=fun op f m => match op with
    | .load dst src_ arg=>load s f m dst src_ arg
    | .store dst arg v=>update s f m dst arg v
    | other=>structured? (fun (r : Given s)=>symbols r.val) other f m}
def paths (p : Checked) : Flow.Flexible scheme p where
  all:=tree.leaves.attach
  covers:=by intro k;simp
  reader:=reader p
  sound:=sound

private theorem initial (x : Input) (h : VacantLocals q 49) :
    scheme.invariant.state (node (first x))=⟨0,entrySlots q (x.args x.dest),x.mem⟩ := by
  rw [state]
  have op : site (route (first x))=⟨0,(row .dest).enter 49,0⟩ := by
    simp only [route,first];split <;>rfl
  rw [op]
  change Flow.Site.mk 0 ((values (first x)).slots ((row .dest).enter 49)) x.mem=_
  rw [Env.enter _ _ h];rfl

def certify? (p : Checked) (q : CheckedProc) : Option (Implementation Input.spec p q) := do
  if h : VacantLocals q 49 then
    let c ← (paths p).certify? q
    return c.implementation h 5 fun x => by
      refine ⟨node (first x),rfl,rfl,?_,rfl⟩
      rw [initial x h,entry_vacant_locals h]; rfl
  none
def rule := Raw.rule "Vive.Core.Reference.Library.PackedKey.Copy.Input.spec"
  "Two packed keys with exactly ceil(byte count / 8) words each"
  "Copies the selected source bytes into the destination interval. Zero padding stays zero on padded inputs"
  "Refuses an out-of-bounds source or destination without changing either key"
  "Preserves other destination bytes, its length and owner identity, the source and memory"
  "complete words copied after the leading fragment, including an eligible padded final word"
  Input.spec (Forward.read? 5 (fun _=>⟨rfl,rfl⟩) certify?)
end Vive.Core.Reference.Library.PackedKey.Copy
