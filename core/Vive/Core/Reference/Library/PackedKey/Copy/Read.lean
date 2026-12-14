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

private theorem initial (x : Input) (h : VacantLocals q 52) :
    scheme.invariant.state (node (first x))=⟨0,entrySlots q (x.args x.dest),x.mem⟩ := by
  rw [state]
  have op : site (route (first x))=⟨0,(row .dest).enter 52,0⟩ := by
    simp only [route,first];split <;>rfl
  rw [op]
  change Flow.Site.mk 0 ((values (first x)).slots ((row .dest).enter 52)) x.mem=_
  rw [Env.enter _ _ h];rfl

private def worker (h : VacantLocals q 52) (c : Flow.Proof scheme.invariant p q) :
    Implementation Input.spec p q where
  cost:=⟨c.rate*5,c.rate⟩
  executes x:=by
    have run := c.runs (node (first x))
    unfold Flow.Invariant.run at run
    rw [initial x h] at run
    change x.spec.runs p q (c.rate*5+c.rate*x.groups)
    rw [show c.rate*5+c.rate*x.groups=c.rate*(x.groups+5) by rw [Nat.mul_add,Nat.add_comm]]
    exact run

def certify? (p : Checked) (q : CheckedProc) :=
  if h : VacantLocals q 52 then ((paths p).certify? q).map (worker h) else none
def rule := Raw.rule "Vive.Core.Reference.Library.PackedKey.Copy.Input.spec"
  "Two packed keys with exactly ceil(byte count / 8) words each"
  "Copies the selected source bytes into the destination interval. Zero padding stays zero on padded inputs"
  "Refuses an out-of-bounds source or destination without changing either key"
  "Preserves other destination bytes, its length and owner identity, the source and memory"
  "complete words copied after the leading fragment, including an eligible padded final word"
  Input.spec (Forward.read? 5 (fun _=>⟨rfl,rfl⟩) certify?)
end Vive.Core.Reference.Library.PackedKey.Copy
