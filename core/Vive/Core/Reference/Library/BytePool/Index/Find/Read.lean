-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Find.Model
import Vive.Core.Reference.Library.BytePool.Index.Lookup

namespace Vive.Core.Reference.Library.BytePool.Index.Find
open Machine Adapter
private def labels : Lookup Mark Data := ⟨.cells,pool,.query,.mask,.raw,.hash,.cursor,.ordinal⟩

private theorem describes (x : Input b) : labels.Describes cached b (world cached b x) x.val := by
  refine ⟨?_,Nat.le_add_right _ _,rfl,rfl,?_⟩
  · intro h;subst cached;exact Nat.le_add_left _ _
  · unfold Index.spec
    dsimp only
    rw [x.val.indexed,pick x];cases b <;>rfl

private def entry_ := loan (.tuple [.word (.ref .offset),.word (.ref .size),.atom .value])

private theorem borrow (x : Input true) (h : f.object? i=some (.ref (.atom .rows)))
    (a : f.number? ptr=some (.ref .ordinal)) :
    let e := world cached true x
    runOp policy (e.slots f) m (.borrowCell j i ptr) = .ok ⟨true,e.slots (f.set! j entry_),m⟩ := by
  let e := world cached true x
  have hold : liveAt (e.slots f) i = .ok (.reference x.val.pool.rows) := e.held h
  have addr : readArg (e.slots f) ptr = .ok (id_ x.val) := e.arg a
  have row : x.val.pool.entries[(id_ x.val).toNat]?=some (item x.val) := resident x
  change runOp policy (e.slots f) m _ = _
  rw [Pool.borrow _ hold addr,row,Env.put];rfl

private def primitive (cached b : Bool) (op : Op) (f : Template Mark Part) (m) :
    Option (Adapter.Effect (world cached b) op f m) :=
  match b,op with
  | true,.borrowCell j i ptr =>
    if h : f.object? i=some (.ref (.atom .rows)) ∧ f.number? ptr=some (.ref .ordinal) then
      some ⟨true,f.set! j entry_,m,fun x => borrow x h.1 h.2⟩ else none
  | b,op => structured? (env cached b) op f m

/-- The index returns a word. The combined table follows the same probe
    and borrows the payload of the selected row. -/
def query [DecidableEq Instr] (table cached : Bool) (p : Checked) :
    Cases (spec table cached) Bool Mark Part p :=
  ⟨[false,true],by decide,found,world cached,pattern table cached,meaning table cached,fun b =>
    {worker:=labels.worker? p Subtype.val describes,primitive:=primitive cached b}⟩

end Vive.Core.Reference.Library.BytePool.Index.Find
