-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Load
import Vive.Core.Reference.Library.PackedKey.Span.Plan

namespace Vive.Core.Reference.Library.PackedKey.Span
open Adapter

def Input.args (x : Input) (out : Option Value) := #[some (Value.reference x.k.data.owner),word x.i,word x.count,out]
def Input.spec (x : Input) : Call := ⟨x.args none,x.mem,x.policy,0,true,x.args (word x.value),x.mem⟩
private def reg (f : F) : Symbol F Unit := .word (.ref f)
private def row (v : Symbol F Unit) := #[.object (),reg index,reg size,v]
private def pattern (b : Bool) : Pattern F Unit := ⟨row .vacant,true,row (reg (value b)),0⟩

private theorem meaning (s : tree.Leaf) (x : Given s) :
    (pattern s.out).eval (world s x)=x.val.spec := by
  unfold Input.spec
  rw [←decoded x];rfl

private theorem load (x : Given b) {f : Template F Unit}
    (source : f.object? src=some ()) (arg_ : f.number? arg=some (.ref pos_))
    (address : eval x.val pos_=idx.toUInt64) (inside : idx<x.val.k.data.cells.size)
    (data : eval x.val ans=x.val.k.data.cells[idx]!) :
    runOp policy ((world b x).slots f) mem (.load dst src arg)=
      .ok ⟨true,(world b x).slots (f.set! dst (reg ans)),mem⟩ := by
  exact loadPacket (world b x) x.val.k.data source rfl arg_ address inside data

private def reader (p : Checked) (s : tree.Leaf) : Reader (world s) p :=
  {Formula.reader p env tree s with primitive:=fun op f m => match op with
    | .load j d i =>
      if src : f.object? d=some () then
        if first : f.number? i=some (.ref slot) then
          some ⟨true,f.set! j (reg (.var .left)),m,fun x => load x src first (pos x.val) x.val.one rfl⟩
        else if second : f.number? i=some (.ref (slot+1)) ∧ s.out then
          some ⟨true,f.set! j (reg (.var .right)),m,fun x => by
            have ok : x.val.two := of_decide_eq_true ((chosen x).symm.trans second.2)
            exact load x src second.1 (next x.val) (x.val.second ok) rfl⟩
        else none
      else none
    | _ => none}

def paths (p : Checked) : Cases Input.spec tree.Leaf F Unit p :=
  ⟨tree.leaves.attach,by intro s;simp,Formula.choose tree env,world,fun s=>pattern s.out,meaning,reader p⟩
def certify? (p : Checked) (q : CheckedProc) := (paths p).certify? q
end Vive.Core.Reference.Library.PackedKey.Span
