-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Dense

namespace ViveProofs.Libraries.BTree.Append.Put

open Vive.Core Reference Library IndexedSort

def code : List Instr :=
  [.step (.slen 2 0) 1 1,.step (.sput 0 (.reg 2) 1) 3 2,.jump 0,.ret true]

abbrev Layout (q : CheckedProc) := PLift (Body q code 1)
def inspect (q : CheckedProc) := body? q code 1

theorem worker (g : Layout q) (s : Dense) (ok : s.CanPush k) (val : Value) :
    ∃ n, Returns p pol n (Machine.frame q #[some s.entries,some (.record [k,val])]) m true
      #[some (s.push k val ok).entries,none] m := by
  let data := (s.push k val ok).entries
  let bank := (Bank.empty.set 0 (some s.entries)).set 1 (some (.record [k,val]))
  let b := bank.set 2 (reg s.n)
  let out := (b.set 1 none).set 0 (some data)
  have held : readIndexed (packed 3 b) 0 = .ok (s.n,s.cells) := rfl
  have index : readArg (packed 3 b) (.reg 2) = .ok s.n.toUInt64 := rfl
  have item : liveAt (packed 3 b) 1 = .ok (.record [k,val]) := rfl
  apply Produces.returns
  refine Produces.start g.down (n:=3) (s:=bank) ?_ rfl
  refine At.write (g.down.site 0) 2 s.n.toUInt64 rfl ?_
  refine At.advance (s:=b) (g.down.site 1) (ok:=true) (t:=out) (after:=m) ?_ ?_
  · simp [runOp,held,index,item,UInt64.toNat_ofNat_of_lt' s.fit,s.vacant ok.space,
      out,data,Dense.push,Store.entries,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]
  exact At.finish (g.down.site 3) #[some data,none] rfl ⟨rfl,rfl,rfl⟩

end ViveProofs.Libraries.BTree.Append.Put
