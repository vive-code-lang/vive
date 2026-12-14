-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDrain.Open
import Vive.Core.Reference.Library.VectorSplice.Plan
import Vive.Core.Reference.Library.VectorSplice.Install

namespace Vive.Core.Reference.Library.VectorSplice.Open
open Collection.Dense

def code (reserve drain rotate : String) : List Instr :=
  [.step (.len 5 0) 1 1,
   .step (.cmp .le (.reg 1) (.reg 2)) 2 34,.step (.cmp .le (.reg 2) (.reg 5)) 3 34,
   .step (.bin .sub 6 (.reg 2) (.reg 1)) 4 4,.step (.len 7 3) 5 5,
   .step (.cmp .le (.reg 7) (.reg 6)) 8 6,.step (.bin .sub 8 (.reg 7) (.reg 6)) 7 7,
   .step (.call reserve [] [0,8] []) 8 34,
   .step (.cmp .eq (.reg 2) (.reg 5)) 11 9,.step (.cmp .eq (.reg 6) (.lit 0)) 11 10,
   .step (.cmp .lt (.reg 7) (.reg 6)) 11 16,.step (.set 11 (.reg 1)) 12 12,
   .step (.call drain [] [0,11,2,15] []) 13 34,
   .step (.set 12 (.lit 1)) 14 14,.step (.pack 4 [15,3,11,12]) 15 15,.ret true,
   .step (.set 9 (.reg 1)) 17 17,.step (.compactOpen 13 3 (.lit 0)) 18 18,
   .step (.cmp .lt (.reg 9) (.reg 2)) 19 24,.step (.compactNext 13 14) 20 18,
   .step (.exchange 0 (.reg 9) 14) 21 20,.step (.compactKeep 13 14) 22 21,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 23 23,.jump 18,
   .step (.compactNext 13 14) 25 26,.step (.put 0 14) 24 25,.step (.compactClose 3 13) 27 26,
   .step (.len 10 0) 28 28,.step (.call rotate [] [0,2,5,10] []) 29 28,
   .step (.set 11 (.lit 0)) 30 30,.step (.call drain [] [3,11,6,15] []) 31 29,
   .step (.set 12 (.lit 0)) 32 32,.step (.pack 4 [15,0,11,12]) 33 33,.ret true,.ret false]

structure Certificate (p : Checked) (q : CheckedProc) where
  reserve : Worker p (Adapter.Implementation Append.reserve p)
  drain : Worker p (VectorDrain.Begins p)
  rotate : Rotator p
  body : Body q (code reserve.name drain.name rotate.name) 11

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let reserve ← Worker.find? p q 7 (Append.reserve? p)
  let drain ← Worker.find? p q 12 (VectorDrain.Begins.read? p)
  let rotate ← Worker.find? p q 28 (Rearrange.Rotate.Certificate.read? p)
  let body ← body? q (code reserve.name drain.name rotate.name) 11
  return ⟨reserve,drain,rotate,body.down⟩

def local_ (x : Input) (vec donor growth : Option Value)
    (i end_ cut mode cursor item drain : Option Value := none) : Slots :=
  #[vec,word x.first,word x.stop,donor,none,word x.dst.len.toUInt64,word x.width.toUInt64,
    word x.src.len.toUInt64,growth,i,end_,cut,mode,cursor,item,drain]

def both (x : Input) (cap : Nat) (g : Option Value) :=
  local_ x (owned {x.dst with cap}) (owned x.src) g

def scan (x : Input) (g : Option Value) (i : Nat) (dst kept : List Value) (holes : Nat)
    (rem : List Value) (item : Option Value := none) :=
  local_ x (owned ⟨x.allocation.cap,dst.toArray⟩) none g (word i.toUInt64)
    (cursor:=some (.compact x.src.cap ⟨kept.toArray,holes,rem⟩)) (item:=item)

def sealed (x : Input) (g : Option Value) (dst kept : List Value)
    (n cut : Option Value := none) :=
  local_ x (owned ⟨x.allocation.cap,dst.toArray⟩) (owned ⟨x.src.cap,kept.toArray⟩) g (word x.stop) n cut

theorem width_fits (x : Input) : x.width < UInt64.size :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt64.toNat_lt x.stop)

end Vive.Core.Reference.Library.VectorSplice.Open
