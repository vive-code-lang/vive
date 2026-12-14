-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDrain.Open
import Vive.Core.Reference.Library.VectorSplice.Plan
import Vive.Core.Reference.Library.VectorSplice.Install

namespace Vive.Core.Reference.Library.VectorSplice.Open
open Collection.Dense

def code (reserve drain rotate : String) : List Instr :=
  [.step (.set 16 (.reg 1)) 1 1,.step (.set 17 (.reg 2)) 2 2,.step (.len 5 0) 3 3,
   .step (.cmp .le (.reg 1) (.reg 2)) 4 37,.step (.cmp .le (.reg 2) (.reg 5)) 5 37,
   .step (.bin .sub 6 (.reg 2) (.reg 1)) 6 6,.step (.len 7 3) 7 7,
   .step (.cmp .le (.reg 7) (.reg 6)) 10 8,.step (.bin .sub 8 (.reg 7) (.reg 6)) 9 9,
   .step (.call reserve [] [0,8] []) 10 37,
   .step (.cmp .eq (.reg 2) (.reg 5)) 13 11,.step (.cmp .eq (.reg 6) (.lit 0)) 13 12,
   .step (.cmp .lt (.reg 7) (.reg 6)) 13 19,.step (.set 11 (.reg 1)) 14 14,
   .step (.set 10 (.reg 2)) 15 15,.step (.call drain [] [0,11,10,15] []) 16 37,
   .step (.set 12 (.lit 1)) 17 17,.step (.pack 4 [15,3,11,12]) 18 18,.ret true,
   .step (.set 9 (.reg 1)) 20 20,.step (.compactOpen 13 3 (.lit 0)) 21 21,
   .step (.cmp .lt (.reg 9) (.reg 2)) 22 27,.step (.compactNext 13 14) 23 21,
   .step (.exchange 0 (.reg 9) 14) 24 23,.step (.compactKeep 13 14) 25 24,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 26 26,.jump 21,
   .step (.compactNext 13 14) 28 29,.step (.put 0 14) 27 28,.step (.compactClose 3 13) 30 29,
   .step (.len 10 0) 31 31,.step (.call rotate [] [0,17,5,10] []) 32 31,
   .step (.set 11 (.lit 0)) 33 33,.step (.call drain [] [3,11,6,15] []) 34 32,
   .step (.set 12 (.lit 0)) 35 35,.step (.pack 4 [15,0,11,12]) 36 36,.ret true,.ret false]

structure Certificate (p : Checked) (q : CheckedProc) where
  reserve : Worker p (Adapter.Implementation Append.reserve p)
  drain : Worker p (VectorDrain.Begins p)
  rotate : Rotator p
  body : Body q (code reserve.name drain.name rotate.name) 13

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let reserve ← Worker.find? p q 9 (Append.reserve? p)
  let drain ← Worker.find? p q 15 (VectorDrain.Begins.read? p)
  let rotate ← Worker.find? p q 31 (Rearrange.Rotate.Certificate.read? p)
  let body ← body? q (code reserve.name drain.name rotate.name) 13
  return ⟨reserve,drain,rotate,body.down⟩

def local_ (x : Input) (vec donor growth : Option Value)
    (i end_ cut mode cursor item drain : Option Value := none) : Slots :=
  #[vec,word x.first,word x.stop,donor,none,word x.dst.len.toUInt64,word x.width.toUInt64,
    word x.src.len.toUInt64,growth,i,end_,cut,mode,cursor,item,drain,word x.first,word x.stop]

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
