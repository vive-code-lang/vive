-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Apply.Loop

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Install

open Stable (Table index normalize loadIndex storeIndex)
open Stable.Apply (Reach Loop Finished Stage)

def code : List Instr :=
  [.step (.set 3 (.lit 0)) 1 1,
   .step (.cmp .lt (.reg 3) (.reg 2)) 2 12,
   .step (.set 4 (.reg 3)) 3 3,
   .step (.load 5 1 (.reg 4)) 4 13,
   .step (.cmp .eq (.reg 5) (.reg 3)) 9 5,
   .step (.swap 0 (.reg 4) (.reg 5)) 6 13,
   .step (.store 1 (.reg 4) (.reg 4)) 7 13,
   .step (.set 4 (.reg 5)) 8 8,
   .jump 3,
   .step (.store 1 (.reg 4) (.reg 4)) 10 13,
   .step (.bin .add 3 (.reg 3) (.lit 1)) 11 11,
   .jump 1,
   .ret true,
   .ret false]

abbrev Certificate (q : CheckedProc) := Body q code 3

def args (w : Window) (data : Storage) (id_ : Nat) (xs : Table) : Slots :=
  #[w.root data,some (.owner id_ xs),reg w.n]

def regs (w : Window) (data : Storage) (id_ : Nat) (xs : Table) (first : Nat) (cur last : Option Value) : Slots :=
  #[w.root data,some (.owner id_ xs),reg w.n,reg first,cur,last]

def scan (q : CheckedProc) (w : Window) (data : Storage) (id_ : Nat) (xs : Table) (first : Nat)
    (cur last : Option Value) : Machine.Frame := ⟨q,1,regs w data id_ xs first cur last⟩

def follow (q : CheckedProc) (w : Window) (data : Storage) (id_ : Nat) (xs : Table) (first i : Nat)
    (last : Option Value) : Machine.Frame := ⟨q,3,regs w data id_ xs first (reg i) last⟩

def frame (q : CheckedProc) (w : Window) (ys : Storage) (id_ : Nat) (xs : Table) (first : Nat) :
    Stage → Machine.Frame
  | .outer cur last => scan q w ys id_ xs first cur last
  | .inner i last => follow q w ys id_ xs first i last

end Install

end ViveProofs.Libraries.Resident.KeySort
