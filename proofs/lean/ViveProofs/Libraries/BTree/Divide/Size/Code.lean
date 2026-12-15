-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Mass
import ViveProofs.Libraries.BTree.Pages.Placed

namespace ViveProofs.Libraries.BTree.Divide.Size

open Vive.Core Reference Library IndexedSort Pages

def code (self : String) : List Instr :=
  [.step (.load 3 0 (.reg 1)) 1 17,
   .step (.bin .add 2 (.reg 2) (.reg 3)) 2 2,
   .step (.bin .add 4 (.reg 1) (.lit 10)) 3 3,
   .step (.load 5 0 (.reg 4)) 4 17,
   .step (.cmp .eq (.reg 5) (.lit 0)) 5 6,
   .ret true,
   .step (.set 6 (.reg 3)) 7 7,
   .step (.set 8 (.lit 0)) 8 8,
   .step (.cmp .le (.reg 8) (.reg 3)) 9 16,
   .step (.set 7 (.reg 8)) 10 10,
   .step (.bin .add 10 (.reg 4) (.reg 8)) 11 11,
   .step (.load 9 0 (.reg 10)) 12 17,
   .step (.call self [] [0, 9, 2] []) 13 17,
   .step (.cmp .lt (.reg 8) (.reg 3)) 14 16,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 15 15,
   .jump 8,
   .ret true,
   .ret false]

abbrev Layout (t : Target p) := Body t.proc (code t.name) 8

def args (v : Arena) (a n : Nat) := #[ref v.table,reg a,reg n]

def counts (p : Checked) (pol : RunPolicy) (t : Target p) (m : Memory) (v : Arena) (x : Part) :=
  ∀ n, ∃ fuel, Returns p pol fuel (Machine.frame t.proc (args v x.addr n)) m true (args v x.addr (n+x.slots.length)) m

def bank (v : Arena) (a n : Nat) (s : Bank) :=
  ((s.set 0 (ref v.table)).set 1 (reg a)).set 2 (reg n)

def base (v : Arena) (a n : Nat) (r : Row) (i : Nat) (s : Bank) :=
  let s := bank v a (n+r.count+mass r i) s
  ((s.set 3 (reg r.count)).set 4 (reg (a+10))).set 8 (reg i)

def post (v : Arena) (a n : Nat) (m : Memory) : Post := fun ok ys after => ok=true ∧ ys=args v a n ∧ after=m

end ViveProofs.Libraries.BTree.Divide.Size
