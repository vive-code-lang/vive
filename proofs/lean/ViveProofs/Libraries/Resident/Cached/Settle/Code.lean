-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Model.Replies

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Settle

def code (method_ : String) : List Instr :=
  [.step (.set 5 (.lit 1)) 1 1,
   .step (.take 0 2) 2 7,
   .step (.unpack 2 [3, 4]) 3 3,
   .step (.drop 4) 4 4,
   .step (.call method_ [] [1, 3] []) 1 5,
   .step (.set 5 (.lit 0)) 6 6,
   .jump 1,
   .step (.releaseEmpty 0) 8 1,
   .step (.cmp .eq (.reg 5) (.lit 1)) 9 10,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  method_ : Target p
  body : Body q (code method_.name) 4

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 4
  return ⟨t,(← body? q (code t.name) 4).down⟩

def call (policy : Value) (v : Option Value) := #[ref policy,v]

def Instance (p : Checked) (q : CheckedProc) (pol : RunPolicy) (policy : Value) (projection : StructuralKeys.Plan)
    (spec : SettleSpec) := ∀ k m, projection.Ready k → ∃ fuel ok after,
      Returns p pol fuel (Machine.frame q (call policy (some k))) m ok (call policy none) after ∧ spec k m ok after

def args (cap : Nat) (policy : Value) (xs : Option Storage) := #[xs.map (Value.buffer cap),ref policy]
def bit (accept : Bool) : UInt64 := if accept then 1 else 0
def base (cap : Nat) (policy : Value) (xs : Storage) :=
  (Bank.empty.set 0 (some (.buffer cap xs))).set 1 (ref policy)
def state (cap : Nat) (policy : Value) (xs : Storage) (yes : Bool) := (base cap policy xs).put 5 (bit yes)

def result (cap : Nat) (policy : Value) (spec : SettleSpec) (xs : Storage) (m : Memory) (yes : Bool) : Post :=
  fun ok fields after => ∃ rs, ok = (yes && rs.all id) ∧ fields = args cap policy none ∧ Replies cap spec xs m rs after

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 6

theorem take {xs : Storage} (site : q.code[pc]? = some (.step (.take src dst) y z))
    (read : liveAt (packed n s) src = .ok (.buffer cap (xs.push item)))
    (next : At p pol q n y m ((Bank.set s src (some (.buffer cap xs))).set dst (some item)) P) :
    At p pol q n pc m s P := by
  refine At.advance site (ok := true) ?_ next
  simp [runOp,read,readBuffer,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

end Settle

end ViveProofs.Libraries.Resident.Cached
