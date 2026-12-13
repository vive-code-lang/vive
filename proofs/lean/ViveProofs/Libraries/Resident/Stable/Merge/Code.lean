-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Indices
import ViveProofs.Libraries.Resident.Stable.Model.Merge

namespace ViveProofs.Libraries.Resident.Stable.IndexMerge

open Vive.Core Reference Library IndexedSort

/-- Each comparison reads two original positions. Only the policy
    comparator takes an extra argument and expects a vacant result. -/
structure Reader (policy : Bool) where
  data : Option Value
  extra : Option Value
  order : Order Value
  values : Nat → Value
  n : Nat
  sized : n < UInt64.size
  mayRefuse : Prop

/-- The policy occupies slot 1. Vacating the result adds one instruction
    before the call, so the PCs from the call onward also advance by one. -/
def withPolicy (policy : Bool) (i : Nat) := if policy then i+1 else i

abbrev ordering (w : Reader b) := original w.order w.values

def code (policy : Bool) (cmp : String) : List Instr :=
  let s := withPolicy policy
  let callArgs := if policy then [0,1,11,12,10] else [0,10,11,9]
  [.step (.set (s 6) (.reg (s 3))) 1 1,
   .step (.set (s 7) (.reg (s 4))) 2 2,
   .step (.set (s 8) (.reg (s 3))) 3 3,
   .step (.set (s 9) (.lit 1)) 4 4,
   .step (.cmp .lt (.reg (s 6)) (.reg (s 4))) 5 (s 15),
   .step (.cmp .lt (.reg (s 7)) (.reg (s 5))) 6 (s 10),
   .step (.load (s 10) (s 1) (.reg (s 6))) 7 (s 22),
   .step (.load (s 11) (s 1) (.reg (s 7))) 8 (s 22)] ++
   (if policy then [.step (.drop 10) 9 9] else []) ++
  [.step (.call cmp [] callArgs []) (s 9) (s 22),
   .step (.cmp .le (.reg (s 9)) (.lit 1)) (s 11) (s 17),
   .step (.load (s 10) (s 1) (.reg (s 6))) (s 11) (s 22),
   .step (.store (s 2) (.reg (s 8)) (.reg (s 10))) (s 12) (s 22),
   .step (.bin .add (s 8) (.reg (s 8)) (.lit 1)) (s 13) (s 13),
   .step (.bin .add (s 6) (.reg (s 6)) (.lit 1)) (s 14) (s 14),
   .jump 4,
   .step (.cmp .lt (.reg (s 7)) (.reg (s 5))) (s 16) (s 21),
   .step (.load (s 11) (s 1) (.reg (s 7))) (s 17) (s 22),
   .step (.store (s 2) (.reg (s 8)) (.reg (s 11))) (s 18) (s 22),
   .step (.bin .add (s 8) (.reg (s 8)) (.lit 1)) (s 19) (s 19),
   .step (.bin .add (s 7) (.reg (s 7)) (.lit 1)) (s 20) (s 20),
   .jump 4,.ret true,.ret false]

def Reader.offset (_ : Reader b) := withPolicy b

def Reader.prepend (w : Reader b) (xs : Slots) : Slots :=
  (if b then #[w.data,w.extra] else #[w.data]) ++ xs

def args (w : Reader b) (src dst : Indices) (lo mid hi : Nat) :=
  w.prepend #[src.slot,dst.slot,reg lo,reg mid,reg hi]

def base (w : Reader b) (src dst : Indices) (lo mid hi : Nat) (s : Bank) :=
  let start := (s.set 0 w.data).set 1 w.extra
  let a := ((start.set (w.offset 1) src.slot).set (w.offset 2) dst.slot).set (w.offset 3) (reg lo)
  (a.set (w.offset 4) (reg mid)).set (w.offset 5) (reg hi)

def state (w : Reader b) (src dst : Indices) (lo mid hi i j k : Nat) (r : UInt64) (s : Bank) :=
  let cursors := ((base w src dst lo mid hi s).set (w.offset 6) (reg i)).set (w.offset 7) (reg j)
  (cursors.set (w.offset 8) (reg k)).put (w.offset 9) r

def Reader.call (w : Reader b) (i j : Nat) (r : Option UInt64) :=
  w.prepend #[reg i, reg j, r.map Value.word]

def Reader.reply (w : Reader b) (i j : Nat) : Option UInt64 → Prop
  | none => w.mayRefuse
  | some r => Rank w.order (w.values i) (w.values j) r

def Compares (w : Reader b) (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) :=
  ∀ i j, i < w.n → j < w.n → ∀ prev, ∃ fuel r,
    Returns p pol fuel (Machine.frame q (w.call i j (if b then none else some prev))) m r.isSome
      (w.call i j r) m ∧ w.reply i j r

structure Valid (w : Reader b) (src : Indices) (lo mid hi : Nat) : Prop where
  below : hi ≤ w.n
  input : hi ≤ src.size
  pair : Pair (ordering w) src.map lo mid hi

variable {policy : Bool} {w : Reader policy} {src dst : Indices}

theorem Valid.sized (h : Valid w src lo mid hi) : hi < UInt64.size := Nat.lt_of_le_of_lt h.below w.sized

structure Response (w : Reader b) (dst zs : Indices) (lo hi : Nat) (ok : Bool) : Prop where
  changed : Indices.Changed lo hi dst zs
  run_ : ok = true → Run (ordering w) zs.map lo hi
  refused : ok = false → w.mayRefuse

def result (w : Reader b) (src dst : Indices) (lo mid hi : Nat) (m : Memory) : Post := fun ok out final_ =>
  ∃ ys, out = args w src ys lo mid hi ∧ final_ = m ∧ Response w dst ys lo hi ok

abbrev PC (w : Reader b) (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q (w.offset 12)

theorem prior (h : PC w p pol q at_ m s (result w src ys lo mid hi m)) (up : Indices.Changed lo hi dst ys) :
    PC w p pol q at_ m s (result w src dst lo mid hi m) := by
  apply h.weaken
  intro ok out next r
  obtain ⟨zs,eq,mem,changed,full,refuse_⟩ := r
  exact ⟨zs,eq,mem,up.trans changed,full,refuse_⟩

abbrev Gathering (w : Reader b) (src dst : Indices) := Progress (ordering w) src.map dst.map

def More (w : Reader b) (src : Indices) (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory)
    (lo mid hi k : Nat) := ∀ i j dst, hi ≤ dst.size → Gathering w src dst lo mid hi i j k → ∀ r s,
      PC w p pol q 4 m (state w src dst lo mid hi i j k r s) (result w src dst lo mid hi m)

end ViveProofs.Libraries.Resident.Stable.IndexMerge
