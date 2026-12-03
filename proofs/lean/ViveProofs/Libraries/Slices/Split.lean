-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Region

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace Split

def atBody : List Instr :=
  [.step (.len 4 0) 1 1,
   .step (.cmp .le (.reg 1) (.reg 4)) 2 7,
   .step (.openSlice 2 0 (.lit 0) (.reg 1)) 3 7,
   .step (.bin .sub 5 (.reg 4) (.reg 1)) 4 4,
   .step (.openSlice 3 0 (.reg 1) (.reg 5)) 5 6,
   .ret true,
   .step (.drop 2) 7 7,
   .ret false]

def firstBody : List Instr :=
  [.step (.borrowCell 1 0 (.lit 0)) 1 6,
   .step (.len 3 0) 2 2,
   .step (.bin .sub 3 (.reg 3) (.lit 1)) 3 3,
   .step (.openSlice 2 0 (.lit 1) (.reg 3)) 4 5,
   .ret true,
   .step (.drop 1) 6 6,
   .ret false]

def lastBody : List Instr :=
  [.step (.len 3 0) 1 1,
   .step (.cmp .eq (.reg 3) (.lit 0)) 7 2,
   .step (.bin .sub 3 (.reg 3) (.lit 1)) 3 3,
   .step (.borrowCell 1 0 (.reg 3)) 4 7,
   .step (.openSlice 2 0 (.lit 0) (.reg 3)) 5 6,
   .ret true,
   .step (.drop 1) 7 7,
   .ret false]

abbrev Parts := Value × Value

def pair (v : View) (out : Option Parts) := #[v.slot,out.map Prod.fst,out.map Prod.snd]

def args (v : View) (i : Nat) (out : Option Parts) := #[v.slot,reg i,out.map Prod.fst,out.map Prod.snd]

def middle (v : View) (i : Nat) := if i ≤ v.n then some (v.range 0 i,v.range i (v.n-i)) else none

def head (v : View) := if 0 < v.n then some (Value.reference (v.read 0),v.range 1 (v.n-1)) else none

def tail (v : View) := if 0 < v.n then some (Value.reference (v.read (v.n-1)),v.range 0 (v.n-1)) else none

private theorem deliver (site : q.code[pc]? = some (.ret true)) (out : Prefix slots (packed n s)) :
    At p pol q n pc m s (fun ok got t => ok = true ∧ got = slots ∧ t = m) :=
  At.finish site slots out ⟨rfl,rfl,rfl⟩

variable (v : View)

theorem split (body : Body q atBody 2) (mid : Nat) (fits : mid < UInt64.size) :
    Publishes p pol q m (args v mid) (middle v mid) := by
  apply StructuralKeys.Owned.returns
  let b := (Bank.empty.set 0 v.slot).set 1 (reg mid)
  refine Produces.start body (s := b) (n := 6) ?_ rfl
  refine length (body.site 0) (v := v) rfl ?_
  refine Resident.testLE (body.site 1) fits v.sized rfl rfl ?_ ?_
  · intro ok
    refine interval (v := v) (i := 0) (k := mid) (body.site 2) (by omega) rfl rfl rfl ?_
    refine At.compute (body.site 3) 5 (Library.word_sub ok) rfl ?_
    refine interval (v := v) (i := mid) (k := v.n-mid) (body.site 4) (by omega) rfl rfl rfl ?_
    rw [middle,if_pos ok]
    exact deliver (body.site 5) rfl
  · intro high
    rw [middle,if_neg (by omega)]
    exact At.finish (body.site 7) (args v mid none) rfl ⟨rfl,rfl,rfl⟩

theorem first (body : Body q firstBody 1) : Publishes p pol q m (pair v) (head v) := by
  apply StructuralKeys.Owned.returns
  refine Produces.start body (s := Bank.empty.set 0 v.slot) (n := 4) ?_ rfl
  refine lookup (v := v) (i := 0) (body.site 0) (by decide) rfl rfl ?_ ?_
  · intro nonempty
    refine length (body.site 1) (v := v) rfl ?_
    refine At.compute (body.site 2) 3 (Library.word_sub (a := v.n) (b := 1) nonempty) rfl ?_
    refine interval (v := v) (i := 1) (k := v.n-1) (body.site 3) (by omega) rfl rfl rfl ?_
    rw [head,if_pos nonempty]
    exact deliver (body.site 4) rfl
  · intro zero
    rw [head,if_neg (by omega)]
    exact At.finish (body.site 6) (pair v none) rfl ⟨rfl,rfl,rfl⟩

theorem last (body : Body q lastBody 1) : Publishes p pol q m (pair v) (tail v) := by
  apply StructuralKeys.Owned.returns
  refine Produces.start body (s := Bank.empty.set 0 v.slot) (n := 4) ?_ rfl
  refine length (body.site 0) (v := v) rfl ?_
  refine Resident.testEq (j := 0) (body.site 1) rfl rfl v.sized (by decide) ?_ ?_
  · intro zero
    rw [tail,if_neg (by omega)]
    exact At.finish (body.site 7) (pair v none) rfl ⟨rfl,rfl,rfl⟩
  · intro has
    refine At.compute (body.site 2) 3 (Library.word_sub (a := v.n) (b := 1) (by omega)) rfl ?_
    refine fetch (v := v) (i := v.n-1) (body.site 3) (by omega) rfl rfl ?_
    refine interval (v := v) (i := 0) (k := v.n-1) (body.site 4) (by omega) rfl rfl rfl ?_
    rw [tail,if_pos (by omega)]
    exact deliver (body.site 5) rfl

end Split

end ViveProofs.Libraries.Slices
