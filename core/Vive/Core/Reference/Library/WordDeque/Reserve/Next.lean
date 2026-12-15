-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.Size
import Vive.Core.Reference.Library.Adapter.Formula.Reader

/-! Deque growth starts at four and doubles up to the largest capacity.
    Read each return of the selected worker through its unsigned tests. -/
namespace Vive.Core.Reference.Library.WordDeque.Reserve.Next

open Adapter

def args (n : Nat) := #[word n.toUInt64]
def possible (n : Nat) := decide (n < top)

structure Input where
  n : Nat
  fit : n ≤ top
  policy : RunPolicy
  mem : Memory

def spec (x : Input) : Call :=
  ⟨args x.n,x.mem,x.policy,0,possible x.n,args (bigger x.n),x.mem⟩

private def values (x : Input) : Env Unit Unit where
  scalar _ := x.n.toUInt64
  object _ := .word 0
  memory _ := x.mem
  policy := x.policy

private abbrev Term := Formula Unit
private def cap : Term := .var ()
private def program : Formula.Tree Unit (Bool × Term) :=
  .branch ⟨.eq,cap,0⟩ (.leaf (true,4)) <|
  .branch ⟨.lt,cap,.lit top.toUInt64⟩
    (.branch ⟨.le,cap,.lit half.toUInt64⟩ (.leaf (true,cap+cap)) (.leaf (true,.lit top.toUInt64)))
    (.leaf (false,cap))

private def pattern (out : Bool × Term) : Pattern Term Unit :=
  ⟨#[.word (.ref cap)],out.1,#[.word out.2.asNumber],0⟩

private def paths (p : Checked) : Cases spec program.Leaf Term Unit p where
  all := program.leaves.attach
  covers := List.mem_attach _
  classify := Formula.choose program values
  world := Formula.world values program
  pattern b := pattern b.out
  reader := Formula.reader p values program
  meaning b x := by
    change (pattern b.out).eval (Formula.adapt (values x.val)) = spec x.val
    rw [Formula.chosen x]
    generalize x.val = u
    obtain ⟨n,h,policy,mem⟩ := u
    change (pattern (if IR.Cmp.eq.eval n.toUInt64 0 then (true,4)
      else if IR.Cmp.lt.eval n.toUInt64 top.toUInt64 then
        if IR.Cmp.le.eval n.toUInt64 half.toUInt64 then (true,cap+cap) else (true,.lit top.toUInt64)
      else (false,cap))).eval _ = ⟨_,mem,policy,0,possible n,args (bigger n),mem⟩
    rw [isZero (fits h),cmp_lt (fits h) (fits (Nat.le_refl top)),cmp_le (fits h) (by decide)]
    simp only [decide_eq_true_eq,possible]
    split
    · subst n;rfl
    · rename_i nz
      split
      · rename_i below
        rw [decide_eq_true below]
        split
        · rw [two nz ‹_›];simp only [args,UInt64.ofNat_add];rfl
        · rw [saturates (Nat.lt_of_not_ge ‹_›)];rfl
      · have end_ : n=top := by omega
        subst n;rw [at_max];rfl

def certify? (p : Checked) (q : CheckedProc) := (paths p).certify? q

end Vive.Core.Reference.Library.WordDeque.Reserve.Next
