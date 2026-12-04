-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Laws.Construction.Model

/-! The linked list stages two link words per element. The B-tree
    stages the node arena, link arena and sparse entries, using
    twenty words per node and at least four requested entries. -/
namespace Vive.Core.Reference.Library.Collection

namespace Construction
open Laws

def entries (n : Nat) := Value.indexed 0 (Array.replicate n none)
def fresh (id n : Nat) := Value.owner id (Array.replicate n 0)

namespace Linked
def expected (r : Input) : Plan :=
  let n := capacity r
  let list := Value.record [entries n,fresh r.mem.owners (2*n),.word 0,.word 0,.word 0,.word 0]
  ⟨in_ r,out_ r list,if 2*n<2^64 then some [⟨.owner,2*n⟩,⟨.sparse,n⟩] else none⟩

theorem exact (r : Input) : init.spec r=(expected r).spec r := by
  have limit_ : index r width ≤ 9223372036854775807 ↔ 2*capacity r<2^64 := by unfold capacity; omega
  rw [init,conditional]
  simp only [Laws.le,decide_eq_true_eq,numeral,limit_]
  by_cases fit : 2*capacity r<2^64
  · have qty : index r words = 2*capacity r := by
      unfold words capacity at *
      rw [Laws.add r (by omega)]; omega
    simp only [fit,↓reduceIte]
    change alloc.spec r = _
    rw [alloc,Bundle.exact]
    simp [Plan.spec,expected,fit,record,qty,Bundle.transaction,want,Bundle.orders,Bundle.Want.order,
      Kind.fresh,entries,fresh]; rfl
  · simp [Plan.spec,expected,fit,denied]
end Linked

namespace Tree
def minimum (r : Input) := max (capacity r) 4
def pages (cap : Nat) := cap/4+3
def arena (cap : Nat) := pages cap*20
def fits (cap : Nat) := arena cap < 2^64
instance (cap) : Decidable (fits cap) := inferInstanceAs (Decidable (_<_))
def empty (id cap : Nat) :=
  Value.record [fresh id (arena cap),entries cap,fresh (id+1) cap,.word 20,.word 40,.word 0,.word 0,.word 0]
def demands (cap : Nat) : List Bundle.Order := [⟨.owner,arena cap⟩,⟨.owner,cap⟩,⟨.sparse,cap⟩]
def planned (r : Input) (set : Bool) (cap : Nat) : Plan :=
  ⟨in_ r,out_ r (boxed set (empty r.mem.owners cap)),if fits cap then some (demands cap) else none⟩
def expected (r : Input) (set : Bool) := planned r set (minimum r)

theorem quarter (r : Input) (n : Scalar) : index r (n >>> (2 : Scalar))=index r n/4 := by
  unfold index evaluate
  change (Adapter.Formula.evalWith _ _ (Adapter.Formula.binary .shr n 2)).toNat = _
  rw [Adapter.Formula.evalWith_binary]
  change (evaluate r n >>> (2 : UInt64)).toNat=(evaluate r n).toNat/4
  rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]; rfl
theorem products_eq (r : Input) (n : Scalar) : index r (products n)=pages (index r n) := by
  have size : index r n<2^64 := (evaluate r n).toNat_lt
  have adds : index r (n >>> (2 : Scalar))+index r 3<2^64 := by
    rw [quarter]; change index r n/4+3<2^64; omega
  rw [products,Laws.add r adds,quarter]; rfl
theorem allowed (r : Input) (n : Scalar) : index r (products n) ≤ index r bound ↔ fits (index r n) := by
  rw [products_eq]
  change pages (index r n)≤922337203685477580 ↔ pages (index r n)*20<2^64
  omega
theorem words_eq {r : Input} (h : fits (index r n)) : index r (words n)=arena (index r n) := by
  have product : index r (products n)*index r 20 < 2^64 := by rw [products_eq]; exact h
  rw [words,multiply product,products_eq]; rfl

variable {set : Bool}
theorem allocated (r : Input) (h : fits (index r n)) :
    (alloc set n true).spec r=(planned r set (index r n)).spec r := by
  unfold alloc
  rw [Bundle.exact]
  simp [record,want,Bundle.transaction,Bundle.orders,Bundle.Want.order,words_eq h,planned,Plan.spec,
    h,demands,empty,Kind.fresh,fresh,entries] <;> rfl
theorem build (r : Input) (h : index r n > 0) :
    (Contract.mk input (branch set n)).spec r=(planned r set (index r n)).spec r := by
  unfold branch
  rw [conditional]
  simp only [Laws.eq,atZero,decide_eq_true_eq,Nat.ne_of_gt h,↓reduceIte]
  rw [conditional]
  simp only [Laws.le,decide_eq_true_eq,allowed]
  by_cases ok : fits (index r n)
  · rw [if_pos ok]; exact allocated r ok
  · simp [ok,denied,planned,Plan.spec]

theorem exact (r : Input) (set : Bool) : (init set).spec r=(expected r set).spec r := by
  rw [init,conditional]
  have small : Question.test r (.cmp .lt width 4) = decide (capacity r < 4) := rfl
  simp only [small,decide_eq_true_eq,expected,minimum]
  by_cases lt : capacity r<4
  · rw [if_pos lt,Nat.max_eq_right (Nat.le_of_lt lt)]
    exact allocated (n:=4) r (show fits 4 by decide)
  · have pos : index r width>0 := by unfold capacity at lt; omega
    rw [if_neg lt,Nat.max_eq_left (Nat.le_of_not_gt lt)]
    exact build r pos
end Tree
end Construction

end Vive.Core.Reference.Library.Collection
