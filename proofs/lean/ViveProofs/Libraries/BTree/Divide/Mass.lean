-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Ranks

namespace ViveProofs.Libraries.BTree.Divide

open Pages
variable {r : Row}

/-- Number of bindings below the first j edges, excluding
    separators in the current page. -/
def mass (r : Row) : Nat → Nat
  | 0 => 0
  | j+1 => mass r j + (r.child j).slots.length

theorem prefix_ (low : j ≤ r.count) : mass r j+j=r.start j := by
  induction j with
  | zero => simp [mass]
  | succ j next =>
    rw [mass,r.next (by omega),Row.stop,←next (by omega)]
    omega

theorem end_ (low : j ≤ r.count) : mass r (j+1)+j=r.stop j := by
  rw [mass,Row.stop,←prefix_ low]
  omega

theorem total (r : Row) : r.count+mass r (r.count+1)=r.slots.length := by
  rw [Nat.add_comm,end_ (by omega),r.last]

theorem increasing (r : Row) (low : i≤j) : mass r i≤mass r j := by
  induction j with
  | zero =>
    have eq : i=0 := by omega
    subst i;omega
  | succ j next =>
    by_cases eq : i=j+1
    · subst i;omega
    have := next (by omega)
    rw [mass];omega

end ViveProofs.Libraries.BTree.Divide
