-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Reader
import Vive.Core.Reference.Library.Collection.Laws.Construction.Directory
import ViveProofs.Libraries.BTree.Vacancy.Model
import ViveProofs.Libraries.BTree.Range.Receipts

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Vacancy

open Traversal

namespace Words

def regions (n : Nat) := n / 4 + 3
def words (n : Nat) := if n = 0 then 0 else regions n * 20
abbrev maximum := 922337203685477580
abbrev fits (cap : Nat) := regions cap ≤ maximum
def value (cap : Nat) := if fits cap then reg (regions cap * 20) else none

theorem allowed (h : fits cap) : words cap < UInt64.size := by
  unfold words
  split
  · decide
  · unfold fits maximum at h
    unfold UInt64.size
    omega

theorem enough (nz : cap ≠ 0) : 40 ≤ words cap := by simp [words,regions,nz]; omega

def args (cap : Nat) (out : Option Value) := #[reg cap,out]

open Collection (bits)
open Collection.Construction

theorem fits_iff : Tree.fits cap ↔ fits cap := by
  unfold Tree.fits Tree.arena Tree.pages fits maximum regions
  omega

def count : Collection.Contract :=
  let cap := some (bits width)
  let input := [cap,none]
  ⟨input,.branch (.cmp .le (Tree.products width) Tree.bound)
    (Collection.success [cap,some (bits (Tree.words width))]) (Collection.refuse input)⟩
abbrev Counter (p : Checked) (q : CheckedProc) := Adapter.Implementation count.spec p q

theorem worker (c : Counter p q) (size : cap < UInt64.size) :
    ∃ cost, Returns p pol cost (Machine.frame q (args cap none)) m (decide (fits cap)) (args cap (value cap)) m := by
  let r : Collection.Input := {scalar _:=cap.toUInt64,policy:=pol,mem:=m}
  have index : Collection.index r width=cap := UInt64.toNat_ofNat_of_lt' size
  have eq : count.spec r = ⟨args cap none,m,pol,0,decide (fits cap),args cap (value cap),m⟩ := by
    rw [count,conditional,Collection.Laws.le,Tree.products_eq,index]
    change (if decide (fits cap) then _ else _) = _
    by_cases ok : fits cap
    · simp only [ok,decide_true,↓reduceIte,value]
      have valid : Tree.fits (Collection.index r width) := by
        rw [index, fits_iff]; exact ok
      have output := Tree.words_eq valid
      rw [index] at output
      have w : Collection.evaluate r (Tree.words width) = (regions cap*20).toUInt64 := by
        simpa [Collection.index,Tree.arena,Tree.pages,regions] using congrArg Nat.toUInt64 output
      change Adapter.Call.mk _ _ _ _ _ #[reg cap,some (.word (Collection.evaluate r (Tree.words width)))] _ = _
      rw [w]; rfl
    · simp only [ok,decide_false,Bool.false_eq_true,↓reduceIte,value]; rfl
  have run := c.executes r
  rw [eq] at run
  exact ⟨_,run⟩

end Words

end Vacancy

end ViveProofs.Libraries.BTree
