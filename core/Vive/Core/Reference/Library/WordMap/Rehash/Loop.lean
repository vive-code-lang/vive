-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Rehash.Move

/-! The outer scan transfers every source resident, releases the empty
    original backing and returns the replacement with its mask. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Rehash
open Machine
variable [KeyForm K] {fields : Pair K → List Value} {t u : Table K} {x : Pair K} {k : K}

private theorem finish (c : Certificate p q K) (fit : t.width < 2^64) (empty : t.len = 0) :
    Returns p policy 5 ⟨q,5,slots fields t u t.width tmp⟩ m true (args fields u u.width) (t.disposed m) := by
  let s := slots fields t u t.width tmp
  let final := t.disposed m
  let a := s.set! 0 none
  let b := (a.set! 3 none).set! 0 (some (u.backing fields))
  let done := b.set! 1 (word (mask u.width))
  have release : runOp policy s m (.releaseEmpty 0) = .ok ⟨true,a,final⟩ := Backing.release_empty (fields := fields) rfl empty
  refine ⟨done,?_,rfl⟩
  calc
    _ = run p policy q m 4 17 s := by
      have end_ := test (fields := fields) (policy := policy) (m := m) (fuel := 4) (u := u) (tmp := tmp) c fit (Nat.le_refl _)
      simpa only [Nat.lt_irrefl,↓reduceIte] using end_
    _ = run p policy q final 3 18 a := step (c.body.site 17) release
    _ = run p policy q final 2 19 b := step (ok := true) (c.body.site 18) rfl
    _ = run p policy q final 1 20 done := step (ok := true) (c.body.site 19) rfl
    _ = _ := ret (c.body.site 20)

def work (left count width : Nat) := 4*left + (10+4*width)*count

private theorem room_ [DecidableEq K] (hit : t.at? i = some x) :
    work n (t.put i none).len (u.add x).width + 5 + 14 + 4*u.depth x.key ≤ work (n+1) t.len u.width + 5 := by
  have decr := Table.erase_len hit
  have le := u.depth_le x.key
  rw [Table.add_width,←decr]
  simp only [work,Nat.mul_succ]
  omega

theorem scan [DecidableEq K] (c : Certificate p q K) (fit : t.width < 2^64) (v : t.Moving u)
    (position : i+n = t.width) (past : t.EmptyBefore i) :
    Returns p policy (work n t.len u.width+5) ⟨q,5,slots fields t u i tmp⟩ m
      true (args fields (t.transfer u) u.width) (t.disposed m) := by
  induction n generalizing i t u tmp with
  | zero =>
    have eq : i = t.width := by omega
    subst i
    have empty := Table.empty_all past
    rw [Table.transfer_done empty,empty,work]
    exact finish c fit empty
  | succ n ih =>
    have lt : i < t.width := by omega
    have pos : i+1+n = t.width := by omega
    cases e : t.at? i with
    | none =>
      have progress : t.EmptyBefore (i+1) := by
        intro j h; by_cases eq : j = i
        · subst j; exact e
        · exact past j (by omega)
      have rest := ih (tmp := tmp) fit v pos progress
      rw [show work (n+1) t.len u.width+5 = (work n t.len u.width+5)+4 by unfold work; omega]
      exact rest.before (vacant c fit lt e)
    | some x =>
      let a := t.put i none
      let b := u.add x
      have extend (tmp : Temp) : Returns p policy (work n a.len b.width+5)
          ⟨q,5,slots fields a b (i+1) tmp⟩ m true (args fields (t.transfer u) u.width) (t.disposed m) := by
        have rest := ih (tmp := tmp) (by simpa using fit) (v.resume e) (by simpa using pos) (Table.advance past lt)
        rw [←Table.transfer_next past e,Table.add_width,show (t.put i none).disposed m = t.disposed m by
          simp [Table.disposed]] at rest
        simpa only [a,b,Table.add_width] using rest
      exact (resident c fit v e extend).extend (room_ e)

end Rehash

end Vive.Core.Reference.Library.WordMap
