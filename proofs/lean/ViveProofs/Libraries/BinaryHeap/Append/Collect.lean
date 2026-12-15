-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Append.Repair

namespace ViveProofs.Libraries.BinaryHeap.Append.Extend

open Vive.Core Reference Library IndexedSort
open Resident (Storage)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

private theorem take (site : q.code[pc]?=some (.step (.take 1 5) yes no))
    (held : liveAt (packed 9 s) 1=.ok (.buffer cap (xs.push v)))
    (next : At p pol q 9 yes m ((s.set 1 (some (.buffer cap xs))).set 5 (some v)) P) :
    At p pol q 9 pc m s P := by
  refine At.advance site (ok:=true) ?_ next
  simp [take_buffer held,packed_set,-Array.set!_eq_setIfInBounds]

private theorem put (site : q.code[pc]?=some (.step (.put 0 5) yes no))
    (held : readBuffer (packed 9 s) 0=.ok (cap,xs)) (value : liveAt (packed 9 s) 5=.ok v)
    (space : xs.size<cap)
    (next : At p pol q 9 yes m ((s.set 5 none).set 0 (some (.buffer cap (xs.push v)))) P) :
    At p pol q 9 pc m s P := by
  refine At.advance site (ok:=true) ?_ next
  simp [runOp,held,value,bind,pure,Except.bind,Except.pure,show ¬xs.size≥cap by omega,
    packed_set,-Array.set!_eq_setIfInBounds]

theorem transfer (g : Layout p q k) (a b : HeapAt k) (fit : total a b<UInt64.size)
    (finish : Done a b m P) : Runs p pol q m P 2 (working a b a.xs b.xs a.xs.size) := by
  have go : ∀ n (xs ys : Storage), ys.size=n → collect xs ys=collect a.xs b.xs →
      Runs p pol q m P 2 (working a b xs ys a.xs.size) := by
    intro n
    induction n with
    | zero =>
      intro xs ys len all s
      have zero : ys=#[] := Array.size_eq_zero_iff.mp len
      subst ys
      have full : xs=collect a.xs b.xs := by simpa [collect] using all
      subst xs
      exact At.test (g.body.site 2) false rfl (repair g a b fit finish s)
    | succ n ih =>
      intro xs ys len all s
      have end_ : ∃ (rest : Storage) (x : Value), ys=rest.push x :=
        ⟨_,_,Array.eq_push_pop_back!_of_size_ne_zero (by omega)⟩
      obtain ⟨rest,x,rfl⟩ := end_
      have cap : xs.size+(rest.push x).size=total a b := by
        rw [←count,all,count];rfl
      rw [step] at all
      have next := ih (xs.push x) rest (by simpa using len) all
      have space : xs.size<room a b := by unfold room;omega
      refine take (g.body.site 2) (xs:=rest) (v:=x) (cap:=b.cap) rfl ?_
      refine put (g.body.site 3) (v:=x) rfl rfl space (At.jump (g.body.site 4) ?_)
      exact At.rebase next rfl
  exact go _ _ _ rfl rfl

end ViveProofs.Libraries.BinaryHeap.Append.Extend
