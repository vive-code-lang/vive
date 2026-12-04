-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Owners.Cursor

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Owner.Compare

def code : List Instr :=
  [.step (.set 7 (.lit 0)) 1 1,
   .step (.load 3 0 (.reg 7)) 2 8,
   .step (.load 4 1 (.reg 7)) 3 8,
   .step (.cmp .eq (.reg 3) (.reg 4)) 4 6,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 5 5,
   .jump 1,
   .step (.select .lt 2 (.reg 3) (.reg 4) (.lit 0) (.lit 2)) 7 7,
   .ret true,
   .step (.len 5 0) 9 9,
   .step (.len 6 1) 10 10,
   .step (.bin .order 2 (.reg 5) (.reg 6)) 11 11,
   .ret true]

private def post (x y : Value) (as bs : List UInt64) (m : Memory) : Post := fun ok fields t =>
  ∃ r, ok = true ∧ fields = pair x y r ∧ t = m ∧ Rank lex as bs r

private def state (x y : Value) (i : Nat) (s : Bank) := (pairBank x y s).put 7 i.toUInt64

variable {xs ys : Array UInt64} {u v : Nat}

private theorem finish (body : Body q code 5) (left : Position xs i as) (right : Position ys i bs)
    (lfit : xs.size < UInt64.size) (rfit : ys.size < UInt64.size) (done : as = [] ∨ bs = []) (s : Bank) :
    At p pol q 8 8 m (pairBank (.owner u xs) (.owner v ys) s) (post (.owner u xs) (.owner v ys) as bs m) := by
  let tag := Words.rank xs.size.toUInt64 ys.size.toUInt64
  have rank : Rank lex as bs tag := by
    unfold tag
    rw [left.size,right.size]
    exact Rank.lengths as bs done i (left.size ▸ lfit) (right.size ▸ rfit)
  refine At.write (body.site 8) 5 xs.size.toUInt64 rfl ?_
  refine At.write (body.site 9) 6 ys.size.toUInt64 rfl ?_
  refine At.write (body.site 10) 2 tag rfl ?_
  exact At.finish (body.site 11) (pair _ _ tag) rfl ⟨tag,rfl,rfl,rfl,rank⟩

private theorem select (x y : UInt64) (different : x ≠ y) : (if x < y then 0 else 2) = Words.rank x y := by
  simp [Words.rank,IR.Bin.eval,different]

private theorem scan (body : Body q code 5) (left : Position xs i as) (right : Position ys i bs)
    (lfit : xs.size < UInt64.size) (rfit : ys.size < UInt64.size) (s : Bank) :
    At p pol q 8 1 m (state (.owner u xs) (.owner v ys) i s) (post (.owner u xs) (.owner v ys) as bs m) := by
  induction as generalizing i bs s with
  | nil =>
    refine eof (body.site 1) rfl rfl (left.bound lfit) left ?_
    exact At.rebase (finish body left right lfit rfit (.inl rfl)) rfl
  | cons a as ih =>
    refine load (body.site 1) rfl rfl (left.bound lfit) left ?_
    cases bs with
    | nil =>
      refine eof (body.site 2) rfl rfl (right.bound rfit) right ?_
      exact At.rebase (finish body left right lfit rfit (.inr rfl)) rfl
    | cons b bs =>
      refine load (body.site 2) rfl rfl (right.bound rfit) right ?_
      refine cmp (body.site 3) a b rfl ?_ ?_
      · intro eq
        subst b
        refine At.compute (body.site 4) 7 (increment i) rfl ?_
        refine At.jump (body.site 5) ?_
        have run_ := ih left.next right.next
        apply At.weaken (At.rebase run_ rfl)
        rintro _ _ _ ⟨r,rfl,rfl,rfl,answer⟩
        exact ⟨r,rfl,rfl,rfl,Rank.cons answer a⟩
      · intro ne
        let tag := Words.rank a b
        refine At.compute (body.site 6) 2 (select a b ne) ?_ ?_
        · by_cases lt : a < b <;> simp [runOp,IR.Cmp.eval,readArg,liveAt,bind,Except.bind,pure,Except.pure,
            Bank.put,Bank.set,lt,Keys.packed_set,-Array.set!_eq_setIfInBounds]
        exact At.finish (body.site 7) (pair _ _ tag) rfl ⟨tag,rfl,rfl,rfl,Rank.head ne⟩

theorem fromInitial (body : Body q code 5) (initial : UInt64) : RelatedFrom initial .order p q .owner := by
  rintro pol m _ _ ⟨u,xs,rfl,lfit⟩ ⟨v,ys,rfl,rfit⟩
  let x := Value.owner u xs
  let y := Value.owner v ys
  have out : Produces p pol (Machine.frame q (pair x y initial)) m (post x y xs.toList ys.toList m) := by
    refine Produces.start body (s := Words.bank x y initial) (n := 8) ?_ rfl
    refine At.write (body.site 0) 7 0 rfl ?_
    exact At.rebase (scan body (.start xs) (.start ys) lfit rfit) rfl
  obtain ⟨fuel,_,_,_,ran,r,rfl,rfl,rfl,rank⟩ := out
  exact ⟨fuel,r,ran,IndexedSort.Rank.on rank⟩

theorem related (body : Body q code 5) : Related .order p q .owner := fromInitial body 1

end Owner.Compare

end ViveProofs.Libraries.StructuralKeys
