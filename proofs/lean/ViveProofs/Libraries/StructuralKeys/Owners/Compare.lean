-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Owners.Cursor

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Owner.Compare

def code : List Instr :=
  [.step (.set 5 (.lit 0)) 1 1,
   .step (.load 3 0 (.reg 5)) 2 10,
   .step (.load 4 1 (.reg 5)) 5 3,
   .step (.set 2 (.lit 2)) 4 4,
   .ret true,
   .step (.cmp .eq (.reg 3) (.reg 4)) 8 6,
   .step (.select .lt 2 (.reg 3) (.reg 4) (.lit 0) (.lit 2)) 7 7,
   .ret true,
   .step (.bin .add 5 (.reg 5) (.lit 1)) 9 9,
   .jump 1,
   .step (.len 6 1) 11 11,
   .step (.select .eq 2 (.reg 5) (.reg 6) (.lit 1) (.lit 0)) 12 12,
   .ret true]

private def post (x y : Value) (as bs : List UInt64) (m : Memory) : Post := fun ok fields t =>
  ∃ r, ok = true ∧ fields = pair x y r ∧ t = m ∧ Rank lex as bs r

private def state (x y : Value) (i : Nat) (s : Bank) := (pairBank x y s).put 5 i.toUInt64

variable {xs ys : Array UInt64} {u v : Nat}

private theorem finish (right : Position ys i bs) (rfit : ys.size < UInt64.size) :
    Rank lex [] bs (if i.toUInt64 = ys.size.toUInt64 then 1 else 0) := by
  have fits := right.bound rfit
  have same : i.toUInt64 = ys.size.toUInt64 ↔ i = ys.size := by
    rw [←UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' fits, UInt64.toNat_ofNat_of_lt' rfit]
  simp only [same]
  rw [right.size]
  cases bs <;> constructor <;> simp [lex,precedes]

private theorem select (x y : UInt64) (different : x ≠ y) : (if x < y then 0 else 2) = Words.rank x y := by
  simp [Words.rank,IR.Bin.eval,different]

private theorem scan (body : Body q code 4) (left : Position xs i as) (right : Position ys i bs)
    (lfit : xs.size < UInt64.size) (rfit : ys.size < UInt64.size) (s : Bank) :
    At p pol q 7 1 m (state (.owner u xs) (.owner v ys) i s) (post (.owner u xs) (.owner v ys) as bs m) := by
  induction as generalizing i bs s with
  | nil =>
    refine eof (body.site 1) rfl rfl (left.bound lfit) left ?_
    let tag : UInt64 := if i.toUInt64 = ys.size.toUInt64 then 1 else 0
    refine At.write (body.site 10) 6 ys.size.toUInt64 rfl ?_
    refine At.write (body.site 11) 2 tag ?_ ?_
    · by_cases eq : i.toUInt64 = ys.size.toUInt64 <;> simp [tag,runOp,IR.Cmp.eval,readArg,liveAt,bind,Except.bind,
        pure,Except.pure,state,Bank.put,Bank.set,eq,Keys.packed_set,-Array.set!_eq_setIfInBounds]
    exact At.finish (body.site 12) (pair _ _ tag) rfl ⟨tag,rfl,rfl,rfl,finish right rfit⟩
  | cons a as ih =>
    refine load (body.site 1) rfl rfl (left.bound lfit) left ?_
    cases bs with
    | nil =>
      refine eof (body.site 2) rfl rfl (right.bound rfit) right ?_
      have rank : Rank lex (a::as) [] 2 := by constructor <;> simp [lex,precedes]
      refine At.write (body.site 3) 2 2 rfl ?_
      exact At.finish (body.site 4) (pair _ _ 2) rfl ⟨2,rfl,rfl,rfl,rank⟩
    | cons b bs =>
      refine load (body.site 2) rfl rfl (right.bound rfit) right ?_
      refine cmp (body.site 5) a b rfl ?_ ?_
      · intro eq
        subst b
        refine At.compute (body.site 8) 5 (increment i) rfl ?_
        refine At.jump (body.site 9) ?_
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

theorem fromInitial (body : Body q code 4) (initial : UInt64) : RelatedFrom initial .order p q .owner := by
  rintro pol m _ _ ⟨u,xs,rfl,lfit⟩ ⟨v,ys,rfl,rfit⟩
  let x := Value.owner u xs
  let y := Value.owner v ys
  have out : Produces p pol (Machine.frame q (pair x y initial)) m (post x y xs.toList ys.toList m) := by
    refine Produces.start body (s := Words.bank x y initial) (n := 7) ?_ rfl
    refine At.write (body.site 0) 5 0 rfl ?_
    exact At.rebase (scan body (.start xs) (.start ys) lfit rfit) rfl
  obtain ⟨fuel,_,_,_,ran,r,rfl,rfl,rfl,rank⟩ := out
  exact ⟨fuel,r,ran,IndexedSort.Rank.on rank⟩

theorem related (body : Body q code 4) : Related .order p q .owner := fromInitial body 1

end Owner.Compare

end ViveProofs.Libraries.StructuralKeys
