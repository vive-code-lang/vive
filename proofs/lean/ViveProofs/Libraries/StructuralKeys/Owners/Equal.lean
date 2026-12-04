-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Owners.Cursor

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Owner.Equal

def code : List Instr :=
  [.step (.len 3 0) 1 1,
   .step (.len 4 1) 2 2,
   .step (.cmp .eq (.reg 3) (.reg 4)) 3 12,
   .step (.set 7 (.lit 0)) 4 4,
   .step (.cmp .lt (.reg 7) (.reg 3)) 5 10,
   .step (.load 5 0 (.reg 7)) 6 12,
   .step (.load 6 1 (.reg 7)) 7 12,
   .step (.cmp .eq (.reg 5) (.reg 6)) 8 12,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 9 9,
   .jump 4,
   .step (.set 2 (.lit 1)) 11 11,
   .ret true,
   .step (.set 2 (.lit 0)) 13 13,
   .ret true]

private def post (x y : Value) (as bs : List UInt64) (m : Memory) : Post := fun ok fields t =>
  ok = true ∧ fields = pair x y (bit (as == bs)) ∧ t = m

private def state (x y : Value) (i count : Nat) (s : Bank) :=
  ((pairBank x y s).put 3 count.toUInt64).put 7 i.toUInt64

private theorem different (body : Body q code 5) (diff : as ≠ bs) (s : Bank) :
    At p pol q 8 12 m (pairBank x y s) (post x y as bs m) := by
  refine At.write (body.site 12) 2 0 rfl ?_
  exact At.finish (body.site 13) (pair x y 0) rfl ⟨rfl,by simp [bit,diff],rfl⟩

variable {xs ys : Array UInt64} {u v : Nat}

private theorem scan (body : Body q code 5) (left : Position xs i as) (right : Position ys i bs)
    (lfit : xs.size < UInt64.size) (same : xs.size = ys.size) (s : Bank) :
    At p pol q 8 4 m (state (.owner u xs) (.owner v ys) i xs.size s) (post (.owner u xs) (.owner v ys) as bs m) := by
  induction as generalizing i bs s with
  | nil =>
    have a := left.size
    have b := right.size
    simp only [List.length_nil] at a
    have end_ : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst bs
    refine At.lt (body.site 4) (left.bound lfit) lfit rfl rfl (by omega) ?_
    intro _
    refine At.write (body.site 10) 2 1 rfl ?_
    exact At.finish (body.site 11) (pair _ _ 1) rfl ⟨rfl,rfl,rfl⟩
  | cons a as ih =>
    have ha := left.size
    have hb := right.size
    simp only [List.length_cons] at ha
    cases bs with
    | nil => simp only [List.length_nil] at hb; omega
    | cons b bs =>
      have index := left.bound lfit
      refine At.lt (body.site 4) index lfit rfl rfl ?_ (by omega)
      intro _
      refine load (body.site 5) rfl rfl index left ?_
      refine load (body.site 6) rfl rfl index right ?_
      refine cmp (body.site 7) a b rfl ?_ ?_
      · intro eq
        subst b
        refine At.compute (body.site 8) 7 (increment i) rfl ?_
        refine At.jump (body.site 9) ?_
        have run_ := ih left.next right.next
        apply At.weaken (At.rebase run_ rfl)
        simp [post,bit]
      · intro ne
        have diff : a::as ≠ b::bs := fun eq => ne (List.cons.inj eq).1
        exact At.rebase (different body diff) rfl

theorem fromInitial (body : Body q code 5) (initial : UInt64) : RelatedFrom initial .equality p q .owner := by
  rintro pol m _ _ ⟨u,xs,rfl,lfit⟩ ⟨v,ys,rfl,rfit⟩
  let x := Value.owner u xs
  let y := Value.owner v ys
  have out : Produces p pol (Machine.frame q (pair x y initial)) m (post x y xs.toList ys.toList m) := by
    refine Produces.start body (s := Words.bank x y initial) (n := 8) ?_ rfl
    refine At.write (body.site 0) 3 xs.size.toUInt64 rfl ?_
    refine At.write (body.site 1) 4 ys.size.toUInt64 rfl ?_
    refine cmp (body.site 2) xs.size.toUInt64 ys.size.toUInt64 rfl ?_ ?_
    · intro eq
      have size : xs.size = ys.size := by
        simpa only [UInt64.toNat_ofNat_of_lt' lfit,UInt64.toNat_ofNat_of_lt' rfit] using congrArg UInt64.toNat eq
      refine At.write (body.site 3) 7 0 rfl ?_
      exact At.rebase (scan body (.start xs) (.start ys) lfit size) rfl
    · intro ne
      have diff : xs.toList ≠ ys.toList := fun eq => ne (congrArg (fun zs : List UInt64 => zs.length.toUInt64) eq)
      exact At.rebase (different body diff) rfl
  obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := out
  exact ⟨fuel,_,ran,rfl⟩

theorem related (body : Body q code 5) : Related .equality p q .owner := fromInitial body 1

end Owner.Equal

end ViveProofs.Libraries.StructuralKeys
