-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Fold
import ViveProofs.Libraries.StructuralKeys.Owners.Cursor

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Owner.Fold

open StructuralKeys.Fold (factor)

def code : List Instr :=
  [.step (.len 2 0) 1 1,
   .step (.bin .xor 1 (.reg 1) (.reg 2)) 2 2,
   .step (.bin .mul 1 (.reg 1) (.lit factor)) 3 3,
   .step (.set 4 (.lit 0)) 4 4,
   .step (.load 3 0 (.reg 4)) 5 9,
   .step (.bin .xor 1 (.reg 1) (.reg 3)) 6 6,
   .step (.bin .mul 1 (.reg 1) (.lit factor)) 7 7,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 8 8,
   .jump 4,
   .ret true]

private def state (x : Value) (r : UInt64) (i : Nat) (s : Bank) :=
  ((s.set 0 (ref x)).put 1 r).put 4 i.toUInt64

variable {xs : Array UInt64} {u : Nat}

private theorem cycle (body : Body q code 3) (x : Value) (old current item : UInt64) (i : Nat) (s : Bank)
    (rest : ∀ t, At p pol q 5 4 m (state x current (i+1) t) P) :
    At p pol q 5 7 m (((state x old i s).put 3 item).put 1 current) P := by
  refine At.compute (body.site 7) 4 (increment i) rfl ?_
  refine At.jump (body.site 8) ?_
  exact At.rebase rest rfl

private theorem start (body : Body q code 3) (x : Value) (old current count : UInt64)
    (rest : ∀ t, At p pol q 5 4 m (state x current 0 t) P) :
    At p pol q 5 3 m (((StructuralKeys.Fold.bank x old).put 2 count).put 1 current) P := by
  refine At.write (body.site 3) 4 0 rfl ?_
  exact At.rebase rest rfl

private theorem scan (body : Body q code 3) (pos : Position xs i as) (fits : xs.size < UInt64.size)
    (r : UInt64) (s : Bank) :
    At p pol q 5 4 m (state (.owner u xs) r i s) (StructuralKeys.Fold.post (.owner u xs) (as.foldl update r) m) := by
  induction as generalizing i r s with
  | nil =>
    refine eof (body.site 4) rfl rfl (pos.bound fits) pos ?_
    exact At.finish (body.site 9) (single _ r) rfl ⟨rfl,rfl,rfl⟩
  | cons a as ih =>
    rw [List.foldl_cons]
    refine load (body.site 4) rfl rfl (pos.bound fits) pos ?_
    refine StructuralKeys.Fold.append (body.site 5) (body.site 6) (by decide) r a rfl rfl ?_
    exact cycle body _ _ _ _ _ _ (ih pos.next (update r a))

theorem folding (body : Body q code 3) : Folding p q .owner := by
  rintro pol m _ ⟨u,xs,rfl,fits⟩ r
  let x := Value.owner u xs
  simp only [Plan.fold,Plan.stream,cells,List.foldl_cons,Array.length_toList]
  apply StructuralKeys.Fold.runs
  refine Produces.start body (s := StructuralKeys.Fold.bank x r) (n := 5) ?_ rfl
  refine At.write (body.site 0) 2 xs.size.toUInt64 rfl ?_
  refine StructuralKeys.Fold.append (body.site 1) (body.site 2) (by decide) r xs.size.toUInt64 rfl rfl ?_
  exact start body _ _ _ _ (scan body (.start xs) fits (update r xs.size.toUInt64))

end Owner.Fold

end ViveProofs.Libraries.StructuralKeys
