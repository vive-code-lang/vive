-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Fold

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Fold

def seedCode : List Instr :=
  [.step (.set 0 (.lit seed)) 1 1,
   .ret true]

def mixCode : List Instr :=
  [.step (.bin .shr 1 (.reg 0) (.lit 30)) 1 1,
   .step (.bin .xor 0 (.reg 0) (.reg 1)) 2 2,
   .step (.bin .mul 0 (.reg 0) (.lit 13787848793156543929)) 3 3,
   .step (.bin .shr 1 (.reg 0) (.lit 27)) 4 4,
   .step (.bin .xor 0 (.reg 0) (.reg 1)) 5 5,
   .step (.bin .mul 0 (.reg 0) (.lit 10723151780598845931)) 6 6,
   .step (.bin .shr 1 (.reg 0) (.lit 31)) 7 7,
   .step (.bin .xor 0 (.reg 0) (.reg 1)) 8 8,
   .ret true]

def unary (x : UInt64) : Slots := #[word x]

def Unary (p : Checked) (q : CheckedProc) (f : UInt64 → UInt64) :=
  ∀ pol m x, ∃ fuel, Returns p pol fuel (Machine.frame q (unary x)) m true (unary (f x)) m

theorem seeded (body : Body q seedCode 0) : Unary p q (fun _ => seed) := by
  intro pol m x
  have effect : runOp pol (unary x) m (.set 0 (.lit seed)) = .ok ⟨true,unary seed,m⟩ := rfl
  simp only [Machine.frame,entry_vacant_locals body.vacant]
  exact ⟨2,_,(Library.step (body.site 0) effect).trans (Library.ret (body.site 1)),rfl⟩

private def shuffle (x n : UInt64) := x ^^^ (x >>> (n % 64))

private theorem shift (a : q.code[pc]? = some (.step (.bin .shr 1 (.reg 0) (.lit n)) mid mid))
    (b : q.code[mid]? = some (.step (.bin .xor 0 (.reg 0) (.reg 1)) last last))
    (s : Bank) (x : UInt64) (rest : ∀ t : Bank, At p pol q 2 last m (t.put 0 (shuffle x n)) P) :
    At p pol q 2 pc m (s.put 0 x) P := by
  refine binary a x n rfl rfl ?_
  refine binary b x (IR.Bin.shr.eval x n) rfl rfl ?_
  exact rest _

private theorem round_ (a : q.code[pc]? = some (.step (.bin .shr 1 (.reg 0) (.lit n)) mid mid))
    (b : q.code[mid]? = some (.step (.bin .xor 0 (.reg 0) (.reg 1)) mul mul))
    (c : q.code[mul]? = some (.step (.bin .mul 0 (.reg 0) (.lit k)) last last))
    (s : Bank) (x : UInt64) (rest : ∀ t : Bank, At p pol q 2 last m (t.put 0 (shuffle x n * k)) P) :
    At p pol q 2 pc m (s.put 0 x) P := by
  refine shift a b s x ?_
  intro s
  exact binary c (shuffle x n) k (read (by decide) _) rfl (rest _)

private def one (x : UInt64) (m : Memory) : Post := fun ok fields t => ok = true ∧ fields = unary x ∧ t = m

private theorem mixEnd (site : q.code[8]? = some (.ret true)) (x : UInt64) (s : Bank) :
    At p pol q 2 8 m (s.put 0 x) (one x m) :=
  At.finish site (unary x) rfl ⟨rfl,rfl,rfl⟩

theorem finalizer (body : Body q mixCode 1) : Unary p q Vive.Collections.mixKey := by
  intro pol m x
  have run_ : Produces p pol (Machine.frame q (unary x)) m (one (Vive.Collections.mixKey x) m) := by
    refine Produces.start body (n := 2) (s := Bank.empty.put 0 x) ?_ rfl
    refine round_ (body.site 0) (body.site 1) (body.site 2) _ _ ?_
    intro s
    refine round_ (body.site 3) (body.site 4) (body.site 5) _ _ ?_
    intro s
    refine shift (body.site 6) (body.site 7) _ _ ?_
    exact mixEnd (body.site 8) _
  obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := run_
  exact ⟨fuel,ran⟩

def pipeline (first fold finish : String) : List Instr :=
  [.step (.call first [] [1] []) 1 1,
   .step (.call fold [] [0,1] []) 2 2,
   .step (.call finish [] [1] []) 3 3,
   .ret true]

private theorem stage (t : Target p) (site : q.code[pc]? = some (.step (.call t.name [] [1] []) next next))
    (worker : Returns p pol fuel (Machine.frame t.proc (unary r)) m true (unary out_) m)
    (rest : At p pol q 2 next m (bank x out_) P) : At p pol q 2 pc m (bank x r) P :=
  At.call t site (fun _ => bank x out_) worker rfl (by exact Nat.le_refl 1) rfl rest

private theorem call (t : Target p) (site : q.code[pc]? = some (.step (.call t.name [] [0,1] []) next next))
    (worker : Returns p pol fuel (Machine.frame t.proc (single x r)) m true (single x out_) m)
    (rest : At p pol q 2 next m (bank x out_) P) : At p pol q 2 pc m (bank x r) P :=
  At.call t site (fun _ => bank x out_) worker rfl (by exact Nat.le_refl 2) rfl rest

private theorem last (site : q.code[3]? = some (.ret true)) (x : Value) (v : UInt64) :
    At p pol q 2 3 m (bank x v) (post x v m) := At.finish site (single x v) rfl ⟨rfl,rfl,rfl⟩

theorem hashing (start fold finish : Target p) (initial : Body start.proc seedCode 0) (walk : Folding p fold.proc k)
    (mix : Body finish.proc mixCode 1) (body : Body q (pipeline start.name fold.name finish.name) 0) : Hashing p q k := by
  intro pol m x valid state
  obtain ⟨_,set_⟩ := seeded (p := p) initial pol m state
  obtain ⟨_,middle⟩ := walk pol m x valid seed
  obtain ⟨_,final_⟩ := finalizer (p := p) mix pol m (k.fold x seed)
  apply runs
  refine Produces.start body (n := 2) (s := bank x state) ?_ rfl
  refine stage start (body.site 0) set_ ?_
  refine call fold (body.site 1) middle ?_
  refine stage finish (body.site 2) final_ ?_
  exact last (body.site 3) x (k.hash x)

end Fold

end ViveProofs.Libraries.StructuralKeys
