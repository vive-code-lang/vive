-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Digit
import ViveProofs.Libraries.Resident.KeySort.Rows

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Vive.Core Reference Library IndexedSort

def words (v : KeySort.Rows) : Words := fun i => Keys.value (KeySort.key (v.values i))

def IsWord (v : KeySort.Rows) := v.plan = .atom .word

theorem IsWord.read {v : KeySort.Rows} (h : IsWord v) (a : i < v.n) :
    Keys.Field (v.values i) 0 = .word (words v i) := by
  have ready := (v.ready i a).2
  rw [h] at ready
  obtain ⟨w,hw⟩ := ready
  unfold words
  change KeySort.key _ = _
  rw [hw]
  rfl

theorem IsWord.le {v : KeySort.Rows} (h : IsWord v) :
    v.order.le (v.values i) (v.values j) ↔ (words v i).toNat ≤ (words v j).toNat := by
  unfold KeySort.Rows.order
  rw [h]
  change ((words v i).toNat : Int) ≤ ((words v j).toNat : Int) ↔ _
  omega

theorem IsWord.sorted {v : KeySort.Rows} (h : IsWord v)
    (out : Ranked (fun i => (words v i).toNat) v.n src) : Stable.Run v.positions src 0 v.n := by
  refine ⟨fun i low => ⟨Nat.zero_le _,out.bound i low.2⟩,fun i j a b => out.unique i j a.2 b.2,?_⟩
  intro i j _ le low
  have ordered := out.order i j le low
  unfold Before at ordered
  change v.order.le _ _ ∧ (v.order.le _ _ → src i ≤ src j)
  rw [h.le,h.le]
  dsimp only at ordered
  omega

namespace Read

def code : List Instr :=
  [.step (.set 5 (.reg 1)) 1 1,
   .step (.borrowCell 3 0 (.reg 1)) 2 7,
   .step (.borrow 4 3 ⟨true,[0]⟩) 3 3,
   .step (.scalar 2 (.project 4 ⟨true,[]⟩)) 4 4,
   .jump 8,
   .step (.drop 3) 6 6,
   .ret true,
   .ret false,
   .step (.endLoans [4]) 9 9,
   .jump 5]

def args (v : KeySort.Rows) (i : Nat) (k : Option Value) := #[v.slot,reg i,k]

theorem worker {v : KeySort.Rows} (b : Body q code 3) (h : IsWord v) (low : i < v.n) (init : Option Value) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v i init)) m true (args v i (word (words v i))) m := by
  apply StructuralKeys.Owned.returns
  let s := ((Bank.empty.set 0 v.slot).set 1 (reg i)).set 2 init
  refine Produces.start b (n:=6) (s:=s) ?_ rfl
  refine At.write (b.site 0) 5 i.toUInt64 rfl ?_
  refine KeySort.Rows.borrow (b.site 1) v low rfl rfl ?_
  refine Keys.take (b.site 2) (v.ready i low).1 rfl ?_
  rw [h.read low]
  refine At.write (b.site 3) 2 (words v i) rfl (At.jump (b.site 4) ?_)
  let end_ := ((s.put 2 (words v i)).set 3 (ref (v.values i))).set 5 (reg i)
  refine At.advance (b.site 8) (ok := true) (t := end_) (after := m) rfl (At.jump (b.site 9) ?_)
  refine dropRef (b.site 5) (v.values i) rfl ?_
  exact At.finish (b.site 6) (args v i (word (words v i))) rfl ⟨rfl,rfl,rfl⟩

structure Source (p : Checked) where
  callee : Target p
  body : Body callee.proc code 3

def inspect (p : Checked) (q : CheckedProc) (pc : Nat) : Option (Source p) := do
  let t ← target p q pc
  return ⟨t,(← body? t.proc code 3).down⟩

theorem Source.call {v : KeySort.Rows} (g : Source p) (h : IsWord v)
    (site : q.code[pc]? = some (.step (.call g.callee.name [] [0,i,k] []) y z)) (low : index_ < v.n)
    (passed : ([0,i,k].map fun j => (packed n s)[j]!).toArray = args v index_ init)
    (received : ([0,i,k].map fun j => (packed n (Bank.put s k (words v index_)))[j]!).toArray =
      args v index_ (word (words v index_)))
    (more : At p pol q n y m (Bank.put s k (words v index_)) P) : At p pol q n pc m s P := by
  obtain ⟨_,run_⟩ := worker g.body h low init
  exact At.call g.callee site (·.put k (words v index_)) run_ passed (by exact Nat.le_refl 3) (restore_set (by simp) received) more

end Read

end ViveProofs.Libraries.Resident.Cached.Radix
