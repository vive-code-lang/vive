-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Execution
import Vive.Core.Reference.Library.Rearrange.ReverseLoop

/-! The emitted reverse loop has the same moving endpoints as the
selected Core loop. After each exchange, frame locality on the
strictly smaller range preserves the two newly placed residents. -/
namespace Vive.C.Compaction.Rearrange
open Core.Reference.Library.Rearrange.Reverse (loopCost)
variable {w : Worker} {s : State α} {b : Buffer α} {lookup : Lookup}

structure Registers (s : State α) (b : Buffer α) (i j : Nat) : Prop where
  live : ready s b
  left : holds s s4 i
  right : holds s s5 j

def next (s : State α) (b : Buffer α) (i j : Nat) :=
  write (write (s.write a0 (.buffer b)) s4 (i+1)) s5 (j-1)

theorem Registers.next (s : State α) (b : Buffer α) (i j : Nat) : Registers (next s b i j) b (i+1) (j-1) := by
  constructor <;> simp [Rearrange.next,write,ready,holds,a0,s4,s5]

private theorem stop (f : Reverses w e skip) (regs : Registers s b i j) (le : j ≤ i) (fit : i < UInt64.size) :
    Publishes w lookup "L7" s true 2 b := by
  have action := below (yes:="L8") (no:="L12") regs.left regs.right fit (by omega)
  rw [if_neg (Nat.not_lt.mpr le)] at action
  have done_ : Publishes w lookup "L12" s true 1 b := .ret f.fetch regs.live
  exact done_.before f.fetch action

private theorem pair (f : Reverses w e skip) (regs : Registers s b i j)
    (lt : i < j) (hi : j < b.len) (fit : j+1 < UInt64.size) (left : b.data i = some x) (right : b.data j = some y)
    (tail : Publishes w lookup "L7" (next s (swapped b i j x y) i j) true n out) :
    Publishes w lookup "L7" s true (n+5) out := by
  let u := s.write a0 (.buffer (swapped b i j x y))
  have before : holds u s4 i := by simpa [holds,u,s4,a0] using regs.left
  have after : holds (write u s4 (i+1)) s5 j := by simpa [holds,u,write,s4,s5,a0] using regs.right
  have cmp := below (yes:="L8") (no:="L12") regs.left regs.right (by omega) (by omega)
  rw [if_pos lt] at cmp
  have exchange_ := exchangeAt (e:=e) (yes:="L9") (no:="L13") regs.live regs.left regs.right
    (by omega) (by omega) (by omega) hi left right
  have last := tail.jump (pc:="L11") f.fetch
  have back := last.before (pc:="L10") f.fetch (dec after (by omega))
  have advance := back.before (pc:="L9") f.fetch (inc before)
  exact (advance.before (pc:="L8") f.fetch exchange_).before f.fetch cmp

/-- The interval is reversed in the original allocation. Its external
cells preserve even their prior uninitialized contents. -/
theorem Reverses.loop (f : Reverses w e skip) {b : Buffer α} {s : State α} (pre mid post : List α)
    (bound : pre.length + mid.length < UInt64.size)
    (model : b.Models cap (pre ++ mid ++ post).toArray)
    (regs : Registers s b pre.length (pre.length+mid.length-1)) :
    ∃ t, Publishes w lookup "L7" s true (loopCost mid.length) t ∧
      t.Models cap (pre ++ mid.reverse ++ post).toArray ∧ Frame pre.length (pre.length+mid.length) b t := by
  cases mid with
  | nil =>
    rw [show loopCost ([] : List α).length = 2 by change loopCost 0 = 2; decide]
    exact ⟨b,stop f regs (by simp) bound,model,.refl _⟩
  | cons x xs =>
    cases last : xs.getLast? with
    | none =>
      have := List.getLast?_eq_none_iff.mp last
      subst xs
      rw [show loopCost [x].length = 2 by change loopCost 1 = 2; decide]
      exact ⟨b,stop f regs (by simp) (by simpa using Nat.lt_of_succ_lt bound),model,.refl _⟩
    | some y =>
      obtain ⟨rest,rfl⟩ := List.getLast?_eq_some_iff.mp last
      let i := pre.length
      let j := i+rest.length+1
      have top : pre.length + (x::(rest++[y])).length = j+1 := by simp [i,j,Nat.add_assoc]
      rw [top] at bound regs ⊢
      have inside : j < b.len := by rw [model.size]; simp [i,j,Nat.add_assoc]
      obtain ⟨a,d,after⟩ := exchanged pre rest post (x := x) (y := y) (by simpa using model)
      let u := swapped b i j x y
      have layout : u.Models cap ((pre++[y])++rest++x::post).toArray := by simpa using after
      have corner : (pre++[y]).length + rest.length = j := by simp [j,i]; omega
      have live : Registers (next s u i j) u (pre++[y]).length ((pre++[y]).length + rest.length-1) := by
        rw [corner,show (pre++[y]).length=i+1 by simp [i]]
        exact .next _ _ _ _
      obtain ⟨t,run_,final,frame_⟩ := Reverses.loop f (pre++[y]) rest (x::post)
        (by rw [corner]; omega) layout live
      have lt : i < j := by unfold j; omega
      have repeated := pair f regs lt inside bound a d run_
      have count : loopCost (rest.length+1+1) = loopCost rest.length+5 := by unfold loopCost; omega
      refine ⟨t,by simpa [count] using repeated,by simpa using final,?_⟩
      exact (frame_swap b i j (by omega)).trans (frame_.widen (by simp [i]) (by rw [corner]; omega))
termination_by mid.length

end Vive.C.Compaction.Rearrange
