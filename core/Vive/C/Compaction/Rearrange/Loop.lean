-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Execution
import Vive.Core.Reference.Library.Rearrange.ReverseLoop

/-! The emitted reverse loop has the same moving endpoints as the
selected Core loop. After each exchange, frame locality on the
strictly smaller range preserves the two newly placed residents. -/
namespace Vive.C.Compaction.Rearrange
open Core.Reference.Library.Rearrange.Reverse (cost)
variable {w : Worker} {s : State α} {b : Buffer α} {lookup : Lookup}

structure Registers (s : State α) (b : Buffer α) (i j : Nat) : Prop where
  live : ready s b
  left : holds s s4 i
  right : holds s s5 j

def next (s : State α) (t : Buffer α) (i j : Nat) := write ((write s s5 j).write a0 (.buffer t)) s4 (i+1)

theorem Registers.down (h : Registers s b i (j+1)) : Registers (write s s5 j) b i j := by
  refine ⟨?_,?_,State.here _⟩
  · simpa [ready,write,s5,a0] using h.live
  · simpa [holds,write,s5,s4] using h.left

theorem Registers.next (s : State α) (b : Buffer α) (i j : Nat) : Registers (next s b i j) b (i+1) j := by
  constructor <;> simp [Rearrange.next,write,ready,holds,a0,s4,s5]

private theorem stop (f : Reverses w e skip) (regs : Registers s b i i) (fit : i < UInt64.size) :
    Publishes w lookup "L5" s true 2 b := by
  have action := below (yes := "L6") (no := "L11") regs.left regs.right fit fit
  rw [if_neg (Nat.lt_irrefl i)] at action
  have done_ : Publishes w lookup "L11" s true 1 b := .ret f.fetch regs.live
  exact done_.before f.fetch action

private theorem begin_ (f : Reverses w e skip) (regs : Registers s b i (j+1)) (le : i ≤ j) (fit : j+1 < UInt64.size)
    (tail : Publishes w lookup (if i < j then "L8" else "L11") (write s s5 j) true n result) :
    Publishes w lookup "L5" s true (n+3) result := by
  have head := below (yes := "L6") (no := "L11") regs.left regs.right (by omega) fit
  rw [if_pos (show i < j+1 by omega)] at head
  have mid := below (yes := "L8") (no := "L11") regs.down.left regs.down.right (by omega) (by omega)
  have third := tail.before (pc := "L7") f.fetch mid
  have second := third.before (pc := "L6") f.fetch (dec regs.right)
  exact second.before f.fetch head

private theorem oneItem (f : Reverses w e skip) (regs : Registers s b i (i+1)) (fit : i+1 < UInt64.size) :
    Publishes w lookup "L5" s true 4 b := by
  apply begin_ (n := 1) f regs (by omega) fit
  rw [if_neg (Nat.lt_irrefl i)]
  exact .ret f.fetch regs.down.live

private theorem pair (f : Reverses w e skip) (regs : Registers s b i (j+1))
    (lt : i < j) (hi : j < b.len) (fit : j+1 < UInt64.size) (left : b.data i = some x) (right : b.data j = some y)
    (tail : Publishes w lookup "L5" (next s (swapped b i j x y) i j) true n out) :
    Publishes w lookup "L5" s true (n+6) out := by
  let u := write s s5 j
  let t := u.write a0 (.buffer (swapped b i j x y))
  have mid : holds t s4 i := by simpa [holds,t,s4,a0] using regs.down.left
  have action := exchangeAt (e := e) (yes := "L9") (no := "L12") regs.down.live regs.down.left regs.down.right
    (by omega) (by omega) (by omega) hi left right
  have last := tail.jump (pc := "L10") f.fetch
  have update := last.before (pc := "L9") f.fetch (inc mid)
  have exchange_ := update.before (pc := "L8") f.fetch action
  apply begin_ f regs (by omega) fit
  rwa [if_pos lt]

/-- The interval is reversed in the original allocation. Its external
cells preserve even their prior uninitialized contents. -/
theorem Reverses.loop (f : Reverses w e skip) {b : Buffer α} {s : State α} (pre mid post : List α)
    (bound : pre.length + mid.length < UInt64.size)
    (model : b.Models cap (pre ++ mid ++ post).toArray)
    (regs : Registers s b pre.length (pre.length+mid.length)) :
    ∃ t, Publishes w lookup "L5" s true (cost mid.length) t ∧
      t.Models cap (pre ++ mid.reverse ++ post).toArray ∧ Frame pre.length (pre.length+mid.length) b t := by
  cases mid with
  | nil =>
    rw [show cost ([] : List α).length = 2 by change cost 0 = 2; decide]
    exact ⟨b,stop f regs bound,model,.refl _⟩
  | cons x xs =>
    cases last : xs.getLast? with
    | none =>
      have := List.getLast?_eq_none_iff.mp last
      subst xs
      rw [show cost [x].length = 4 by change cost 1 = 4; decide]
      exact ⟨b,oneItem f regs bound,model,.refl _⟩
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
      have live : Registers (next s u i j) u (pre++[y]).length ((pre++[y]).length + rest.length) := by
        rw [corner,show (pre++[y]).length=i+1 by simp [i]]
        exact .next _ _ _ _
      obtain ⟨t,run_,final,frame_⟩ := Reverses.loop f (pre++[y]) rest (x::post)
        (by rw [corner]; omega) layout live
      have lt : i < j := by unfold j; omega
      have repeated := pair f regs lt inside bound a d run_
      have count : cost (rest.length+1+1) = cost rest.length+6 := by unfold cost; omega
      refine ⟨t,by simpa [count] using repeated,by simpa using final,?_⟩
      exact (frame_swap b i j (by omega)).trans (frame_.widen (by simp [i]) (by rw [corner]; omega))
termination_by mid.length

end Vive.C.Compaction.Rearrange
