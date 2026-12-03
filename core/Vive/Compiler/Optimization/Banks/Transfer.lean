-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Retire

/-! Bank identities under the ordered argument transfers of a
call. An argument can be lent while its stack is empty, and the
callee returns its observable words before the caller resumes. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
private instance : Inhabited System.Row := ⟨System.Row.empty 0⟩
variable {ls rs l r : Rows} {xs : List Nat} {w : World} {n i : Nat}

def child (rows : Rows) (args : List Nat) := (args.map fun i => rows[i]!).toArray

def reassign (rows : Rows) (args : List Nat) (out : Rows) :=
  args.zipIdx.foldl (fun (bs : Rows) (i,j) => bs.set! i out[j]!) rows

theorem child_size : (child ls xs).size = xs.length := Scheduler.gather_size ls xs
theorem reassign_size : (reassign ls xs l).size = ls.size := Scheduler.restore_size ls l xs

theorem child_keys (same : keys ls = keys rs) : keys (child ls xs) = keys (child rs xs) := by
  simp only [keys,child,Array.toArray_toList,List.map_map,Function.comp_def]
  apply List.map_congr_left
  exact fun _ _ => read_key same

theorem private_keys (same : keys ls = keys rs) :
    keys (privateBanks w ls n).1 = keys (privateBanks w rs n).1 := by
  simpa [keys,privateBanks,List.map_append]

private theorem assigned (indices : List (Nat × Nat)) (held : keys ls = keys rs) (out : keys l = keys r) :
    keys (indices.foldl (fun (bs : Rows) (i,j) => bs.set! i l[j]!) ls) =
      keys (indices.foldl (fun (bs : Rows) (i,j) => bs.set! i r[j]!) rs) := by
  induction indices generalizing ls rs with
  | nil => exact held
  | cons head _ ih =>
    cases head
    apply ih
    rw [keys_set,keys_set,held,read_key out]

theorem reassign_keys (held : keys ls = keys rs) (out : keys l = keys r) :
    keys (reassign ls xs l) = keys (reassign rs xs r) := assigned _ held out

private theorem Empty.lookup (e : Empty (keys ls) full) (unused : i ∉ full) : (key ls[i]!).saved = [] := by
  by_cases h : i < ls.size
  · rw [getElem!_pos ls i h]
    apply e i _ unused
    simp [keys,h]
  · rw [getElem!_neg ls i h]
    rfl

theorem Empty.child (e : Empty (keys ls) full) (passed : ∀ i ∈ xs, i ∉ full) :
    Empty (keys (privateBanks w (Banks.child ls xs) n).1) [] := by
  intro j k _ hit
  have mem := List.mem_of_getElem? hit
  simp only [keys,privateBanks,Banks.child,Array.toList_append,Array.toArray_toList,List.map_append,List.map_map,Function.comp_def,List.mem_append,List.mem_map] at mem
  rcases mem with ⟨i,member,rfl⟩|⟨_,_,rfl⟩
  · exact e.lookup (passed _ member)
  · rfl

private theorem Empty.set (e : Empty (keys ls) full) (vacant : (key row).saved = []) :
    Empty (keys (ls.set! i row)) full := by
  rw [keys_set]
  intro j v unused hit
  by_cases h : i = j
  · subst i
    have inside := (List.getElem?_eq_some_iff.mp hit).1
    rw [List.getElem?_set_self (by simpa using inside)] at hit
    cases hit
    exact vacant
  · rw [List.getElem?_set_ne h] at hit
    exact e _ _ unused hit

theorem Empty.reassigned (held : Empty (keys ls) full) (out : Empty (keys l) []) :
    Empty (keys (reassign ls xs l)) full :=
  xs.zipIdx.foldlRecOn (motive := fun bs => Empty (keys bs) full) _ held fun _ h pair _ => by
    cases pair
    exact h.set (out.lookup (by simp))

end Vive.Compiler.Optimization.Banks
