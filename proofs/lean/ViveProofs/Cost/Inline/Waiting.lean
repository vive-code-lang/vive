-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.DeclarationOrder
import ViveProofs.Cost.Worklist

/-! Count suspended rows by provider name. Delaying a row contributes at most its weight. Waking a provider recovers all of its suspended rows. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

open Worklist (weight weight_cons)

theorem weight_mono {f g : α → Nat} (sub : ∀ a ∈ xs, f a ≤ g a) : weight f xs ≤ weight g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp sub
    exact Nat.add_le_add one (ih rest)

def deps (r : Record) := r.fields.flatMap fun f=>Check.recordDeps f.ty

def mentions (r : Record) := r.name :: deps r

def names (rows : Array Record) := (Std.HashSet.ofList (rows.toList.flatMap mentions)).toList

private theorem nodup (rows : Array Record) : (names rows).Nodup := by
  simpa only [names,List.Nodup,beq_eq_false_iff_ne] using (Std.HashSet.ofList (rows.toList.flatMap mentions)).distinct_toList

theorem counted (rows : Array Record) (i : Fin rows.size) : rows[i].name ∈ names rows := by
  simp only [names,Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem]
  exact List.mem_flatMap.mpr ⟨_,Array.mem_toList.mpr (Array.getElem_mem i.isLt),List.mem_cons_self⟩

theorem mentioned (rows : Array Record) (i : Fin rows.size) (m : n ∈ deps rows[i]) : n ∈ names rows := by
  simp only [names,Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem]
  exact List.mem_flatMap.mpr ⟨_,Array.mem_toList.mpr (Array.getElem_mem i.isLt),List.mem_cons_of_mem _ m⟩

def debt (rows : Array Record) (cost : Fin rows.size → Nat) (w : Waiting rows.size) :=
  weight (fun n => weight cost (w.getD n [])) (names rows)

private theorem adjusted {f g : String → Nat} (nd : xs.Nodup) (m : x ∈ xs)
    (same : ∀ n, n ≠ x → f n = g n) : weight f xs + g x = weight g xs + f x := by
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    simp only [weight_cons]
    rcases List.mem_cons.mp m with rfl | later
    · have eq : weight f ys = weight g ys := congrArg List.sum (List.map_congr_left (fun n h =>
        same n (fun e => fresh (e ▸ h))))
      omega
    have ih := ih rest later
    have one := same y (fun h => fresh (h.symm ▸ later))
    omega

theorem debt_le {f g : Fin rows.size → Nat} (sub : ∀ i, f i ≤ g i) : debt rows f ws ≤ debt rows g ws :=
  weight_mono (fun _ _=>weight_mono fun i _=>sub i)

theorem delayed (w : Waiting n) (name : String) (i) (key) :
    (delay w name i).getD key [] = if name = key then i :: w.getD name [] else w.getD key [] := by
  by_cases eq_ : name = key <;> simp [delay,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_alter,eq_]

theorem erased (w : Waiting n) (name key) :
    (w.erase name).getD key [] = if name = key then [] else w.getD key [] := by
  by_cases eq_ : name = key <;> simp [Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_erase,eq_]

theorem debt_delay (rows : Array Record) (cost) (w : Waiting rows.size) (name i) :
    debt rows cost (delay w name i) ≤ debt rows cost w + cost i := by
  let f := fun n => weight cost ((delay w name i).getD n [])
  let g := fun n => weight cost (w.getD n [])
  have same (n : String) (other : n ≠ name) : f n = g n := by simp [f,g,delayed,Ne.symm other]
  change weight f (names rows) ≤ weight g (names rows) + cost i
  by_cases m : name ∈ names rows
  · have eq_ := adjusted (nodup rows) m same
    have one : f name = g name + cost i := by simp [f,g,delayed,Nat.add_comm]
    omega
  have eq_ : weight f (names rows) = weight g (names rows) :=
    congrArg List.sum (List.map_congr_left fun n h=> same n (fun e=> m (e ▸ h)))
  omega

theorem debt_wake (rows : Array Record) (cost) (w : Waiting rows.size) (i : Fin rows.size) :
    debt rows cost (w.erase rows[i].name) + weight cost (w.getD rows[i].name []) = debt rows cost w := by
  let k := rows[i].name
  let f := fun n => weight cost ((w.erase k).getD n [])
  let g := fun n => weight cost (w.getD n [])
  have same (n : String) (other : n ≠ k) : f n = g n := by simp [f,g,erased,Ne.symm other]
  have eq_ := adjusted (nodup rows) (show k ∈ _ from counted rows i) same
  have none_ : f k = 0 := by simp [f,erased]
  rw [none_,Nat.add_zero] at eq_
  exact eq_

@[simp] theorem debt_empty (rows : Array Record) (cost) : debt rows cost {} = 0 := by
  unfold debt
  simp only [Std.HashMap.getD_empty,Worklist.weight_nil]
  induction names rows <;> simp_all

end ViveProofs.Cost.Inline
