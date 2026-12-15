-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Depth
import Vive.Core.TypeGrowth.Parameters

/-! Simultaneous substitutions from a separate finite set of values
    for each variable. The number of assignments is the product over
    the distinct variables used in the entire argument tuple. -/
namespace Vive.Core.TypeGrowth

private theorem constant_length {xs : List α} {f : α → List β} {k : Nat} (h : ∀ a, (f a).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]

def unique [BEq α] [Hashable α] (xs : List α) := (Std.HashSet.ofList xs).toList

@[simp] theorem member [BEq α] [Hashable α] [LawfulBEq α] (x : α) (xs : List α) :
    x ∈ unique xs ↔ x ∈ xs := by
  simp [unique,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

/-- One substitution per distinct variable, shared across the entire tuple. -/
def names (ts : List Ty) := unique (ts.flatMap parameters)

theorem name_iff : n ∈ names ts ↔ ∃ t ∈ ts, ∃ g, (n,g) ∈ variables t := by
  simp [names,parameters]

def quantity (width : String → Nat) : List String → Nat
  | [] => 1
  | n::ns => width n * quantity width ns

theorem context_count (options : String → List Ty) (ps : List String) :
    (contexts options ps).length = quantity (fun n => (options n).length) ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih => exact constant_length fun _ => by simp [ih]

theorem expanded (sub : ∀ n, a n ⊆ b n) (ps) : contexts a ps ⊆ contexts b ps := by
  induction ps with
  | nil => simp [contexts]
  | cons x xs ih =>
    intro _ m
    obtain ⟨t,ht,m⟩ := List.mem_flatMap.mp m
    obtain ⟨tail,h,rfl⟩ := List.mem_map.mp m
    exact List.mem_flatMap.mpr ⟨t,sub x ht,List.mem_map_of_mem (ih h)⟩

theorem represent (ok : ∀ n ∈ names ts, (Ty.var n).subst env ∈ values n) :
    ∃ bs ∈ contexts values (names ts), ∀ t ∈ ts, t.subst bs = t.subst env := by
  obtain ⟨bs,m,hit⟩ := realize ok
  refine ⟨bs,m,fun t h => subst_eq (fun n pos => ?_)⟩
  exact hit n ((member _ _).mpr (List.mem_flatMap.mpr ⟨t,h,pos⟩))

theorem ground_iff (t : Ty) (w : Bool) : isGround t ↔ variables t w = [] := by
  induction t using Ty.rec (motive_2 := fun ts =>
    (∀ t ∈ ts, isGround t) ↔ (ts.flatMap fun t => variables t true) = []) generalizing w
  case nil => simp
  case cons x xs one rest => simp only [List.forall_mem_cons,List.flatMap_cons,List.append_eq_nil_iff,one true,rest]
  case named n ts ih =>
    rw [isGround, Ty.anyTerm.eq_def]
    simpa [isGround, variables, Ty.anyTerms_eq, List.any_eq_false] using ih
  all_goals rw [isGround, Ty.anyTerm.eq_def]
  all_goals simp [Ty.inner?, variables]
  all_goals rename_i ih; simpa [isGround] using ih true

theorem ground (ok : isGround t) : t.subst env = t := by
  have empty : parameters t = [] := by simp [parameters,(ground_iff t false).mp ok]
  exact (subst_eq (b := []) (by simp [empty])).trans (Ty.subst_empty t)

def expanding (t : Ty) := (variables t).any Prod.snd

theorem growth_of (other : ¬∃ n, t = Ty.var n) (exists_ : ¬isGround t) : expanding t := by
  have nonempty : variables t ≠ [] := fun empty => exists_ ((ground_iff t false).mpr empty)
  cases h : variables t with
  | nil => contradiction
  | cons v rest =>
    have mem : v ∈ variables t := h ▸ List.mem_cons_self
    exact List.any_eq_true.mpr ⟨v,mem,under other mem⟩

end Vive.Core.TypeGrowth
