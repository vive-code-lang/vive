-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Depth

/-! Simultaneous substitutions from a separate finite set of values
    for each variable. The number of assignments is the product over
    the distinct variables used in the entire argument tuple. -/
namespace Vive.Core.TypeGrowth

open TypeBindings (Env)

def parameters (t : Ty) := (variables t).map Prod.fst

private def Same (a b : Env) (vars : List (String × Bool)) :=
  ∀ x ∈ vars, (Ty.var x.1).subst a = (Ty.var x.1).subst b

private theorem agree (p : Ty) (a b : Env) : ∀ wrap, Same a b (variables p wrap) → p.subst a = p.subst b := by
  induction p using Ty.rec (motive_2 := fun ts => Same a b (ts.flatMap fun t => variables t true) →
    ts.map (·.subst a) = ts.map (·.subst b))
  case nil => simp
  case cons x xs one rest h =>
    have known := one true (fun v m => h _ (List.mem_append_left _ m))
    have tail := rest (fun v m => h _ (List.mem_append_right _ m))
    rw [List.map_cons,List.map_cons,known,tail]
  case var n =>
    intro wrap ok
    exact ok (n,wrap) (by simp [variables])
  case named name ts ih =>
    intro wrap ok
    have eq := ih (by simpa [variables] using ok)
    simp only [Ty.subst,eq]
  case array ih | arrayPrefix ih | view ih | destinations ih | destination ih | cell ih | buf ih | slots ih |
    compact ih | ref ih | slice ih =>
    intro wrap ok
    have eq := ih true (by simpa [variables] using ok)
    simp only [Ty.subst,eq]
  all_goals simp [Ty.subst]

theorem subst_eq (h : ∀ n ∈ parameters p, (Ty.var n).subst a = (Ty.var n).subst b) : p.subst a = p.subst b :=
  agree p a b false (fun v m => h v.1 (List.mem_map_of_mem m))

private theorem constant_length {xs : List α} {f : α → List β} {k : Nat} (h : ∀ a, (f a).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]

/-- One substitution per distinct variable, shared across the entire tuple. -/
def names (ts : List Ty) := (Std.HashSet.ofList (ts.flatMap parameters)).toList

theorem name_iff : n ∈ names ts ↔ ∃ t ∈ ts, ∃ g, (n,g) ∈ variables t := by
  simp [names,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,parameters]

def contexts (domain : String → List Ty) : List String → List Env
  | [] => [[]]
  | k :: ks => (domain k).flatMap fun t => (contexts domain ks).map ((k,t) :: ·)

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

private theorem realize (needed : ∀ n ∈ ps, (Ty.var n).subst env ∈ values n) :
    ∃ bs ∈ contexts values ps, ∀ n ∈ ps, bs.lookup n = some ((Ty.var n).subst env) := by
  induction ps with
  | nil => exact ⟨[],List.mem_cons_self,by simp⟩
  | cons p ps ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp needed
    obtain ⟨tail,m,all⟩ := ih rest
    refine ⟨_,List.mem_flatMap.mpr ⟨_,one,List.mem_map_of_mem m⟩,fun n h => ?_⟩
    rw [List.lookup_cons]
    by_cases same : n = p
    · simp [same]
    rw [beq_eq_false_iff_ne.mpr same]
    exact all n ((List.mem_cons.mp h).resolve_left same)

theorem represent (ok : ∀ n ∈ names ts, (Ty.var n).subst env ∈ values n) :
    ∃ bs ∈ contexts values (names ts), ∀ t ∈ ts, t.subst bs = t.subst env := by
  obtain ⟨bs,m,hit⟩ := realize ok
  refine ⟨bs,m,fun t h => subst_eq (fun n pos => ?_)⟩
  obtain ⟨⟨k,g⟩,here,rfl⟩ := List.mem_map.mp pos
  have known := hit k (name_iff.mpr ⟨_,h,_,here⟩)
  rw [Ty.subst,known]; rfl

private theorem no_subst (t : Ty) : t.subst [] = t := by
  induction t using Ty.rec (motive_2 := fun ts => ts.map (·.subst []) = ts)
  all_goals simp_all [Ty.subst]

theorem ground (ok : isGround t) : t.subst env = t := by
  have empty : parameters t = [] := by simp [parameters,List.isEmpty_iff.mp ok]
  exact (subst_eq (b := []) (by simp [empty])).trans (no_subst t)

def unique [BEq α] [Hashable α] (xs : List α) := (Std.HashSet.ofList xs).toList

@[simp] theorem member [BEq α] [Hashable α] [LawfulBEq α] (x : α) (xs : List α) :
    x ∈ unique xs ↔ x ∈ xs := by
  simp [unique,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

def expanding (t : Ty) := (variables t).any Prod.snd

theorem growth_of (other : ¬∃ n, t = Ty.var n) (exists_ : ¬isGround t) : expanding t := by
  have nonempty : variables t ≠ [] := by simpa [isGround,List.isEmpty_iff] using exists_
  cases h : variables t with
  | nil => contradiction
  | cons v rest =>
    have mem : v ∈ variables t := h ▸ List.mem_cons_self
    exact List.any_eq_true.mpr ⟨v,mem,under other mem⟩

end Vive.Core.TypeGrowth
