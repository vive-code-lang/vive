-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Pool
import Vive.Core.Typing.Nominals

/-! Interface dispatch may project a constructor's arguments from a
    substituted receiver. Closing the source vocabulary under subterms
    makes every ranked pool closed under those projections as well. -/
namespace Vive.Core.TypeGrowth

open Typing.Nominals (terms parts self nested mem_terms smaller)
open TypeBindings (Env)

def vocabulary (xs : List Ty) := xs.flatMap terms
def Subclosed (xs : List Ty) := ∀ t ∈ xs, terms t ⊆ xs

theorem vocabulary_closed (ts : List Ty) : Subclosed (vocabulary ts) := by
  intro t m u part
  obtain ⟨r,hit,sub⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨_,hit,Typing.Nominals.nested sub part⟩

theorem original (ts : List Ty) : ts ⊆ vocabulary ts :=
  fun t m => List.mem_flatMap.mpr ⟨t,m,self _⟩

theorem component (child : u ∈ parts t) : u ∈ terms t := mem_terms.mpr (.inr ⟨_,child,self _⟩)

theorem component_depth (child : u ∈ parts t) : depth u < depth t := by
  cases t <;> simp [parts] at child
  case named n ts =>
    have := depths_le.mp (Nat.le_refl (depths ts)) _ child
    simp only [depth]; omega
  all_goals simp [child,depth]

theorem sub_depth (m : u ∈ terms t) : depth u ≤ depth t := by
  rcases mem_terms.mp m with rfl | ⟨c,h,hit⟩
  · exact Nat.le_refl _
  exact Nat.le_trans (sub_depth hit) (Nat.le_of_lt (component_depth h))
termination_by sizeOf t
decreasing_by exact smaller h

private theorem wrap (t : Ty) : (variables t true).isEmpty = isGround t := by cases t <;> simp [variables,isGround]

private theorem ground_child (ok : isGround t) (mem : c ∈ parts t) : isGround c := by
  rw [←wrap c]
  cases t <;> simp [parts] at mem
  case named name args =>
    have empty : (args.flatMap fun t => variables t true) = [] := by simpa [isGround,variables] using ok
    have sub : variables c true ⊆ [] := by
      intro x m
      rw [←empty]
      exact List.mem_flatMap.mpr ⟨c,mem,m⟩
    simpa using sub
  all_goals simpa [isGround,variables,mem] using ok

theorem ground_part (ok : isGround t) (part : u ∈ terms t) : isGround u := by
  rcases mem_terms.mp part with rfl | ⟨c,h,hit⟩
  · exact ok
  exact ground_part (ground_child ok h) hit
termination_by sizeOf t
decreasing_by exact smaller h

private theorem from_tuple (mem : xs ∈ tuples values k) : xs ⊆ values := by
  induction k generalizing xs with
  | zero => simp [tuples] at mem; simp [mem]
  | succ k ih =>
    obtain ⟨v,hv,m⟩ := List.mem_flatMap.mp mem
    obtain ⟨vs,hm,rfl⟩ := List.mem_map.mp m
    exact fun x h => (List.mem_cons.mp h).elim (fun eq => eq ▸ hv) (fun e => ih hm e)

def Assigns (env : Env) (xs : List Ty) := ∀ n t, env.lookup n = some t → t ∈ xs

theorem assigned (mem : env ∈ choices ts xs) : Assigns env xs := by
  obtain ⟨ys,m,rfl⟩ := List.mem_map.mp mem
  intro n t lookup
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
  have used : (n,t) ∈ (names ts).zip ys := by rw [eq]; simp
  exact from_tuple m (List.of_mem_zip used).2

private theorem available (env : Assigns bs (pool base ts k)) (temp : t ∈ ts) (used : (n,g) ∈ variables t) :
    (Ty.var n).subst bs ∈ pool base ts k := by
  rw [Ty.subst]
  cases h : bs.lookup n
  · exact free temp used
  · exact env _ _ h

private theorem replaced (closed : Subclosed ts) (prev : Subclosed (pool base ts k))
    (env : Assigns bs (pool base ts k)) (temp : t ∈ ts) (part : u ∈ terms (t.subst bs)) : u ∈ pool base ts (k+1) := by
  by_cases leaf : ∃ n, t = .var n
  · obtain ⟨n,rfl⟩ := leaf
    have m := available (n := n) (g := false) env temp (by simp [variables])
    exact enlarge (Nat.le_succ _) (prev _ m part)
  rcases mem_terms.mp part with rfl | ⟨c,h,inside⟩
  · exact put temp (fun _ _ => available env temp)
  rw [Typing.Nominals.subst_parts (by simpa using leaf)] at h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact replaced closed prev env (closed _ temp (component hx)) inside
termination_by sizeOf t
decreasing_by exact smaller hx

theorem pool_closed (roots : Subclosed base) (literals : Subclosed ts) (k : Nat) : Subclosed (pool base ts k) := by
  induction k with
  | zero =>
    intro t m u part
    simp only [pool,atoms,member,List.mem_append] at m
    rcases m with (r | var_) | ground_
    · exact from_seed (roots _ r part)
    · obtain ⟨x,m,rfl⟩ := List.mem_map.mp var_
      have same : u = .var x := by rw [mem_terms] at part; simpa [parts] using part
      obtain ⟨_,temp,_,v⟩ := name_iff.mp m
      exact same ▸ free temp v
    obtain ⟨h,ok⟩ := List.mem_filter.mp ground_
    exact literal (literals _ h part) (ground_part ok part)
  | succ n ih =>
    intro t m u part
    rcases List.mem_append.mp m with prev | inst
    · exact List.mem_append_left _ (ih _ prev part)
    obtain ⟨s,source,m⟩ := List.mem_flatMap.mp inst
    have template : s ∈ ts := (List.mem_filter.mp ((member ..).mp source)).1
    obtain ⟨bs,h,rfl⟩ := List.mem_map.mp m
    exact replaced literals ih (assigned h) template part

/-- Each concrete argument is a subterm of its corresponding instantiated
    template. This covers both forwarding and unpacking a nominal receiver. -/
inductive Projection (env : Env) : List Ty → List Ty → Prop
| nil : Projection env [] []
| cons (part : value ∈ terms (t.subst env)) (tail : Projection env ts rest) : Projection env (t::ts) (value::rest)

namespace Projection

theorem apply_ (ts : List Ty) (env) : Projection env ts (ts.map (·.subst env)) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .cons (self _) ih

theorem projected (parts_ : args ⊆ terms (t.subst env)) : Projection env (List.replicate args.length t) args := by
  induction args with
  | nil => exact .nil
  | cons x xs ih => exact .cons (parts_ List.mem_cons_self) (ih fun _ m => parts_ (List.mem_cons_of_mem _ m))

theorem size (h : Projection env ts args) : depths args ≤ depths (ts.map (·.subst env)) := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons m _ ih =>
    have one := sub_depth m
    simp only [depths,List.map_cons]
    omega

theorem position {ps : List String} (h : Projection env ts args) (hit : (ps.zip args).lookup n = some t) :
    ∃ x, (x,n) ∈ ts.zip ps ∧ t ∈ terms (x.subst env) := by
  induction h generalizing ps with
  | nil => simp at hit
  | cons m _ ih =>
    cases ps with
    | nil => simp at hit
    | cons key keys =>
      rw [List.zip_cons_cons,List.lookup_cons] at hit
      by_cases same : n = key
      · subst key
        simp at hit
        cases hit; exact ⟨_,List.mem_cons_self,m⟩
      rw [beq_eq_false_iff_ne.mpr same] at hit
      obtain ⟨x,slot,part⟩ := ih hit
      exact ⟨x,List.mem_cons_of_mem _ slot,part⟩

end Projection
end Vive.Core.TypeGrowth
