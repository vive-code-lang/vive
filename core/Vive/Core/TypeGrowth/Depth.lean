-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Sources
import Vive.Core.TypeBindings

/-! An unwrapped argument forwards a binding at its current rank.
    Every variable under a constructor comes from a strictly lower
    rank. A substitution can thus add at most one template's depth
    per rank increase, regardless of how often it repeats a variable. -/
namespace Vive.Core.TypeGrowth

open TypeBindings (Env)

mutual
  def depth : Ty → Nat
    | .view _ t | .array _ t | .arrayPrefix _ t | .cell t | .buf t | .compact t | .slots t
    | .ref t | .slice t | .destinations t | .destination t => depth t+1
    | .named _ ts => depths ts+1
    | _ => 0

  def depths : List Ty → Nat
    | [] => 0
    | t :: ts => max (depth t) (depths ts)
end

theorem depths_le : depths ts ≤ d ↔ ∀ t ∈ ts, depth t ≤ d := by
  induction ts <;> simp_all [depths,Nat.max_le]

private def Below (env : Env) (limit : Nat) (uses : List (String × Bool)) :=
  ∀ v ∈ uses, depth ((Ty.var v.1).subst env) ≤ limit

private theorem bounded_subst (t : Ty) (env : Env) (limit : Nat) : ∀ wrap, Below env limit (variables t wrap) →
    depth (t.subst env) ≤ depth t + limit := by
  induction t using Ty.rec (motive_2 := fun ts => Below env limit (ts.flatMap fun t => variables t true) →
    depths (ts.map (·.subst env)) ≤ depths ts + limit)
  case nil => simp [depths]
  case cons x xs one rest bound =>
    simp only [List.flatMap_cons] at bound
    have a := one true (fun v m => bound v (List.mem_append_left _ m))
    have b := rest (fun v m => bound v (List.mem_append_right _ m))
    simp only [depths,List.map_cons]
    omega
  case var n =>
    intro wrap ok
    have := ok (n,wrap) (by simp [variables])
    simpa [depth] using this
  case named name ts ih =>
    intro wrap ok
    have := ih (by simpa [variables] using ok)
    simp only [Ty.subst,depth]
    omega
  case array ih | arrayPrefix ih | view ih | destinations ih | destination ih | cell ih | buf ih | slots ih |
    compact ih | ref ih | slice ih =>
    intro wrap ok
    have := ih true (by simpa [variables] using ok)
    simp only [Ty.subst,depth]
    omega
  all_goals simp [Ty.subst,depth]

theorem substitution (t : Ty) (env : Env) (limit : Nat)
    (h : ∀ n g, (n,g) ∈ variables t → depth ((Ty.var n).subst env) ≤ limit) :
    depth (t.subst env) ≤ depth t + limit :=
  bounded_subst t env limit false fun ⟨n,g⟩ m => h n g m

def limit (root template rank : Nat) := root + template*(rank+1)

theorem expands (le : x ≤ y) : limit base template x ≤ limit base template y :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)) _

def Fits (root template : Nat) (r : Vertex → Nat) (proc : String) (env : Env) :=
  ∀ n, depth ((Ty.var n).subst env) ≤ limit root template (r (proc,n))

theorem argument (r : Vertex → Nat) (env : Env) (fits : Fits root template r caller env)
    (width : depth t ≤ template) (link_ : Constrained r caller callee param t) :
    depth (t.subst env) ≤ limit root template (r (callee,param)) := by
  by_cases copy : ∃ n, t = .var n
  · obtain ⟨n,rfl⟩ := copy
    have mark := link_ n false (by simp [variables])
    have le : r (caller,n) ≤ r (callee,param) := mark
    exact Nat.le_trans (fits n) (expands le)
  let before := root + template * r (callee,param)
  have room : depth (t.subst env) ≤ depth t + before := by
    apply substitution
    intro n grow m
    have one := link_ n grow m
    rw [under copy m] at one
    have more : r (caller,n) + 1 ≤ r (callee,param) := one
    exact Nat.le_trans (fits n) (Nat.add_le_add_left (Nat.mul_le_mul_left _ more) _)
  unfold before at room
  unfold limit
  rw [Nat.mul_succ]
  omega

theorem placed {params : List String} {types : List Ty} {f : Ty → Ty}
    (hit : (params.zip (types.map f)).lookup n = some t) : ∃ x, (x,n) ∈ types.zip params ∧ f x = t := by
  induction params generalizing types with
  | nil => simp at hit
  | cons p ps ih =>
    cases types with
    | nil => simp at hit
    | cons x xs =>
      rw [List.map_cons,List.zip_cons_cons,List.lookup_cons] at hit
      by_cases eq : n = p
      · subst p
        simp at hit
        exact ⟨x,List.mem_cons_self,hit⟩
      rw [beq_eq_false_iff_ne.mpr eq] at hit
      obtain ⟨v,m,s⟩ := ih hit
      exact ⟨v,List.mem_cons_of_mem _ m,s⟩

theorem propagated (edges : ∀ t n, (t,n) ∈ args.zip params → Constrained r caller callee n t)
    (fits : Fits root template r caller env) (size_ : depths args ≤ template) :
    Fits root template r callee (params.zip (args.map (·.subst env))) := by
  intro n
  simp only [Ty.subst]
  cases hit : (params.zip (args.map (·.subst env))).lookup n with
  | none => simp [depth]
  | some t =>
    obtain ⟨x,m,rfl⟩ := placed hit
    exact argument _ env fits (depths_le.mp size_ _ (List.of_mem_zip m).1) (edges _ _ m)

theorem site_height (cap : ∀ v, r v ≤ levels) (fits : Fits root template r caller env) (width : depths ts ≤ template) :
    depths (ts.map (·.subst env)) ≤ limit root template (levels + 1) := by
  apply depths_le.mpr
  intro t m
  obtain ⟨x,here,rfl⟩ := List.mem_map.mp m
  have d := depths_le.mp width x here
  have bound := substitution x env (limit root template levels) (fun n _ _ =>
    Nat.le_trans (fits n) (expands (cap (caller,n))))
  unfold limit at bound ⊢
  rw [Nat.mul_succ]
  omega

theorem forwarded (checked : check es = .ok ()) (h : Supplies es caller callee params args)
    (fits : Fits root template (rank es) caller env) (size_ : depths args ≤ template) :
    Fits root template (rank es) callee (params.zip (args.map (·.subst env))) :=
  propagated (fun _ _ => constrained checked h) fits size_

theorem instantiated (fits : Fits root template (rank es) caller env) (width : depths ts ≤ template) :
    depths (ts.map (·.subst env)) ≤ limit root template ((index es).size + 1) :=
  site_height (rank_le _) fits width

end Vive.Core.TypeGrowth
