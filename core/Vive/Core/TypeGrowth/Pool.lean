-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Depth

/-! A finite set of types for each rank. Templates retain their
    authored labels and array sizes, so a bound on nesting alone
    would leave their atomic values unconstrained. Each new level
    substitutes values from the previous pool into the same finite
    list of source templates. This enumeration is proof-only. -/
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
  case array ih | view ih | destinations ih | destination ih | cell ih | buf ih | slots ih |
    compact ih | ref ih | slice ih =>
    intro wrap ok
    have eq := ih true (by simpa [variables] using ok)
    simp only [Ty.subst,eq]
  all_goals simp [Ty.subst]

theorem subst_eq (h : ∀ n ∈ parameters p, (Ty.var n).subst a = (Ty.var n).subst b) : p.subst a = p.subst b :=
  agree p a b false (fun v m => h v.1 (List.mem_map_of_mem m))

def tuples (values : List Ty) : Nat → List (List Ty)
  | 0 => [[]]
  | n+1 => values.flatMap fun x => (tuples values n).map (x :: ·)

theorem present_tuple (inputs : List Ty) (known : inputs ⊆ values) : inputs ∈ tuples values inputs.length := by
  induction inputs with
  | nil => simp [tuples]
  | cons x xs ih =>
    have one := known List.mem_cons_self
    have more := ih (fun _ m => known (List.mem_cons_of_mem _ m))
    exact List.mem_flatMap.mpr ⟨x,one,List.mem_map_of_mem more⟩

private theorem constant_length {xs : List α} {f : α → List β} {k : Nat} (h : ∀ a, (f a).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem tuple_size (xs : List Ty) (n) : (tuples xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    rw [tuples,Nat.pow_succ,Nat.mul_comm]
    exact constant_length fun _ => by simp [ih]

/-- One substitution per distinct variable, shared across the entire tuple. -/
def names (ts : List Ty) := (Std.HashSet.ofList (ts.flatMap parameters)).toList

theorem name_iff : n ∈ names ts ↔ ∃ t ∈ ts, ∃ g, (n,g) ∈ variables t := by
  simp [names,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,parameters]

def choices (ts values : List Ty) : List Env :=
  let ps := names ts
  (tuples values ps.length).map (ps.zip ·)

theorem choice_count (ts values : List Ty) : (choices ts values).length = values.length ^ (names ts).length := by
  simp [choices,tuple_size]

def instances (pattern : Ty) (values : List Ty) := (choices [pattern] values).map pattern.subst

private theorem lookup {ps : List String} (f : String → Ty) (known : n ∈ ps) :
    (ps.zip (ps.map f)).lookup n = some (f n) := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.zip_cons_cons,List.lookup_cons]
    by_cases same : n = x
    · simp [same]
    rw [beq_eq_false_iff_ne.mpr same]
    exact ih ((List.mem_cons.mp known).resolve_left same)

theorem represented (ok : ∀ t ∈ ts, ∀ n g, (n,g) ∈ variables t → (Ty.var n).subst env ∈ xs) :
    ∃ bs ∈ choices ts xs, ∀ t ∈ ts, t.subst bs = t.subst env := by
  let f := fun n => (Ty.var n).subst env
  let args := (names ts).map f
  have values : args ⊆ xs := by
    intro t m
    obtain ⟨n,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,hp,g,mem⟩ := name_iff.mp h
    exact ok _ hp _ _ mem
  have there := present_tuple args values
  have len : args.length = (names ts).length := List.length_map ..
  rw [len] at there
  refine ⟨_,List.mem_map_of_mem there,fun t ht => subst_eq ?_⟩
  intro n pos
  obtain ⟨⟨k,g⟩,h,rfl⟩ := List.mem_map.mp pos
  have known : k ∈ names ts := name_iff.mpr ⟨_,ht,g,h⟩
  simp only [Ty.subst,args,lookup f known,Option.getD_some]
  simp only [f,Ty.subst]

theorem made (ok : ∀ n g, (n,g) ∈ variables p → (Ty.var n).subst env ∈ xs) : p.subst env ∈ instances p xs := by
  obtain ⟨bs,hit,eq⟩ := represented (ts := [p]) (by simpa using ok)
  exact List.mem_map.mpr ⟨bs,hit,eq _ List.mem_cons_self⟩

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

/-- Leaf values include literal types, root arguments and free variables.
    Bare forwarding and literal arguments cannot enlarge this set. -/
def atoms (base ts : List Ty) := unique (base ++ (names ts).map Ty.var ++ ts.filter isGround)

def molds (ts : List Ty) := unique (ts.filter expanding)

def pool (initial templates : List Ty) : Nat → List Ty
  | 0 => atoms initial templates
  | n+1 =>
    let prev := pool initial templates n
    prev ++ (molds templates).flatMap (fun t => instances t prev)

theorem enlarge (le : a ≤ b) : pool base ts a ⊆ pool base ts b := by
  induction le with
  | refl => exact fun _ x => x
  | step _ ih => exact fun _ m => List.mem_append_left _ (ih m)

theorem from_seed (mem : t ∈ base) : t ∈ pool base ts n :=
  enlarge (Nat.zero_le _) (by simp [pool,atoms,mem])

theorem literal (mem : t ∈ ts) (ok : isGround t) : t ∈ pool base ts n :=
  enlarge (Nat.zero_le _) (by simp [pool,atoms,mem,ok])

theorem free (temp : t ∈ ts) (mem : (k,g) ∈ variables t) : Ty.var k ∈ pool base ts n := by
  have h : k ∈ names ts := name_iff.mpr ⟨_,temp,g,mem⟩
  exact enlarge (Nat.zero_le _) (by simp [pool,atoms,h])

theorem put (source : t ∈ ts) (offered : ∀ k g, (k,g) ∈ variables t → (Ty.var k).subst env ∈ pool base ts n) :
    t.subst env ∈ pool base ts (n+1) := by
  by_cases fixed : isGround t
  · rw [ground fixed]; exact literal source fixed
  by_cases var_ : ∃ n, t = .var n
  · obtain ⟨k,rfl⟩ := var_
    exact enlarge (Nat.le_succ _) (offered k false (by simp [variables]))
  have mold : t ∈ molds ts := by simp [molds,source,growth_of var_ fixed]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mold,made offered⟩)

def Permitted (base ts : List Ty) (r : Vertex → Nat) (proc : String) (env : Env) :=
  ∀ n t, env.lookup n = some t → t ∈ pool base ts (r (proc,n))

theorem located (valid : Permitted base ts r q env) (temp : pattern ∈ ts) (member : (n,g) ∈ variables pattern) :
    (Ty.var n).subst env ∈ pool base ts (r (q,n)) := by
  rw [Ty.subst]
  cases hit : env.lookup n
  · exact free temp member
  · exact valid _ _ hit

theorem allowed (valid : Permitted base ts r caller env) (temp : t ∈ ts) (law : Constrained r caller callee slot t) :
    t.subst env ∈ pool base ts (r (callee,slot)) := by
  by_cases fixed : isGround t
  · rw [ground fixed]; exact literal temp fixed
  by_cases copy : ∃ n, t = .var n
  · obtain ⟨n,rfl⟩ := copy
    have used : (n,false) ∈ variables (.var n) := by simp [variables]
    have le : r (caller,n) ≤ r (callee,slot) := law _ _ used
    exact enlarge le (located valid temp used)
  obtain ⟨⟨x,b⟩,hx,hb⟩ := List.any_eq_true.mp (growth_of copy fixed)
  have more := law x b hx
  change b = true at hb
  rw [hb] at more
  change r (caller,x)+1 ≤ r (callee,_) at more
  have bound : r (callee,slot) - 1 + 1 ≤ r (callee,slot) := by omega
  apply enlarge bound
  apply put temp
  intro n g m
  have edge := law n g m
  rw [under copy m] at edge
  change r (caller,n)+1 ≤ r (callee,slot) at edge
  exact enlarge (by omega) (located valid temp m)

theorem transfer (edges : ∀ t n, (t,n) ∈ templates.zip params → Constrained r caller callee n t)
    (valid : Permitted base ts r caller env) (source : templates ⊆ ts) :
    Permitted base ts r callee (params.zip (templates.map (·.subst env))) := by
  intro n t h
  obtain ⟨template,m,rfl⟩ := placed h
  exact allowed valid (source (List.of_mem_zip m).1) (edges _ _ m)

/-- Count the finite family without materializing its members. -/
def bound (initial : Nat) (ts : List Ty) : Nat → Nat
  | 0 => initial
  | n+1 =>
    let previous := bound initial ts n
    previous + (ts.map fun t => previous ^ (names [t]).length).sum

theorem count_pool (base ts : List Ty) (n) : (pool base ts n).length = bound (atoms base ts).length (molds ts) n := by
  induction n <;> simp_all [pool,bound,instances,List.length_flatMap,choice_count]

end Vive.Core.TypeGrowth
