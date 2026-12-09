-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Permissions
import Vive.Core.TypeGrowth

/-! Finiteness of structural permission demand, including recursive
    generic records. A parameter may flow around a cycle unchanged.
    Putting another constructor around it must increase its rank. -/
namespace Vive.Core.Typing.Nominals

def parts : Ty → List Ty
  | .named _ ts => ts
  | .view _ t | .array _ t | .arrayPrefix _ t | .destinations t | .destination t | .cell t | .buf t
  | .slots t | .compact t | .ref t | .slice t => [t]
  | _ => []

theorem smaller (h : u ∈ parts t) : sizeOf u < sizeOf t := by
  cases t <;> simp [parts] at h
  case named n ts => have := List.sizeOf_lt_of_mem h; simp; omega
  all_goals subst u; simp <;> omega

def terms (t : Ty) : List Ty := t :: (parts t).attach.flatMap (fun c => terms c.val)
termination_by sizeOf t
decreasing_by exact smaller c.property

theorem mem_terms : u ∈ terms t ↔ u = t ∨ ∃ c ∈ parts t, u ∈ terms c := by
  rw [terms,List.mem_cons,List.mem_flatMap]; simp

theorem self (t) : t ∈ terms t := mem_terms.mpr (.inl rfl)
theorem nested (h : u ∈ terms t) : terms u ⊆ terms t := by
  rcases mem_terms.mp h with rfl | ⟨c,hc,k⟩
  · simp
  exact fun _ hu => mem_terms.mpr (.inr ⟨c,hc,nested k hu⟩)
termination_by sizeOf t
decreasing_by exact smaller hc

private abbrev Binding := List (String × Ty)

private def variables (t : Ty) :=
  (terms t).filterMap fun | .var name => some name | _ => none

private theorem isVar : name ∈ variables t ↔ Ty.var name ∈ terms t := by
  simp only [variables,List.mem_filterMap]
  constructor
  · rintro ⟨u,hu,eq⟩
    split at eq
    · cases Option.some.inj eq; exact hu
    · contradiction
  · exact fun hit => ⟨_,hit,rfl⟩

theorem subst_parts (h : ∀ n, t ≠ .var n) :
    parts (t.subst bindVars) = (parts t).map (·.subst bindVars) := by
  cases t <;> simp_all [parts,Ty.subst]

private theorem subst_agrees (t : Ty) (a b : Binding)
    (agree : ∀ v ∈ variables t, (Ty.var v).subst a = (Ty.var v).subst b) : t.subst a = t.subst b := by
  have sub : ∀ c ∈ parts t, c.subst a = c.subst b := by
    intro c hc
    apply subst_agrees
    intro v hv
    exact agree v (isVar.mpr <| mem_terms.mpr (.inr ⟨c,hc,isVar.mp hv⟩))
  cases t
  case var name => exact agree name (isVar.mpr (self _))
  case named name args => simp only [Ty.subst]; congr 1; exact List.map_congr_left sub
  all_goals simp [parts] at sub; simp_all [Ty.subst]
termination_by sizeOf t
decreasing_by exact smaller hc

/-- The finite sets in this argument live only in the proof. Permission
    discovery never enumerates substitutions or generates type instances
    that are absent from actual demands. -/
private noncomputable def choices (pool : List Ty) : List String → List Binding
  | [] => [[]]
  | x :: xs => pool.flatMap fun y => (choices pool xs).map ((x,y) :: ·)

private theorem realizes (pool) (xs) (σ : Binding) (inside : ∀ x ∈ xs, (Ty.var x).subst σ ∈ pool) :
    ∃ β ∈ choices pool xs, ∀ x ∈ xs, (Ty.var x).subst σ = (Ty.var x).subst β := by
  induction xs with
  | nil => exact ⟨[],by simp [choices],by simp⟩
  | cons y ys ih =>
    let v := (Ty.var y).subst σ
    obtain ⟨β,yes,agree⟩ := ih fun x hx => inside x (.tail _ hx)
    refine ⟨(y,v) :: β,List.mem_flatMap.mpr ⟨_,inside y List.mem_cons_self,List.mem_map_of_mem yes⟩,?_⟩
    intro x hx
    by_cases eq : x = y
    · subst x; simp [Ty.subst,v]
    have ne : (x == y) = false := by simpa
    simpa [Ty.subst,List.lookup,ne] using agree x ((List.mem_cons.mp hx).resolve_left eq)

private noncomputable def pool (words : List Ty) : Nat → List Ty
  | 0 => words
  | n+1 =>
    let prior := pool words n
    prior ++ words.flatMap fun t => (choices prior (variables t)).map t.subst

private theorem lift (le : i ≤ j) (h : t ∈ pool words i) : t ∈ pool words j := by
  induction j with
  | zero => simpa [Nat.eq_zero_of_le_zero le] using h
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact List.mem_append_left _ (ih (by omega))
    · exact h

private theorem keep (h : t ∈ words) (n : Nat) : t ∈ pool words n := lift (Nat.zero_le n) h

private theorem instantiate (ht : t ∈ words) (args : ∀ x ∈ variables t, (Ty.var x).subst σ ∈ pool words n) :
    t.subst σ ∈ pool words (n+1) := by
  obtain ⟨β,yes,all⟩ := realizes _ _ _ args
  rw [subst_agrees t σ β all]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,List.mem_map_of_mem yes⟩)

open TypeGrowth (Vertex Edge)

private def argsAt (rs : List Record) (name : String) (args : List Ty) :=
  (((findDecl? rs Record.name name).map Record.params).getD []).zip args

private def parameters (rs : List Record) : Std.HashMap String (List String) :=
  rs.foldr (fun r m => m.insert r.name r.params) {}

private theorem indexed (rs : List Record) (name : String) :
    (parameters rs)[name]? = (findDecl? rs Record.name name).map Record.params := by
  simp only [parameters,findDecl?,List.findM?_id]
  induction rs with
  | nil => simp
  | cons r rest ih =>
    by_cases same : r.name = name <;> simp [Std.HashMap.getElem?_insert,same,ih]

private def links (names : Std.HashMap String (List String)) (caller : String) : Ty → List Edge
  | .named n args => ((names[n]?.getD []).zip args).flatMap fun (param,t) =>
    (variables t).map fun x => ⟨(caller,x),(n,param),t != .var x⟩
  | _ => []

def dependencies (rs : List Record) :=
  let names := parameters rs
  rs.flatMap fun r => r.fields.flatMap fun f => (terms f.ty).flatMap (links names r.name)

/-- Recover the original declaration, field, nominal parameter and
    variable occurrence responsible for a growth constraint. -/
inductive Origin (rs : List Record) : Edge → Prop
  | field {r : Record} {f : Field} (declared : r ∈ rs) (source : f ∈ r.fields)
      (site : Ty.named n args ∈ terms f.ty) (slot : (key,t) ∈ (((findDecl? rs Record.name n).map Record.params).getD []).zip args)
      (used : .var x ∈ terms t) : Origin rs ⟨(r.name,x),(n,key),t != .var x⟩

theorem origin_iff : e ∈ dependencies rs ↔ Origin rs e := by
  constructor
  · intro mem
    obtain ⟨r,declared,m⟩ := List.mem_flatMap.mp mem
    obtain ⟨f,source,m⟩ := List.mem_flatMap.mp m
    obtain ⟨t,site,m⟩ := List.mem_flatMap.mp m
    cases t <;> try contradiction
    simp only [links,indexed] at m
    obtain ⟨⟨key,t⟩,slot,m⟩ := List.mem_flatMap.mp m
    obtain ⟨x,used,rfl⟩ := List.mem_map.mp m
    exact .field declared source site slot (isVar.mp used)
  intro h
  cases h with
  | field declared src site arg used =>
    refine List.mem_flatMap.mpr ⟨_,declared,List.mem_flatMap.mpr ⟨_,src,List.mem_flatMap.mpr ⟨_,site,?_⟩⟩⟩
    simp only [links,indexed]
    exact List.mem_flatMap.mpr ⟨_,arg,List.mem_map_of_mem (isVar.mpr used)⟩

def Ranked (rs : List Record) (rank : Vertex → Nat) :=
  ∀ edge ∈ dependencies rs, rank edge.src + (if edge.grows then 1 else 0) ≤ rank edge.dst

private theorem edge_of (ranked : Ranked rs rank) (record : r ∈ rs) (field : f ∈ r.fields)
    (term : .named name ts ∈ terms f.ty) (arg : (v,t) ∈ argsAt rs name ts) (var : x ∈ variables t) :
    rank (r.name,x) + (if t != Ty.var x then 1 else 0) ≤ rank (name,v) := by
  apply ranked ⟨_,_,_⟩
  apply List.mem_flatMap.mpr
  refine ⟨r,record,List.mem_flatMap.mpr ⟨f,field,List.mem_flatMap.mpr ⟨_,term,?_⟩⟩⟩
  simp only [links,indexed]
  exact List.mem_flatMap.mpr ⟨_,arg,List.mem_map_of_mem var⟩

private noncomputable def vocabulary (rs : List Record) (roots : List Ty) :=
  (roots ++ rs.flatMap (fun r => r.fields.map (·.ty))).flatMap terms

private theorem lookup_mem {σ : Binding} (found : σ.lookup x = some t) : (x,t) ∈ σ := by
  induction σ with
  | nil => contradiction
  | cons arg more ih =>
    obtain ⟨y,s⟩ := arg
    simp only [List.lookup] at found
    split at found
    · rename_i same; cases beq_iff_eq.mp same; cases Option.some.inj found; simp
    · exact .tail _ (ih found)

private def Allowed (rs : List Record) (words : List Ty) (rank : Vertex → Nat) (limit : Nat) (t : Ty) :=
  ∀ u ∈ terms t, u ∈ pool words (limit+2) ∧
    ∀ name args, u = .named name args → ∀ arg ∈ argsAt rs name args, arg.2 ∈ pool words (rank (name,arg.1)+1)

private theorem Allowed.sub (h : Allowed rs words rank limit t) (u : v ∈ terms t) :
    Allowed rs words rank limit v := fun _ hv => h _ (nested u hv)

private theorem argument {arg : String × Ty} (mem : arg ∈ argsAt rs name args) :
    arg.2 ∈ terms (.named name args) :=
  mem_terms.mpr (.inr ⟨arg.2,(List.of_mem_zip mem).2,self _⟩)

private theorem allowed_spelling (all : terms t ⊆ words) : Allowed rs words rank limit t := by
  intro u hu
  refine ⟨keep (all hu) _,?_⟩
  rintro name args rfl arg ha
  exact keep (all (nested hu (argument ha))) _

private theorem mapped {bs : Binding} (hit : y ∈ argsAt rs name (ts.map (·.subst bs))) :
    ∃ x ∈ argsAt rs name ts, y = (x.1,x.2.subst bs) := by
  unfold argsAt at *
  generalize ((findDecl? rs Record.name name).map Record.params).getD [] = ns at *
  induction ts generalizing ns <;> cases ns <;> simp at hit
  rcases hit with rfl | later
  · exact ⟨_,List.mem_cons_self,rfl⟩
  rename_i t ts ih _ ns
  obtain ⟨x,hx,eq⟩ := ih ns later
  exact ⟨x,List.mem_cons_of_mem _ hx,eq⟩

private theorem named_after {t : Ty} (h : ∀ v, t ≠ .var v) (named : t.subst σ = .named name args) :
    ∃ xs, t = .named name xs ∧ args = xs.map (·.subst σ) := by
  cases t <;> simp_all [Ty.subst]

private theorem replaced {r : Record} {f : Field} (ranked : Ranked rs rank) (cap : ∀ v, rank v ≤ limit)
    (seen : r ∈ rs) (field : f ∈ r.fields) (inWords : terms f.ty ⊆ words)
    (var : ∀ x ∈ variables f.ty, (Ty.var x).subst σ ∈ pool words (rank (r.name,x)+1) ∧
      Allowed rs words rank limit ((Ty.var x).subst σ))
    (part : t ∈ terms f.ty) : Allowed rs words rank limit (t.subst σ) := by
  by_cases v : ∃ name, t = .var name
  · obtain ⟨x,rfl⟩ := v
    exact (var x (isVar.mpr part)).2
  have shape : ∀ x, t ≠ .var x := by simpa using v
  intro u hit
  rcases mem_terms.mp hit with rfl | ⟨child,member,under⟩
  · have varBound (x) (hx : x ∈ variables t) :=
      (var x (isVar.mpr (nested part (isVar.mp hx)))).1
    refine ⟨instantiate (inWords part) (fun x hx => lift (Nat.succ_le_succ (cap _)) (varBound x hx)),?_⟩
    intro name args eq arg mem
    obtain ⟨xs,rfl,rfl⟩ := named_after shape eq
    obtain ⟨⟨key,term⟩,src,rfl⟩ := mapped mem
    have m := argument src
    have included : ∀ x ∈ variables term, x ∈ variables (.named name xs) :=
      fun x hi => isVar.mpr (nested m (isVar.mp hi))
    by_cases bare : ∃ x, term = .var x
    · obtain ⟨x,rfl⟩ := bare
      have hv : x ∈ variables (.var x) := isVar.mpr (self _)
      have e := edge_of ranked seen field part src hv
      simp at e
      exact lift (Nat.succ_le_succ e) (varBound x (included x hv))
    refine instantiate (inWords (nested part m)) (fun x hx => ?_)
    have ne : term ≠ .var x := fun eq => bare ⟨x,eq⟩
    have e := edge_of ranked seen field part src hx
    simp [ne] at e
    exact lift e (varBound x (included x hx))
  rw [subst_parts shape] at member
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
  have child := nested part (mem_terms.mpr (.inr ⟨c,hc,self c⟩))
  exact replaced ranked cap seen field inWords var child u under
termination_by sizeOf t
decreasing_by exact smaller hc

private theorem fields {r : Record} {f : Field} (ranked : Ranked rs rank) (cap : ∀ v, rank v ≤ limit)
    (seen : findDecl? rs Record.name name = some r) (field : f ∈ r.fields)
    (known : Allowed rs (vocabulary rs roots) rank limit (.named name args)) :
    Allowed rs (vocabulary rs roots) rank limit (f.ty.subst (r.params.zip args)) := by
  have found : rs.find? (fun p => p.name == name) = some r := by
    simpa [findDecl?,List.findM?_id] using seen
  have here : r ∈ rs := List.mem_of_find?_eq_some found
  have eq : r.name = name := by have := List.find?_some found; simpa using this
  have included : terms f.ty ⊆ vocabulary rs roots := by
    intro t ht
    apply List.mem_flatMap.mpr
    exact ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,here,List.mem_map_of_mem field⟩),ht⟩
  refine replaced ranked cap here field included ?_ (self _)
  intro x hx
  cases hit : (r.params.zip args).lookup x with
  | none =>
    simp only [Ty.subst,hit,Option.getD_none]
    have sub := isVar.mp hx
    exact ⟨keep (included sub) _,allowed_spelling fun _ m => included (nested sub m)⟩
  | some a =>
    simp only [Ty.subst,hit,Option.getD_some]
    have arg : (x,a) ∈ argsAt rs name args := by simpa [argsAt,seen] using lookup_mem hit
    rw [eq]
    exact ⟨(known _ (self _)).2 name args rfl (x,a) arg,known.sub (argument arg)⟩

theorem named_children {k : Duty} (hit : u ∈ (k.children rs (.named name args)).getD []) :
    ∃ r, findDecl? rs Record.name name = some r ∧ ∃ f ∈ r.fields, f.ty.subst (r.params.zip args) = u := by
  cases h : findDecl? rs Record.name name with
  | none => simp [Duty.children,h] at hit
  | some r =>
    refine ⟨r,rfl,?_⟩
    have field : u ∈ (r.fieldsAt args).map (·.ty) := by
      cases k <;> simp [Duty.children,h,guard] at hit
      all_goals repeat' first | exact hit | contradiction | split at hit | simp at hit
      obtain ⟨f,hf,eq⟩ := hit
      unfold Record.orderFieldsAt at hf
      simp_all
      exact ⟨f,hf.1,eq⟩
    simpa [Record.fieldsAt] using field

private theorem no_child (p : Prop) [Decidable p] : ((if p then some [] else none) : Option (List Ty)).getD [] = [] := by split <;> rfl

/-- A finite universe closed under type arguments, element types and
    fields instantiated with the arguments of each nominal value. -/
structure Shapes (rs : List Record) (roots types : List Ty) : Prop where
  initial : roots ⊆ types
  components : ∀ t ∈ types, parts t ⊆ types
  fields : ∀ n as, Ty.named n as ∈ types → ∀ r, findDecl? rs Record.name n = some r →
    ∀ f ∈ r.fields, f.ty.subst (r.params.zip as) ∈ types

theorem finite_types (ranked : Ranked rs rank) (cap : ∀ v, rank v ≤ limit) (roots : List Ty) :
    ∃ types, Shapes rs roots types := by
  classical
  let words := vocabulary rs roots
  let types := (pool words (limit+2)).filter fun t => decide (Allowed rs words rank limit t)
  have mem (t) : t ∈ types ↔ Allowed rs words rank limit t := by
    simp only [types,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun ok => ⟨(ok _ (self t)).1,ok⟩⟩
  refine ⟨types,?_,?_,?_⟩
  · intro t ht
    exact (mem t).mpr (allowed_spelling (fun _ h => List.mem_flatMap.mpr ⟨t,List.mem_append_left _ ht,h⟩))
  · intro t h v in_
    exact (mem v).mpr (((mem t).mp h).sub (mem_terms.mpr (.inr ⟨v,in_,self v⟩)))
  · intro n as h r row f here
    exact (mem _).mpr (fields ranked cap row here ((mem _).mp h))

theorem Shapes.fieldsAt {rs : List Record} (s : Shapes rs roots types) (base : Ty.named n args ∈ types)
    (row : rs.find? (·.name == n) = some r) (m : f ∈ r.fieldsAt args) : f.ty ∈ types := by
  obtain ⟨_,here,rfl⟩ := List.mem_map.mp m
  apply s.fields n args base _ _ _ here
  simpa [findDecl?,List.findM?_id] using row

private theorem Shapes.continues {k : Duty} (s : Shapes rs roots types)
    (h : t ∈ types) (hit : u ∈ (k.children rs t).getD []) : u ∈ types := by
  cases t
  case named name args =>
    obtain ⟨r,seen,f,field,rfl⟩ := named_children hit
    exact s.fields _ _ h r seen f field
  all_goals apply s.components _ h
  all_goals unfold Duty.children at hit
  all_goals simp [no_child] at hit
  all_goals split at hit <;> simp_all [parts]

theorem finite (ranked : Ranked rs rank) (cap : ∀ v, rank v ≤ limit) (roots : List Permit) :
    ∃ allowed : List Permit, roots ⊆ allowed ∧ ∀ c ∈ allowed, ∀ u ∈ (c.1.children rs c.2).getD [],
      (c.1,u) ∈ allowed := by
  obtain ⟨types,shape⟩ := finite_types ranked cap (roots.map Prod.snd)
  let allowed := (roots.map Prod.fst).flatMap fun k => types.map (k,·)
  have mem (k t) : (k,t) ∈ allowed ↔ k ∈ roots.map Prod.fst ∧ t ∈ types := by simp [allowed]
  refine ⟨allowed,?_,?_⟩
  · rintro ⟨k,t⟩ hit
    exact (mem k t).mpr ⟨List.mem_map_of_mem hit,shape.initial (List.mem_map_of_mem hit)⟩
  rintro ⟨k,t⟩ h u hu
  obtain ⟨effect,good⟩ := (mem _ _).mp h
  exact (mem _ _).mpr ⟨effect,shape.continues good hu⟩

end Vive.Core.Typing.Nominals
