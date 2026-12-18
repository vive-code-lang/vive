-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Nominals.Edges
import Vive.Core.Typing.Duties
import Vive.Core.TypeGrowth.Parameters

/-! Finiteness of structural permission demand, including recursive
    generic records. A parameter may flow around a cycle unchanged.
    Putting another constructor around it must increase its rank. -/
namespace Vive.Core.Typing.Nominals
open TypeGrowth (parameters parameter_iff)

/-- Only the finiteness proof enumerates substitutions. Permission discovery
    follows the instances reached by actual demands. -/
private noncomputable def pool (words : List Ty) : Nat → List Ty
  | 0 => words
  | n+1 =>
    let prior := pool words n
    prior ++ words.flatMap fun t => (TypeGrowth.contexts (fun _ => prior) (parameters t)).map t.subst

private theorem lift (le : i ≤ j) (h : t ∈ pool words i) : t ∈ pool words j := by
  induction j with
  | zero => simpa [Nat.eq_zero_of_le_zero le] using h
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact List.mem_append_left _ (ih (by omega))
    · exact h

private theorem keep (h : t ∈ words) (n : Nat) : t ∈ pool words n := lift (Nat.zero_le n) h

private theorem instantiate (ht : t ∈ words) (args : ∀ x ∈ parameters t, (Ty.var x).subst σ ∈ pool words n) :
    t.subst σ ∈ pool words (n+1) := by
  obtain ⟨β,yes,all⟩ := TypeGrowth.realize (values := fun _ => pool words n) args
  rw [←TypeGrowth.subst_eq all]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,List.mem_map_of_mem yes⟩)

open TypeGrowth (Vertex Edge)

private def argsAt (rs : List Record) (name : String) (args : List Ty) :=
  (((findDecl? rs Record.name name).map Record.params).getD []).zip args

theorem dependencies_eq (rs : List Record) :
    dependencies rs = (Check.NominalGrowth.edges rs (findDecl? rs Record.name)).reverse := by
  simp only [dependencies,RecordIndex.lookup_eq]

private theorem prepend (xs : List α) (f : α → List β) (seed : List β) :
    xs.foldl (fun ys x => (f x).reverse ++ ys) seed = (xs.flatMap f).reverse ++ seed := by
  induction xs generalizing seed <;> simp [*]

/-- The arcs emitted by one nominal site, in parameter order. -/
noncomputable def fieldArcs (ns : Check.NominalGrowth.Records) (caller : String) : Ty → List Edge
  | .named n args => TypeGrowth.arcs caller n (((ns n).map Record.params).getD []) args
  | _ => []

theorem fieldInstances_eq (ns caller seed t) :
    Check.fieldInstances ns caller seed t = ((terms t).flatMap (fieldArcs ns caller)).reverse ++ seed := by
  rw [Check.fieldInstances,foldNamed_eq,←prepend]
  congr 1
  funext before u
  cases u
  case named n args => cases args <;> simp [onNamed,fieldArcs,TypeGrowth.add_eq,TypeGrowth.arcs]
  all_goals rfl

private theorem emitted (rs : List Record) :
    dependencies rs = rs.flatMap fun r => r.fields.flatMap fun f =>
      (terms f.ty).flatMap (fieldArcs (findDecl? rs Record.name) r.name) := by
  simp only [dependencies_eq,Check.NominalGrowth.edges,fieldInstances_eq,prepend,
    List.append_nil,List.reverse_reverse]

private theorem swap {xs : List α} {ys : List β} (mem : (x,y) ∈ xs.zip ys) : (y,x) ∈ ys.zip xs := by
  simpa only [List.mem_iff_getElem?,List.getElem?_zip_eq_some,and_comm] using mem

/-- Recover the original declaration, field, nominal parameter and
    variable occurrence responsible for a growth constraint. -/
inductive Origin (rs : List Record) : Edge → Prop
  | field {r : Record} {f : Field} (declared : r ∈ rs) (source : f ∈ r.fields)
      (site : Ty.named n args ∈ terms f.ty) (slot : (key,t) ∈ (((findDecl? rs Record.name n).map Record.params).getD []).zip args)
      (used : .var x ∈ terms t) : Origin rs ⟨(r.name,x),(n,key),t != .var x⟩

theorem origin_iff : e ∈ dependencies rs ↔ Origin rs e := by
  rw [emitted]
  constructor
  · intro mem
    obtain ⟨r,declared,m⟩ := List.mem_flatMap.mp mem
    obtain ⟨f,source,m⟩ := List.mem_flatMap.mp m
    obtain ⟨t,site,m⟩ := List.mem_flatMap.mp m
    cases t <;> try contradiction
    obtain ⟨⟨arg,key⟩,slot,m⟩ := List.mem_flatMap.mp m
    obtain ⟨⟨x,grow⟩,used,rfl⟩ := List.mem_map.mp m
    obtain ⟨hit,rfl⟩ := (TypeGrowth.variable_iff arg false).mp used
    exact .field declared source site (swap slot) hit
  intro h
  cases h with
  | field declared src site arg used =>
    refine List.mem_flatMap.mpr ⟨_,declared,List.mem_flatMap.mpr ⟨_,src,List.mem_flatMap.mpr ⟨_,site,?_⟩⟩⟩
    exact TypeGrowth.emits (swap arg) (TypeGrowth.term_marked used)

def Ranked (rs : List Record) (rank : Vertex → Nat) :=
  ∀ edge ∈ dependencies rs, rank edge.src + (if edge.grows then 1 else 0) ≤ rank edge.dst

private theorem edge_of (ranked : Ranked rs rank) (record : r ∈ rs) (field : f ∈ r.fields)
    (term : .named name ts ∈ terms f.ty) (arg : (v,t) ∈ argsAt rs name ts) (var : x ∈ parameters t) :
    rank (r.name,x) + (if t != Ty.var x then 1 else 0) ≤ rank (name,v) := by
  exact ranked _ (origin_iff.mpr (.field record field term arg (parameter_iff.mp var)))

private noncomputable def vocabulary (rs : List Record) (roots : List Ty) :=
  (roots ++ rs.flatMap (fun r => r.fields.map (·.ty))).flatMap terms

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

private theorem named_after {t : Ty} (h : ∀ v, t ≠ .var v) (named : t.subst σ = .named name args) :
    ∃ xs, t = .named name xs ∧ args = xs.map (·.subst σ) := by
  cases t <;> simp_all [Ty.subst]

private theorem replaced {r : Record} {f : Field} (ranked : Ranked rs rank) (cap : ∀ v, rank v ≤ limit)
    (seen : r ∈ rs) (field : f ∈ r.fields) (inWords : terms f.ty ⊆ words)
    (var : ∀ x ∈ parameters f.ty, (Ty.var x).subst σ ∈ pool words (rank (r.name,x)+1) ∧
      Allowed rs words rank limit ((Ty.var x).subst σ))
    (part : t ∈ terms f.ty) : Allowed rs words rank limit (t.subst σ) := by
  by_cases v : ∃ name, t = .var name
  · obtain ⟨x,rfl⟩ := v
    exact (var x (parameter_iff.mpr part)).2
  have shape : ∀ x, t ≠ .var x := by simpa using v
  intro u hit
  rcases mem_terms.mp hit with rfl | ⟨child,member,under⟩
  · have varBound (x) (hx : x ∈ parameters t) :=
      (var x (parameter_iff.mpr (nested part (parameter_iff.mp hx)))).1
    refine ⟨instantiate (inWords part) (fun x hx => lift (Nat.succ_le_succ (cap _)) (varBound x hx)),?_⟩
    intro name args eq arg mem
    obtain ⟨xs,rfl,rfl⟩ := named_after shape eq
    rw [argsAt,List.zip_map_right,List.mem_map] at mem
    obtain ⟨⟨key,term⟩,src,rfl⟩ := mem
    have m := argument src
    have included : ∀ x ∈ parameters term, x ∈ parameters (.named name xs) :=
      fun x hi => parameter_iff.mpr (nested m (parameter_iff.mp hi))
    by_cases bare : ∃ x, term = .var x
    · obtain ⟨x,rfl⟩ := bare
      have hv : x ∈ parameters (.var x) := parameter_iff.mpr (self _)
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
    have sub := parameter_iff.mp hx
    exact ⟨keep (included sub) _,allowed_spelling fun _ m => included (nested sub m)⟩
  | some a =>
    simp only [Ty.subst,hit,Option.getD_some]
    have arg : (x,a) ∈ argsAt rs name args := by
      obtain ⟨_,_,pairs,_⟩ := List.lookup_eq_some_iff.mp hit
      simp [argsAt,seen,pairs]
    rw [eq]
    exact ⟨(known _ (self _)).2 name args rfl (x,a) arg,known.sub (argument arg)⟩

open Requirements in
/-- The selected declaration fields are independent of the nominal type arguments. -/
theorem named_fields {k : Property} (read : k.children rs (.named name args) = some ts) :
    ∃ (r : Record) (fs : List Field), findDecl? rs Record.name name = some r ∧ fs ⊆ r.fields ∧
      ∀ xs, k.children rs (.named name xs) = some (fs.map fun f => f.ty.subst (r.params.zip xs)) := by
  cases found : findDecl? rs Record.name name <;> cases k <;>
    simp +decide only [Property.children_eq,ParamStep.children,Property.step,ValueUse.step,ParamStep.value,
      Ty.dropStep,Ty.dropStepWith,ThreadAccess.step,ThreadAccess.stepWith,keyStep,objectStep,found,Ty.intDomain?,
      Bool.false_eq_true,↓reduceIte,guard,bind,Option.bind] at read ⊢
  all_goals repeat' first | contradiction | split at read
  all_goals simp_all only [↓reduceIte]
  all_goals first
    | exact ⟨_,[],rfl,by simp,fun _ => rfl⟩
    | refine ⟨_,_,rfl,List.Subset.refl _,fun xs => ?_⟩
      simp [Record.fieldsAt,ParamStep.expand,Except.toOption,List.map_map,Function.comp_def]
      done
    | have select (r : Record) : r.fields.filter Field.isOrderField ⊆ r.fields := fun _ h => (List.mem_filter.mp h).1
      refine ⟨_,_,rfl,select _,fun xs => ?_⟩
      simp [Record.orderFieldsAt, *,Record.fieldsAt,List.filter_map,ParamStep.expand,Except.toOption,List.map_map,Function.comp_def]

theorem named_children {k : Requirements.Property} (hit : u ∈ (k.children rs (.named name args)).getD []) :
    ∃ r, findDecl? rs Record.name name = some r ∧ ∃ f ∈ r.fields, f.ty.subst (r.params.zip args) = u := by
  cases read : k.children rs (.named name args) with
  | none => rw [read] at hit; contradiction
  | some ts =>
    obtain ⟨r,fs,found,sub,sel⟩ := named_fields read
    rw [sel] at hit
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hit
    exact ⟨r,found,f,sub hf,rfl⟩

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

private theorem Shapes.continues {k : Requirements.Property} (s : Shapes rs roots types)
    (h : t ∈ types) (hit : u ∈ (k.children rs t).getD []) : u ∈ types := by
  cases t
  case named name args =>
    obtain ⟨r,seen,f,field,rfl⟩ := named_children hit
    exact s.fields _ _ h r seen f field
  all_goals apply s.components _ h
  all_goals cases k <;> first | contradiction | exact hit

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
