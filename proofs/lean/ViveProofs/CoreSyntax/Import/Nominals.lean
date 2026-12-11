-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FileNames

/-! Direct type imports use a shared short name only for one identity.
    Observe a single name through the binder's two loops. Its updates
    commute because a conflict is permanent and exact names are fixed. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileNames)
open Vive.Surface.Frame (TypeBindings)

private abbrev Index := MProd TypeBindings (Std.HashSet String)
private abbrev Entry := String × String

private def add (xs : Index) (e : Entry) : Index :=
  if xs.2.contains e.1 then xs
  else if xs.1[e.1]?.any (· != e.2) then ⟨xs.1.erase e.1,xs.2.insert e.1⟩
  else ⟨xs.1.insert e.1 e.2,xs.2⟩

private theorem normalized (names : FileNames) (sources : List TypeBindings) (exact : Std.HashSet String) :
    (names.openTypes sources exact).types.bindings =
      ((sources.flatMap (·.toList)).foldl add ⟨names.types.bindings,exact⟩).1 := by
  have yield (c : Prop) [Decidable c] (x y : Index) :
      (if c then pure (.yield x) else pure (.yield y) : Id (ForInStep Index)) =
        pure (.yield (if c then x else y)) := by split <;> rfl
  have flat (providers : List TypeBindings) (s : Index) :
      providers.foldl (fun state m => m.toList.foldl add state) s =
      (providers.flatMap (·.toList)).foldl add s := by
    induction providers generalizing s with
    | nil => rfl
    | cons p ps ih => simp only [List.foldl_cons,List.flatMap_cons,List.foldl_append,ih]
  unfold FileNames.openTypes
  simp only [Std.HashMap.forIn_eq_forIn_toList,List.forIn_pure_yield_eq_foldl,pure_bind,Id.run,yield]
  exact congrArg MProd.fst (flat sources ⟨names.types.bindings,exact⟩)

private abbrev Choice := Option String × Bool

private def lookup (name : String) (index : Index) : Choice :=
  (index.1[name]?,index.2.contains name)

private def offer (name : String) (c : Choice) (entry : Entry) : Choice :=
  if entry.1 != name || c.2 then c
  else if c.1.any (· != entry.2) then (none,true)
  else (some entry.2,false)

private theorem lookup_add (name) (index) (entry) :
    lookup name (add index entry) = offer name (lookup name index) entry := by
  by_cases same : entry.1 = name <;>
    by_cases held : index.2.contains entry.1 <;>
    by_cases clash : index.1[entry.1]?.any (· != entry.2) <;>
    simp_all [lookup,add,offer,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,Std.HashSet.contains_insert]

private theorem lookup_fold (name) (es : List Entry) (index) :
    lookup name (es.foldl add index) = es.foldl (offer name) (lookup name index) := by
  induction es generalizing index with
  | nil => rfl
  | cons e es ih => simp only [List.foldl_cons,ih,lookup_add]

private theorem commute (name) (c) (a b : Entry) :
    offer name (offer name c a) b = offer name (offer name c b) a := by
  by_cases x : a.1 = name
  case neg => simp [offer,x]
  by_cases y : b.1 = name
  case neg => simp [offer,y]
  rcases c with ⟨target,taken⟩
  cases taken with
  | true => simp [offer]
  | false =>
    by_cases targets : a.2 = b.2
    · simp [offer,x,y,targets]
    cases target with
    | none => simp [offer,x,y,targets,Ne.symm targets]
    | some t =>
      by_cases left : t = a.2 <;> by_cases right : t = b.2 <;>
        simp_all [offer,Ne.symm targets]

private theorem binding (names : FileNames) (name) (sources : List TypeBindings) (exact : Std.HashSet String) :
    (names.openTypes sources exact).types.bindings[name]? =
      ((sources.flatMap (·.toList)).foldl (offer name) (names.types.bindings[name]?,exact.contains name)).1 := by
  rw [normalized]
  exact congrArg Prod.fst (lookup_fold name (sources.flatMap (·.toList)) ⟨names.types.bindings,exact⟩)

/-- Reordering the direct imports cannot select a different nominal identity. -/
theorem nominal_order (names : FileNames) (name : String) (exact : Std.HashSet String)
    (swap : List.Perm a b) :
    (names.openTypes a exact).types.bindings[name]? = (names.openTypes b exact).types.bindings[name]? := by
  rw [binding,binding]
  exact congrArg Prod.fst ((swap.flatMap_right (·.toList)).foldl_eq'
    (fun x _ y _ c => commute name c x y) _)

private theorem locked (es : List Entry) (name target) :
    es.foldl (offer name) (target,true) = (target,true) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [offer,ih]

/-- Local declarations and explicit selections keep their initial bindings. -/
theorem exact_type (names : FileNames) (sources) (exact : Std.HashSet String)
    (reserved : exact.contains name) :
    (names.openTypes sources exact).types.bindings[name]? = names.types.bindings[name]? := by
  rw [binding,reserved,locked]

/-- Distinct imported symbols leave their competing short name unbound. -/
theorem competing_types (names : FileNames) (sources : List TypeBindings) (exact : Std.HashSet String)
    (free : exact.contains name = false) (distinct : left ≠ right)
    (h : ∃ m ∈ sources, m[name]? = some left) (k : ∃ m ∈ sources, m[name]? = some right) :
    (names.openTypes sources exact).types.bindings[name]? = none := by
  let entries := sources.flatMap (·.toList)
  have mem (t) : (name,t) ∈ entries ↔ ∃ m ∈ sources, m[name]? = some t := by
    simp [entries,Std.HashMap.mem_toList_iff_getElem?_eq_some]
  have ne : (name,right) ≠ (name,left) := fun e => distinct (congrArg Prod.snd e).symm
  letI : BEq Entry := instBEqOfDecidableEq
  have first := List.perm_cons_erase ((mem left).mpr h)
  have second := List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr ((mem right).mpr k))
  have perm := first.trans (second.cons _)
  have both (old) : offer name (offer name (old,false) (name,left)) (name,right) = (none,true) := by
    cases old with
    | none => simp [offer,distinct]
    | some n => by_cases eq : n = left <;> simp [offer,eq,distinct]
  rw [binding,free]
  change (entries.foldl (offer name) (names.types.bindings[name]?,false)).1 = none
  rw [perm.foldl_eq' (fun x _ y _ c => commute name c x y),List.foldl_cons,List.foldl_cons,both,locked]

end ViveProofs.CoreSyntax.Import
