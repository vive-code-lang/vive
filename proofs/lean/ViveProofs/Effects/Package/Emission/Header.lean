-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Publication
import ViveProofs.Effects.Package.Transport.Rows

/-! Emission can attach resident loan origins to a public member's
    parameters. Its result, visibility, name and grant are preserved. -/
namespace ViveProofs.Effects.Package.Emission
open Vive.Surface
open Vive.Surface.Package
open Publication
open Std (HashMap)

def base (env : TypeEnv) (m : Interface) := (header env m {}).1

def view (scope : Scope) (env : TypeEnv) (m : Interface) :=
  let original := base env m
  original.pin scope original.payload.names

private abbrev Carriers := HashMap String String × Std.HashSet String

private theorem carrier (xs : List Ty) (a b : Carriers) (same : a.1 = b.1) :
    (xs.foldl (includeCarrier env) a).1 = (xs.foldl (includeCarrier env) b).1 := by
  induction xs generalizing a b with
  | nil => exact same
  | cons x xs ih =>
    apply ih
    unfold includeCarrier
    split <;> simp [same]

/-- The set of previously sealed types affects only the accumulated
    sealed set, so every public header depends on its own module. -/
theorem header_eq (env m prior) : (header env m prior).1 = base env m := by
  let exposed := m.order.foldl (expose env m) ⟨nominalTypes m,m.members⟩
  have eq := carrier (env := env) exposed.types (m.carriers,prior) (m.carriers,{}) rfl
  unfold base header
  dsimp only [exposed] at eq
  dsimp only
  rw [eq]

@[simp] theorem view_package : (view scope env m).package = m.package := rfl
@[simp] theorem view_name : (view scope env m).name = m.name := rfl
@[simp] theorem view_origin : (view scope env m).origin = m.origin := rfl
@[simp] theorem view_order : (view scope env m).order = m.order := rfl
@[simp] theorem view_schemes : (view scope env m).schemes = m.schemes := rfl
@[simp] theorem view_finalizers : (view scope env m).privateFinalizers = m.privateFinalizers := rfl

def revision (env : TypeEnv) (m : Interface) (k : String) (f : Member) : Option Member :=
  if f.public then env.residentInputs[memberName m.package m.name k]?.map (loanOrigins f) else none

def advertised (env : TypeEnv) (m : Interface) (k : String) (f : Member) : Member :=
  (revision env m k f).getD f

theorem advertised_eq (env m k f) : advertised env m k f = {f with params := (advertised env m k f).params} := by
  unfold advertised revision
  split
  · cases env.residentInputs[memberName m.package m.name k]? <;> rfl
  · rfl

private abbrev replacing (env : TypeEnv) (m : Interface) (k : String) (old : Option Member) :=
  (revision env m k m.members[k]!).orElse fun _ => old

private theorem selected (k n : String) (st : Exposed) : (expose env m st n).members[k]? =
    if n = k then replacing env m k st.members[k]? else st.members[k]? := by
  unfold expose
  dsimp only [Id.run,pure,bind]
  by_cases same : n = k
  · subst n
    unfold replacing revision
    by_cases pub : m.members[k]!.public <;> simp only [pub,Bool.false_eq_true,↓reduceIte,Option.orElse]
    cases env.residentInputs[memberName m.package m.name k]? <;> simp
  · rw [if_neg same]
    split <;> try rfl
    split <;> simp [HashMap.getElem?_insert,same]

private theorem replace_twice (old) : replacing env m k (replacing env m k old) = replacing env m k old := by
  unfold replacing
  cases revision env m k m.members[k]! <;> rfl

private theorem fold (xs : List String) (st : Exposed) (k : String) :
    (xs.foldl (expose env m) st).members[k]? = if k ∈ xs then replacing env m k st.members[k]? else st.members[k]? := by
  induction xs generalizing st with
  | nil => simp
  | cons n xs ih =>
    rw [List.foldl_cons,ih,selected]
    by_cases include_ : k ∈ xs <;> by_cases eq : n = k <;> simp [include_,eq,eq_comm (a := k),replace_twice]

private theorem revised : replacing env m k m.members[k]? = m.members[k]?.map (advertised env m k) := by
  unfold replacing
  rw [HashMap.getElem!_eq_getD_default,HashMap.getD_eq_getD_getElem?]
  cases m.members[k]? with
  | none => rfl
  | some f =>
    change ((revision env m k f).orElse fun _ => some f) = some ((revision env m k f).getD f)
    cases revision env m k f <;> rfl

theorem lookup (env : TypeEnv) (m : Interface) (k : String) :
    (view scope env m).members[k]? = if k ∈ m.order then m.members[k]?.map (advertised env m k) else m.members[k]? := by
  change (m.order.foldl (expose env m) ⟨nominalTypes m,m.members⟩).members[k]? = _
  rw [←Array.foldl_toList,fold,revised]
  simp only [Array.mem_toList]

theorem member (src : f ∈ Transport.exported m) :
    ∃ g ∈ Transport.exported (view scope env m), g = {f with params := g.params} := by
  obtain ⟨k,order,hit,pub⟩ := Transport.exported_iff.mp src
  let g := advertised env m k f
  have form := advertised_eq env m k f
  have present : (view scope env m).members[k]? = some g := by rw [lookup,if_pos order,hit]; rfl
  have public_ : g.public := by unfold g; rw [form]; exact pub
  exact ⟨g,Transport.exported_iff.mpr ⟨k,order,present,public_⟩,form⟩

theorem original (mem : g ∈ Transport.exported (view scope env m)) :
    ∃ f ∈ Transport.exported m, g = {f with params := g.params} := by
  obtain ⟨k,order,hit,pub⟩ := Transport.exported_iff.mp mem
  rw [view_order] at order
  rw [lookup,if_pos order] at hit
  obtain ⟨f,found,rfl⟩ := Option.map_eq_some'.mp hit
  have form := advertised_eq env m k f
  rw [form] at pub
  exact ⟨f,Transport.exported_iff.mpr ⟨k,order,found,pub⟩,form⟩

end ViveProofs.Effects.Package.Emission
