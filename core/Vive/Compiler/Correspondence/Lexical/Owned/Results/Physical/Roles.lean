-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Select
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.TypedReplies
import Vive.Surface.Layout

/-!
# The declared physical carriers of nominal Surface types

The structural interpretation of a nominal resource uses its
declared carrier and the representation judgment for Core values.
A lexical proof can use any interpretation that admits the actual
values of the carriers it requires.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical

open Core Reference
open FrameOccupancy.Composition (Layout Shaped layout Inputs)


def carrier (types : Surface.TypeEnv) (role : Surface.Ty) : Option Core.Ty :=
  match role with
  | .host n => some (.host (.record n))
  | .hostSlice (.host n) => some (.host (.slice (.record n)))
  | _ => (Core.parseTy [] (Surface.Layout.carrier types role)).toOption

def represents (records : List Core.Record) (types : Surface.TypeEnv) (role : Surface.Ty) (v : Value) :=
  ∃ t, carrier types role = some t ∧ Shaped records (layout records t) v

def Admits (records : List Core.Record) (types : Surface.TypeEnv) (roles : List Surface.Ty) (θ : Nominal) :=
  ∀ role ∈ roles, ∀ v, represents records types role v → θ role v

theorem structural : Admits rs types roles (represents rs types) := fun _ _ _ h => h

def nominals (profile : Profile Place) := profile.flatten.flatten.filterMap fun f =>
  match f.kind with
  | .nominal t => some t
  | _ => none

def requested (specs : List Contract) :=
  (specs.flatMap fun c => nominals c.input ++ nominals (c.output true)).eraseDups

abbrev Index := List (Surface.Ty × Core.Ty)

def indexOf (types : Surface.TypeEnv) (roles : List Surface.Ty) : Index :=
  roles.filterMap fun role => (carrier types role).map (role,·)

def Covers (rs : List Core.Record) (ix : Index) (θ : Nominal) :=
  ∀ role t, (role,t) ∈ ix → ∀ v, Shaped rs (layout rs t) v → θ role v

theorem Admits.index (h : Admits rs types roles θ) : Covers rs (indexOf types roles) θ := by
  intro role t hit v shape
  obtain ⟨n,mem,typed⟩ := List.mem_filterMap.mp hit
  cases ty : carrier types n <;> simp [ty] at typed
  obtain ⟨rfl,rfl⟩ := typed
  exact h _ mem _ ⟨_,ty,shape⟩

def attached (ix : Index) (t : Core.Ty) (at_ : Place) : Clause Place :=
  ((ix.filter fun pair => pair.2 = t).map fun (name,_) => ⟨at_,.nominal name⟩)

theorem attached_sound (h : Covers rs ix θ) (loc : Place.read s at_ = some v) (shape : Shaped rs (layout rs t) v) :
    Clause.holds (attached ix t at_) θ (Place.read s) := by
  intro f hit
  obtain ⟨⟨role,t'⟩,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨mem,eq⟩ := List.mem_filter.mp mem
  have eq' : t' = t := of_decide_eq_true eq
  subst t'
  exact ⟨v,loc,h role t mem v shape⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical
