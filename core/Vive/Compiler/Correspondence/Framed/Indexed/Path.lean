-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Lens

/-! A path following the first indexed row. Each step selects named
    fields, then optionally indexes an inline array. A terminal field
    denotes the whole selected member, including an array value. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference ObjectCodec
open ObjectShape (Projection)

structure Part (α : Type) where
  fields : List String
  index? : Option α

def Part.map (f : α → β) (p : Part α) : Part β := ⟨p.fields,p.index?.map f⟩

def Part.field (p : Part α) (n : Nat) (ty : Ty) := if p.index?.isSome then Ty.array n ty else ty

def Part.place (p : Part Nat) := p.index?.getD 0

def places (fields : List String) : List (α × List String) → List (Part α)
  | [] => if fields.isEmpty then [] else [⟨fields,none⟩]
  | (i,fs)::xs => ⟨fields,some i⟩ :: places fs xs

theorem places_indices (fs : List String) (xs : List (α × List String)) :
    (places fs xs).filterMap Part.index? = xs.map Prod.fst := by
  induction xs generalizing fs with
  | nil => unfold places; split <;> rfl
  | cons hd rest ih => cases hd; simp [places,ih]

/-- Logical ordinals in the selected value. Only a written
    subscript adds an ordinal after the field selectors. -/
inductive Member (rs : List Record) : Ty → List (Part Nat) → Ty → List Nat → Prop
  | done : Member rs t [] t []
  | field (names : ObjectCodec.Names rs ty fs ids child) (next : Member rs child xs leaf rest) :
      Member rs ty (⟨fs,none⟩::xs) leaf (ids ++ rest)
  | element (names : ObjectCodec.Names rs ty fs ids (.array n child)) (bound : i < n)
      (next : Member rs child xs leaf rest) :
      Member rs ty (⟨fs,some i⟩::xs) leaf (ids ++ i::rest)

private theorem sameNames (x : ObjectCodec.Names rs t labels ids child) (y : ObjectCodec.Names rs t labels js end_) :
    ids = js ∧ child = end_ := by
  induction x generalizing js end_ with
  | root => cases y; exact ⟨rfl,rfl⟩
  | field tag i tail_ ih =>
    cases y with
    | field r j ts =>
      cases Option.some.inj (tag.symm.trans r)
      cases Option.some.inj (i.symm.trans j)
      obtain ⟨rfl,h⟩ := ih ts
      exact ⟨rfl,h⟩

theorem Member.unique (h : Member rs t xs leaf ids) (k : Member rs t xs other js) : leaf = other ∧ ids = js := by
  induction h generalizing js other with
  | done => cases k; exact ⟨rfl,rfl⟩
  | field labels next ih =>
    cases k with
    | field h rest =>
      obtain ⟨rfl,rfl⟩ := sameNames labels h
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩
  | element labels _ next ih =>
    cases k with
    | element h _ rest =>
      obtain ⟨rfl,same⟩ := sameNames labels h
      obtain ⟨rfl,rfl⟩ := Ty.array.inj same
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

private def memberType? (rs : List Record) : Ty → List String → Option Ty
  | t,[] => some t
  | .named tag args,key::fs => do
    let record ← rs.find? (·.name == tag)
    let fields := record.fieldsAt args
    let j ← fields.findIdx? (·.name == key)
    memberType? rs fields[j]!.ty fs
  | _,_ => none

private theorem memberType (x : ObjectCodec.Names rs t fs ids leaf) : memberType? rs t fs = some leaf := by
  induction x with
  | root => simp [memberType?]
  | field found i _ ih => simpa [memberType?,found,i] using ih

private theorem array_ne (n : Nat) (t : Ty) : Ty.array n t ≠ t := by
  intro h
  have := congrArg sizeOf h
  simp at this

abbrev Fits (part : Part α) (rs : List Record) (from_ child : Ty) (pr : Projection) :=
  ObjectShape.projection rs from_ child part.fields = .ok pr ∧
    memberType? rs from_ part.fields = some (part.field pr.count child)

structure Resolved (part : Part α) (rs : List Record) (from_ child : Ty) (pr : Projection)
    (s : ObjectShape) (route : ObjectCodec.Route) : Prop where
  fields : pr.path = part.fields
  indexed : route.array = part.index?.isSome
  resolution : Resolution rs from_ child pr s route

theorem Fits.resolved {part : Part α} (ok : Fits part rs from_ child pr) :
    ∃ shape route, Resolved part rs from_ child pr shape route := by
  obtain ⟨fs,s,r,h⟩ := ObjectCodec.resolved ok.1
  refine ⟨s,r,fs,?_,h⟩
  have field := memberType h.names
  rw [fs,ok.2] at field
  cases a : r.array <;> cases b : part.index?.isSome <;> try rfl
  all_goals simp only [ObjectCodec.Route.target,Part.field,a,b,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at field
  all_goals first | exact (array_ne _ _ field).elim | exact (array_ne _ _ field.symm).elim

theorem Resolved.member {part : Part Nat} (r : Resolved part rs from_ child pr s route) (bound : part.place < pr.count)
    (tail_ : Member rs child xs leaf ids) : Member rs from_ (part::xs) leaf (route.indices part.place ++ ids) := by
  have fields := r.resolution.names
  rw [r.fields,ObjectCodec.Route.target,r.indexed] at fields
  rw [ObjectCodec.Route.indices,r.indexed]
  obtain ⟨fs,k⟩ := part
  cases k with
  | none => exact .field fields tail_
  | some i => simpa [Part.place,List.append_assoc] using Member.element fields bound tail_

theorem Resolved.remaining {part : Part Nat} (r : Resolved part rs from_ child pr s route)
    (access : Member rs from_ (part::xs) leaf ids) : part.place < pr.count ∧ ∃ ks, Member rs child xs leaf ks := by
  have fields := r.resolution.names
  rw [r.fields,ObjectCodec.Route.target,r.indexed] at fields
  cases access with
  | field names tail_ =>
    have one := r.resolution.count r.indexed
    obtain ⟨_,rfl⟩ := sameNames fields names
    exact ⟨by simp [Part.place,one],_,tail_⟩
  | element names bound tail_ =>
    obtain ⟨_,h⟩ := sameNames fields names
    obtain ⟨rfl,rfl⟩ := Ty.array.inj h
    exact ⟨bound,_,tail_⟩

def checkFields (x : Part α) (rs : List Record) (ty child : Ty) (pr : Projection) : Result (PLift (Fits x rs ty child pr)) := do
  match got : ObjectShape.projection rs ty child x.fields with
  | .error e => throw e
  | .ok from_ =>
    if same : from_ = pr then
      if mode : memberType? rs ty x.fields = some (x.field pr.count child) then
        return ⟨by rwa [same] at got,mode⟩
      else throw "projection of a different member type"
    else throw "projection of a different field"

end Vive.Compiler.Correspondence.Framed.Indexed.Views
