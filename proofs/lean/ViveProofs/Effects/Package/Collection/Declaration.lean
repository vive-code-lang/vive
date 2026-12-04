-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Catalog

namespace ViveProofs.Effects.Package.Collection
open Vive.Surface
open Vive.Surface.Package
open ViveProofs.Effects.Package.Catalog
open Vive.Core.Result (bind_ok)

def concrete (body : Bool) (d : Decl) (f : FunctionDecl) := !(body && !d.isPublic) && f.typeParameters.isEmpty

def alias (f : FunctionDecl) := f.body matches .forwarding ..

def header (d : Decl) (f : FunctionDecl) (result : TypeRef) : Member :=
  ⟨d.name,d.isPublic,f.params,result,f.effects.getD #[],f.exits⟩

def entry? (body : Bool) (d : Decl) : Option Entry :=
  match d.value with
  | .function f =>
    if concrete body d f then
      if alias f then some (.alias d) else f.result.map (fun r => .member (header d f r))
    else none
  | _ => none

def Typed (f : FunctionDecl) := f.result.isSome ∧ ∀ p ∈ f.params, p.type.isSome

def Shape (body : Bool) (d : Decl) : Prop :=
  match d.value with
  | .function f => concrete body d f → (body ∨ f.body = .signature) ∧ (alias f ∨ Typed f)
  | _ => True

private theorem included {body : Bool} {d : Decl} {f : FunctionDecl}
    (pub : (body && !d.isPublic) ≠ true) (params : (!f.typeParameters.isEmpty) ≠ true) : concrete body d f := by
  cases body <;> simp_all [concrete]

private theorem typed {f : FunctionDecl} (ret : f.result = some r) (pass : f.params.any (·.type.isNone) ≠ true) : Typed f := by
  refine ⟨by simp [ret],?_⟩
  intro p mem
  simp only [ne_eq,Array.any_eq_true',not_exists,not_and] at pass
  cases h : p.type
  · exact (pass p mem (by simp [h])).elim
  · rfl

theorem declared (ok : declaredMember file d f = .ok out) :
    ∃ ret, f.result = some ret ∧ Typed f ∧ out = header d f ret := by
  unfold declaredMember at ok
  split at ok <;> try contradiction
  rename_i ret val
  split at ok <;> try contradiction
  rename_i args
  cases ok
  exact ⟨ret,val,typed val (by simpa using args),rfl⟩

private theorem noted (m : Interface) (n p s b) : Extends m [] (m.noteProcedure n p s b) := by
  unfold Interface.noteProcedure
  split <;> exact untouched rfl rfl (fun _ => rfl) id

private theorem scheme (m : Interface) (k v) (absent : ¬m.schemes.contains k) : Extends m [] {m with schemes := m.schemes.insert k v} := by
  refine untouched rfl rfl (fun _ => rfl) id (schemes := ?_)
  intro n t old
  have key_ : k ≠ n := by
    rintro rfl
    simp [Std.HashMap.contains_eq_isSome_getElem?,old] at absent
  simp [Std.HashMap.getElem?_insert,key_,old]

theorem imported (read : Interface.collectImport path m i = .ok out) : Extends m [] out := by
  unfold Interface.collectImport at read
  repeat' first
    | split at read
    | contradiction
    | (cases read; exact untouched rfl rfl (fun _ => rfl) id)

theorem declaration (read : Interface.collectDeclaration u path body text state d = .ok out) :
    Shape body d ∧ Extends state.1 (entry? body d).toList out.1 (if nominal d.value then [d] else []) := by
  obtain ⟨m,doc⟩ := state
  unfold Interface.collectDeclaration at read
  cases val : d.value <;> simp only [val,Shape,entry?,nominal,Bool.false_eq_true,↓reduceIte] at read ⊢
  case function f =>
    have record := noted m d.name.text path d.name.toSite (!d.isPublic)
    split at read <;> rename_i private_
    · cases read
      simp [concrete,private_]
      exact record
    try simp only [pure_bind] at read
    split at read <;> rename_i params
    · have inactive : ¬concrete body d f := by simp [concrete] at params ⊢; exact fun _ => params
      simp [inactive]
      split at read <;> try contradiction
      try simp only [pure_bind] at read
      split at read <;> try contradiction
      try simp only [pure_bind] at read
      rename_i fresh
      obtain ⟨x,_,read⟩ := bind_ok read
      cases read
      exact record.append (scheme _ _ x (fun seen => fresh (by simp [seen])))
    have active := included (d := d) (f := f) private_ params
    simp only [active,true_implies,↓reduceIte]
    try simp only [pure_bind] at read
    cases fb : f.body <;> simp [fb,alias] at read ⊢
    case forwarding =>
      split at read <;> try contradiction
      rename_i allowed
      split at read <;> try contradiction
      rename_i fresh
      cases read
      exact ⟨by simpa using allowed,record.append (Catalog.forwarded _ _ (by simpa using fresh))⟩
    all_goals
      first
      | (have good : body := by cases body <;> first | rfl | contradiction
         simp [good] at read ⊢)
      | skip
      obtain ⟨member,decl,read⟩ := bind_ok read
      obtain ⟨r,ret,checks,rfl⟩ := declared decl
      obtain ⟨v,run,read⟩ := bind_ok read
      cases read
      refine ⟨checks,?_⟩
      rw [ret]
      exact record.append (Catalog.inserted run)
  all_goals
    repeat' first
      | split at read
      | contradiction
      | (cases read; exact ⟨True.intro,Extends.refl _⟩)
      | (rename_i fresh; cases read; refine ⟨True.intro,Catalog.declared m d ?_⟩; simp only [Bool.or_eq_true,not_or] at fresh; exact fresh.1)

end ViveProofs.Effects.Package.Collection
