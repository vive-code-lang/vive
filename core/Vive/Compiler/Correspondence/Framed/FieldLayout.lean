-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.FieldLookup.Proof
import Vive.Core.FieldProjection
import Vive.Core.Result

/-! A visible, instantiated record field has a declared ordinal and
    type. A sequence of such declarations exactly describes the
    indices and borrowed-root flag emitted by field resolution. -/
namespace Vive.Compiler.Correspondence.Framed.FieldLoan
open Core

def Declared (rs : List Record) (origin : LayoutSite) (ty : Ty) (key : String) (i : Nat) (next : Ty) :=
  ∃ tag args r f, ty = .named tag args ∧ findDecl? rs Record.name tag = some r ∧
    r.cases.isEmpty = true ∧ r.isHostOwned = false ∧ r.canReadFieldAt origin key = true ∧
    (r.fieldsAt args).findIdx? (·.name == key) = some i ∧
    (r.fieldsAt args)[i]? = some f ∧ f.name = key ∧ f.ty = next

theorem Declared.lookup (member : Declared rs origin ty key i next) :
    FieldProjection.field rs origin ty key = .ok (i,next) := by
  obtain ⟨tag,args,r,field,rfl,found,plain,local_,open_,position,at_,_,rfl⟩ := member
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp at_
  simp [FieldProjection.field,found,plain,local_,open_,Record.fieldType?_eq,position,bound,eq]; rfl

theorem Declared.of_lookup (found : FieldProjection.field rs origin ty key = .ok (i,next)) :
    Declared rs origin ty key i next := by
  unfold FieldProjection.field at found
  split at found
  · rename_i tag args
    split at found
    · rename_i r hit
      by_cases plain : r.cases.isEmpty = true
      case neg => simp [plain] at found; contradiction
      by_cases host : r.isHostOwned = false
      case neg => simp [plain,host] at found; contradiction
      by_cases visible : r.canReadFieldAt origin key = true
      case neg => simp [plain,host,visible] at found; contradiction
      cases index : (r.fieldsAt args).findIdx? (·.name == key) with
      | none => simp [plain,host,visible,Record.fieldType?_eq,index] at found
      | some j =>
        obtain ⟨bound,name,_⟩ := List.findIdx?_eq_some_iff_getElem.mp index
        simp [plain,host,visible,Record.fieldType?_eq,index,bound] at found
        cases found
        exact ⟨tag,args,r,_,rfl,hit,plain,host,visible,index,List.getElem?_eq_getElem bound,by simpa using name,rfl⟩
    · contradiction
  · contradiction

def owner (ty : Ty) : Bool × Ty := match ty with | .ref t => (true,t) | t => (false,t)

private def step (rs : List Record) (origin : LayoutSite) : List Nat × Ty → String → Result (List Nat × Ty) :=
  fun (indices,t) f => do
    let (i,child) ← FieldProjection.field rs origin t f
    return (i::indices,child)

variable {fields : List String} {path : Core.PlacePath}

inductive Layout (rs : List Record) (origin : LayoutSite) : Ty → List String → List Nat → Ty → Prop
  | root : Layout rs origin ty [] [] ty
  | field (member : Declared rs origin ty key i child) (tail_ : Layout rs origin child keys js t) :
      Layout rs origin ty (key::keys) (i::js) t

private theorem layout (h : fields.foldlM (step rs origin) (prev,ty) = .ok (indices,t)) :
    ∃ route, indices = route.reverse ++ prev ∧ Layout rs origin ty fields route t := by
  induction fields generalizing prev ty with
  | nil => cases h; exact ⟨[],rfl,.root⟩
  | cons k ks ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_,head,tail_⟩ := Result.bind_ok h
    obtain ⟨⟨i,c⟩,hit,eq⟩ := Result.bind_ok head
    cases eq
    obtain ⟨route,key,rest⟩ := ih tail_
    exact ⟨i::route,by simpa [List.append_assoc] using key,.field (Declared.of_lookup hit) rest⟩

theorem Layout.of_resolve (h : FieldProjection.resolve rs origin ty fields = .ok (path,t)) :
    path.indirect = (owner ty).1 ∧ Layout rs origin (owner ty).2 fields path.fieldsRev.reverse t := by
  change (do
    let (indirect,t) := owner ty
    let (steps,t) ← fields.foldlM (step rs origin) ([],t)
    return (Core.PlacePath.mk indirect steps,t)) = .ok _ at h
  generalize hb : owner ty = pair at *
  rcases pair with ⟨indirect,base⟩
  obtain ⟨⟨route,t⟩,hit,eq⟩ := Result.bind_ok h
  cases eq
  obtain ⟨js,rfl,keys⟩ := layout hit
  exact ⟨rfl,by simpa using keys⟩

private theorem collect (layout : Layout rs origin t labels ids ty) (rev : List Nat) :
    labels.foldlM (step rs origin) (rev,t) = .ok (ids.reverse ++ rev,ty) := by
  induction layout generalizing rev with
  | root => rfl
  | field decl _ ih => simp [List.foldlM_cons,step,decl.lookup,List.reverse_cons,List.append_assoc]; exact ih _

theorem Layout.resolve (layout : Layout rs origin (owner ty).2 labels path.fieldsRev.reverse t)
    (head : path.indirect = (owner ty).1) :
    FieldProjection.resolve rs origin ty labels = .ok (path,t) := by
  have obtained := collect layout []
  simp only [List.reverse_reverse,List.append_nil] at obtained
  change (do
    let (indirect,base) := owner ty
    let (ids,leaf) ← labels.foldlM (step rs origin) ([],base)
    return (PlacePath.mk indirect ids,leaf)) = .ok _
  generalize eq : owner ty = pair at *
  rcases pair with ⟨indirect,base⟩
  dsimp only at head obtained ⊢
  rw [obtained,←head]
  rfl

end Vive.Compiler.Correspondence.Framed.FieldLoan
