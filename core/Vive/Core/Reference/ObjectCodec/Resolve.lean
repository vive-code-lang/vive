-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.FieldLookup.Proof
import Vive.Core.IR.Object.Selection
import Vive.Core.Reference.ObjectCodec.Declarations

namespace Vive.Core.Reference.ObjectCodec
open ObjectShape (ofType Projection)

/-- The field ordinals selected by the spelling in the source.
    A lookup uses the instantiated fields of its declared record. -/
inductive Names (rs : List Record) : Ty → List String → List Nat → Ty → Prop
  | root : Names rs t [] [] t
  | field (found : rs.find? (·.name == name) = some r)
      (index : (r.fieldsAt args).findIdx? (·.name == label) = some i)
      (tail : Names rs (r.fieldsAt args)[i]!.ty names ids end_) :
      Names rs (.named name args) (label :: names) (i :: ids) end_

theorem Names.then (x : Names rs t names slots child) (y : Names rs child rest ids end_) :
    Names rs t (names ++ rest) (slots ++ ids) end_ := by
  induction x with
  | root => exact y
  | field found index _ ih => exact .field found index (ih y)

/-- A projection can select its entire final field, or expose the
    individual elements of a fixed array in that field. -/
structure Route where
  fields : List Nat
  array : Bool

def Route.target (r : Route) (t : Ty) (n : Nat) := if r.array then .array n t else t
def Route.shape (r : Route) (t : ObjectShape) (n : Nat) := if r.array then .array n t else t
def Route.indices (r : Route) (i : Nat) := if r.array then r.fields ++ [i] else r.fields

structure Resolution (rs : List Record) (from_ to_ : Ty) (pr : Projection) (target : ObjectShape) (route : Route) : Prop where
  source : ofType rs from_ = .ok pr.parent
  destination : ofType rs to_ = .ok target
  layout : target.layout = pr.layout
  names : Names rs from_ pr.path route.fields (route.target to_ pr.count)
  position : Path pr.parent route.fields (route.shape target pr.count) pr.offset
  count : route.array = false → pr.count = 1

theorem Resolution.element (h : Resolution rs from_ to_ pr s r) (inside : i < pr.count) :
    Path pr.parent (r.indices i) s (pr.offset + i * pr.layout.size) := by
  have slot := h.position
  cases flag : r.array
  · have only := h.count flag
    have : i = 0 := by omega
    simpa [flag, Route.indices, Route.shape, this] using slot
  · simp only [Route.shape, flag, ↓reduceIte] at slot
    simpa [flag, Route.indices, h.layout] using slot.then (Path.item inside)

private abbrev Cursor := MProd Nat (MProd ObjectShape Ty)

private def Known (rs : List Record) (here : Cursor) := ofType rs here.snd.snd = .ok here.snd.fst

private def Moved (rs : List Record) (start : Cursor) (names : List String) (last : Cursor) :=
  ∃ ids shift, Names rs start.snd.snd names ids last.snd.snd ∧
    Path start.snd.fst ids last.snd.fst shift ∧ last.fst = start.fst + shift ∧ Known rs last

private theorem walk {xs : List String} {next : String → Cursor → Result (ForInStep Cursor)}
    (run : forIn xs origin next = .ok last) (given : Known rs origin)
    (step : ∀ name at_ out, Known rs at_ → next name at_ = .ok out →
      ∃ finish, out = .yield finish ∧ Moved rs at_ [name] finish) : Moved rs origin xs last := by
  induction xs generalizing origin with
  | nil => cases run; exact ⟨[],0,.root,.root,rfl,given⟩
  | cons n rest ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_, one, more⟩ := Result.bind_ok run
    obtain ⟨_,rfl,_,_,names,path,eq,found⟩ := step _ _ _ given one
    obtain ⟨_,_,end_,tail,pos,done⟩ := ih more found
    exact ⟨_, _, names.then end_, path.then tail, by rw [pos, eq, Nat.add_assoc], done⟩

/-- The offsets emitted by the production projection builder follow
    the declared member ordinals, including the final array count. -/
structure ByteResolution (rs : List Record) (from_ : Ty) (pr : Projection)
    (target : ObjectShape) (ids : List Nat) (ty : Ty) : Prop where
  source : ofType rs from_ = .ok pr.parent
  destination : ofType rs ty = .ok target
  names : Names rs from_ pr.path ids ty
  position : Path pr.parent ids target pr.offset
  plain : target.bytePlain
  count : pr.count = target.layout.size
  stride : pr.layout.size = 1

private theorem resolvedWindow (made : ObjectShape.selectWindow rs from_ elem labels = .ok pr) :
    pr.path = labels ∧ match elem with
      | some ty => ∃ shape route, Resolution rs from_ ty pr shape route
      | none => ∃ shape ids ty, ByteResolution rs from_ pr shape ids ty := by
  unfold ObjectShape.selectWindow at made
  obtain ⟨outer, src, more⟩ := Result.bind_ok made
  obtain ⟨⟨off,layout,ty⟩,run,done⟩ := Result.bind_ok more
  have proof := walk (rs := rs) run src (by
    rintro label ⟨offset,shape,kind⟩ out valid step
    change ofType rs kind = .ok shape at valid
    dsimp only at step
    split at step <;> try contradiction
    rename_i name args _
    split at step <;> try contradiction
    rename_i record found
    split at step <;> try contradiction
    rename_i i child selected
    rw [Record.fieldType?_eq] at selected
    obtain ⟨_,index,eq⟩ := Option.map_eq_some'.mp selected
    cases eq
    split at step <;> try contradiction
    rename_i a items _
    cases step
    obtain ⟨decl,position⟩ := field found valid (by_name index).1
    refine ⟨_,rfl,[i],_,.field found index .root,.step position .root,rfl,decl⟩)
  obtain ⟨keys, _, names, addr, pos, madeField⟩ := proof
  simp only [Nat.zero_add] at pos
  subst off
  cases elem
  · simp only [Option.isNone, Option.getD, ↓reduceIte] at done
    split at done <;> try contradiction
    rename_i plain
    simp only [pure_bind] at done
    obtain ⟨octet, spec, hi⟩ := Result.bind_ok done
    have byte : ofType rs .octet = .ok (.scalar .octet) := by rw [ofType] <;> first | rfl | simp
    rw [byte] at spec
    cases spec
    split at hi <;> cases hi
    refine ⟨rfl, _,keys,_,src,madeField,names,addr,plain,rfl,?_⟩
    rw [ObjectShape.layout] <;> try simp
    rfl
  simp only [Option.isNone, Option.getD, Bool.false_eq_true, ↓reduceIte] at done
  split at done
  · rename_i same
    cases eq_of_beq same
    simp only [pure_bind] at done
    obtain ⟨shape, dst, hi⟩ := Result.bind_ok done
    split at hi <;> cases hi
    have equal : layout = shape := Except.ok.inj (madeField.symm.trans dst)
    subst shape
    exact ⟨rfl,_,⟨keys,false⟩,src,dst,rfl,names,addr,fun _ => rfl⟩
  · split at done <;> try contradiction
    rename_i n element _
    split at done <;> try contradiction
    rename_i same
    cases eq_of_beq same
    simp only [pure_bind] at done
    obtain ⟨shape, dst, hi⟩ := Result.bind_ok done
    split at hi <;> cases hi
    have equal : layout = .array n shape := Except.ok.inj (madeField.symm.trans (array_of dst))
    subst layout
    exact ⟨rfl,_,⟨keys,true⟩,src,dst,rfl,names,addr,fun h => by contradiction⟩

theorem resolved (made : ObjectShape.projection rs from_ to_ labels = .ok pr) :
    pr.path = labels ∧ ∃ shape route, Resolution rs from_ to_ pr shape route :=
  resolvedWindow (elem := some to_) made

theorem byteResolved (made : ObjectShape.selectWindow rs from_ none labels = .ok pr) :
    pr.path = labels ∧ ∃ shape ids ty, ByteResolution rs from_ pr shape ids ty :=
  resolvedWindow made

end Vive.Core.Reference.ObjectCodec
