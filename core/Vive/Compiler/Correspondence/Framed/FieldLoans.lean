-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Captured
import Vive.Compiler.Correspondence.Framed.FieldLayout

/-! Following a borrowed field by its declared name. Each step uses
    the declaration's instantiated layout and visible field ordinal,
    and selects the value at that ordinal in the current record. -/
namespace Vive.Compiler.Correspondence.Framed.FieldLoan
open Core Reference

inductive Selects (rs : List Record) (origin : LayoutSite) : Ty → List String → Reference.Value → Reference.Value → Prop
  | root : Selects rs origin ty [] leaf leaf
  | field (member : Declared rs origin ty key i child) (entry : values[i]? = some field)
      (tail_ : Selects rs origin child rest field selected) :
      Selects rs origin ty (key::rest) (.record values) selected

section
variable {fields : List String} {slot : Nat} {value root : Reference.Value} {path : Core.PlacePath}

private theorem Selects.layout (found : Selects rs origin ty fields root value) :
    ∃ route child, Layout rs origin ty fields route child ∧ readFields root route = .ok value := by
  induction found with
  | root => exact ⟨[],_,.root,rfl⟩
  | @field ty key i child values item rest selected member entry tail_ ih =>
    obtain ⟨suffix,t,path,read⟩ := ih
    refine ⟨i::suffix,t,.field member path,?_⟩
    simp [readFields,List.foldlM_cons,entry]
    exact read

def Reads (rs : List Record) (origin : LayoutSite) (ty : Ty) (fields : List String)
    (state : Slots) (slot : Nat) (value : Reference.Value) :=
  let base := if fields.isEmpty then (false,ty) else owner ty
  ∃ root, readRoot state slot base.1 = .ok root ∧ Selects rs origin base.2 fields root value

private theorem resolve (found : Selects rs origin (owner ty).2 fields root value) :
    ∃ path child, FieldProjection.resolve rs origin ty fields = .ok (path,child) ∧
      path.indirect = (owner ty).1 ∧ readFields root path.fieldsRev.reverse = .ok value := by
  obtain ⟨route,t,layout,read⟩ := found.layout
  refine ⟨⟨(owner ty).1,route.reverse⟩,t,?_,rfl,by simpa using read⟩
  apply Layout.resolve _ rfl
  simpa using layout

def inputPath (p : Frame.Order.Program) (root : Nat) (fields : List String) : Result Core.PlacePath :=
  if fields.isEmpty then .ok {} else
    let frame := ValueInputs.bodyScope p.script.frame
    (FieldProjection.resolve p.context.linked.records frame.layoutSite frame.slots[root]!.ty fields).map Prod.fst

def InRecord (p : Frame.Order.Program) (s : Slots) (slot : Nat) (fields : List String) (value : Reference.Value) :=
  let frame := ValueInputs.bodyScope p.script.frame
  Reads p.context.linked.records frame.layoutSite frame.slots[slot]!.ty fields s slot value

theorem InRecord.read (found : InRecord p s slot fields value) (layout : inputPath p slot fields = .ok path) :
    readPlace s slot path = .ok value := by
  obtain ⟨root,get,inside⟩ := found
  unfold inputPath at layout
  cases fields with
  | nil =>
    cases layout
    cases inside
    change readRoot s slot false = .ok value at get
    simp [readPlace,get,readFields]
  | cons k ks =>
    obtain ⟨indices,child,hit,indirect,done⟩ := resolve inside
    simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,hit,Except.map,Except.ok.injEq] at layout get
    subst path
    rw [readPlace,indirect,get]
    exact done

theorem Layout.selects (path : Layout rs origin ty fields route t) (get : readFields root route = .ok value) :
    Selects rs origin ty fields root value := by
  induction path generalizing root with
  | root => cases get; exact .root
  | @field ty key i child rest js t member tail_ ih =>
    rw [readFields,List.foldlM_cons] at get
    obtain ⟨first,h,next⟩ := Result.bind_ok get
    split at h
    · split at h
      · rename_i v at_
        cases h
        exact .field member at_ (ih next)
      · contradiction
    · contradiction

theorem InRecord.of_read (h : inputPath p slot fields = .ok path) (load : readPlace s slot path = .ok value) :
    InRecord p s slot fields value := by
  obtain ⟨base,top,get⟩ := Result.bind_ok load
  cases fields with
  | nil =>
    cases h
    cases get
    exact ⟨_,top,.root⟩
  | cons k ks =>
    unfold inputPath at h
    simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨⟨path,t⟩,hit,same⟩ := Result.bind_ok h
    cases same
    obtain ⟨head,rest⟩ := Layout.of_resolve hit
    rw [head] at top
    exact ⟨_,top,rest.selects get⟩

/-- An opened product stores its children in individual frame slots.
    Use the declared ordinal and the slot's parent identity to follow
    that partition. A closed product is read from its record value. -/
def child? (p : Frame.Order.Program) (slot : Nat) (key : String) : Option Nat := do
  let frame := ValueInputs.bodyScope p.script.frame
  let (i,t) ← (FieldProjection.field p.context.linked.records frame.layoutSite frame.slots[slot]!.ty key).toOption
  frame.slots.findIdx? (fun s => decide (s.placeHome = some (slot,i) ∧ s.ty = t))

theorem child_spec (picked : child? p slot key = some sub) :
    let frame := ValueInputs.bodyScope p.script.frame
    ∃ i s, frame.slots[sub]? = some s ∧ s.placeHome = some (slot,i) ∧
      Declared p.context.linked.records frame.layoutSite frame.slots[slot]!.ty key i s.ty := by
  unfold child? at picked
  obtain ⟨⟨i,t⟩,hit,pos⟩ := Option.bind_eq_some.mp picked
  have from_ {a : Result (Nat × Ty)} (h : a.toOption = some (i,t)) : a = .ok (i,t) := by
    cases a <;> simp_all [Except.toOption]
  have declared := Declared.of_lookup (from_ hit)
  obtain ⟨b,part,_⟩ := List.findIdx?_eq_some_iff_getElem.mp pos
  obtain ⟨home,ty⟩ := of_decide_eq_true part
  exact ⟨_,_,List.getElem?_eq_getElem b,home,ty.symm ▸ declared⟩

end

def slots (p : Frame.Order.Program) := (ValueInputs.bodyScope p.script.frame).slots
def typeOf (p : Frame.Order.Program) (slot : Nat) := (slots p)[slot]!.ty

/-- With no field steps, borrowing a shared reference lends its referent.
    Naming the same place directly still selects the reference itself. -/
def indirect (p : Frame.Order.Program) (slot : Nat) : Frame.Lifetime.Access → Bool
  | .field => false
  | .loan => (owner (typeOf p slot)).1

inductive Follows (p : Frame.Order.Program) (s : Slots) :
    Nat → List String → Reference.Value → (kind : Frame.Lifetime.Access := .field) → Prop
  | whole (found : readRoot s slot (indirect p slot kind) = .ok value) : Follows p s slot [] value kind
  | record (closed : child? p slot k = none) (found : InRecord p s slot (k::ks) value) :
      Follows p s slot (k::ks) value kind
  | partition (child : child? p slot k = some sub) (rest : Follows p s sub ks value) :
      Follows p s slot (k::ks) value kind

def locate (p : Frame.Order.Program) (slot : Nat) :
    List String → (kind : Frame.Lifetime.Access := .field) → Result (Nat × Core.PlacePath)
  | [],kind => .ok (slot,{indirect := indirect p slot kind})
  | k::ks,_ => match child? p slot k with
    | some sub => locate p sub ks .field
    | none => (inputPath p slot (k::ks)).map (slot,·)

variable {fields : List String} {slot : Nat} {value : Reference.Value} {path : Core.PlacePath}

theorem Follows.whole_iff :
    Follows p s slot [] value kind ↔ readRoot s slot (indirect p slot kind) = .ok value :=
  ⟨fun h => by cases h; assumption, .whole⟩

theorem Follows.read (path_ : locate p slot fields kind = .ok (base,path)) :
    Follows p s slot fields value kind ↔ readPlace s base path = .ok value := by
  induction fields generalizing slot kind with
  | nil =>
    cases path_
    simp only [readPlace,readFields,List.reverse_nil,List.foldlM_nil,bind_pure]
    exact Follows.whole_iff
  | cons k ks ih =>
    cases picked : child? p slot k with
    | some child =>
      rw [locate,picked] at path_
      rw [←ih path_]
      constructor
      · intro h
        cases h with
        | record closed _ => rw [picked] at closed; contradiction
        | partition key rest => cases Option.some.inj (key.symm.trans picked); exact rest
      · exact .partition picked
    | none =>
      have closed := picked
      rw [locate,picked] at path_
      obtain ⟨where_,here,eq⟩ := Result.bind_ok path_
      cases eq
      constructor
      · intro h
        cases h with
        | record _ get => exact get.read here
        | partition key _ => rw [key] at closed; contradiction
      · intro h
        exact .record closed (InRecord.of_read here h)

/-- The ordinals and child slots of a projected edit through an opened
    product. Each step has exactly the instantiated declared field type. -/
structure Node where
  ordinal : Nat
  child : Nat
  deriving DecidableEq, Repr, Inhabited

def declared (p : Frame.Order.Program) := Declared p.context.linked.records (ValueInputs.bodyScope p.script.frame).layoutSite

inductive Opened (p : Frame.Order.Program) : Nat → List String → List Node → Nat → Prop
  | root : Opened p start [] [] start
  | field (member : declared p (typeOf p start) name i (typeOf p sub))
      (home : ((slots p)[sub]?).bind (·.placeHome) = some (start,i))
      (rest : Opened p sub ks route leaf) : Opened p start (name::ks) (⟨i,sub⟩::route) leaf

def trail (p : Frame.Order.Program) (start : Nat) : List String → List Node
  | [] => []
  | k::ks =>
    match child? p start k with
    | none => []
    | some sub =>
      let ordinal := (((slots p)[sub]?.bind (·.placeHome)).map Prod.snd).getD 0
      ⟨ordinal,sub⟩ :: trail p sub ks

theorem Opened.traced (full : locate p slot fields = .ok (leaf,{})) :
    Opened p slot fields (trail p slot fields) leaf := by
  induction fields generalizing slot with
  | nil => cases full; exact .root
  | cons k ks ih =>
    cases picked : child? p slot k with
    | some sub =>
      rw [locate,picked] at full
      obtain ⟨i,s,get,base,member⟩ := child_spec picked
      have key : typeOf p sub = s.ty := by simp [typeOf,slots,get]
      have home : ((slots p)[sub]?).bind (·.placeHome) = some (slot,i) := by simp [slots,get,base]
      rw [trail,picked]
      simp only [home,Option.map_some,Option.getD_some]
      exact .field (key.symm ▸ member) home (ih full)
    | none =>
      rw [locate,picked] at full
      obtain ⟨path_,hit,eq⟩ := Result.bind_ok full
      cases eq
      obtain ⟨⟨indices,t⟩,found,same⟩ := Result.bind_ok hit
      cases same
      have bad := (Layout.of_resolve found).2
      cases bad

theorem Opened.of_locate (full : locate p slot fields = .ok (leaf,{})) :
    ∃ route, Opened p slot fields route leaf := ⟨_,Opened.traced full⟩

theorem Opened.layout (h : Opened p slot fields route leaf) :
    Layout p.context.linked.records (ValueInputs.bodyScope p.script.frame).layoutSite
      (typeOf p slot) fields (route.map Node.ordinal) (typeOf p leaf) := by
  induction h with
  | root => exact .root
  | field member _ _ ih => exact .field member ih

end Vive.Compiler.Correspondence.Framed.FieldLoan
