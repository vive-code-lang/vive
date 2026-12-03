-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Model.Rank
import ViveProofs.Libraries.StructuralKeys.Sites.Instructions
import ViveProofs.Libraries.StructuralKeys.Sites.Location

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

open FrameOccupancy.Composition

namespace Site

variable [Resources] {t : Surface.Selected linked src catalog root}

/-- One input in the source declaration's layout. A shared input
    presents the same shape under its reference descriptor. -/
structure Operand (loc : Site t) (s : Slots) (ty : Ty) (k : Plan) (borrowed : Bool) (i : Nat) where
  value : Value
  type : loc.typeAt i = if borrowed then .ref ty else ty
  held : Sites.Holds s i (if borrowed then .reference value else value)
  shape : Shaped src.records (layout src.records ty) value
  sizes : k.Sized value

variable {loc : Site t}

theorem Operand.ready (v : Operand loc s ty k borrowed i) (key : Declared src.records use ty k) :
    k.Ready v.value := key.ready v.shape v.sizes

theorem Operand.distinct (v : Operand loc s ty k true i) (d : Destination loc s dst) : dst ≠ i := by
  intro eq
  subst i
  have impossible := d.type.symm.trans v.type
  cases impossible

theorem Operand.typeOf (v : Operand loc s ty k false i) : loc.typeAt i = ty := v.type

/-- The six source operations with typed inputs and destinations.
    A destination may already be live, including the key itself. -/
inductive Query (loc : Site t) (s : Slots) (ty : Ty) (k : Plan) : Op → Type where
  | hash (dst i : Nat) (out : Destination loc s dst) (x : Operand loc s ty k false i)
      (key : Declared src.records .structural ty k) : Query loc s ty k (.hash dst i)
  | hashRef (dst i : Nat) (out : Destination loc s dst) (x : Operand loc s ty k true i)
      (key : Declared src.records .structural ty k) : Query loc s ty k (.hashRef dst i)
  | compare (dst i j : Nat) (out : Destination loc s dst) (x : Operand loc s ty k false i) (y : Operand loc s ty k false j)
      (key : Declared src.records .structural ty k) : Query loc s ty k (.compareKeys dst i j)
  | equal (i j : Nat) (x : Operand loc s ty k false i) (y : Operand loc s ty k false j)
      (key : Declared src.records .structural ty k) : Query loc s ty k (.equal i j)
  | relate (rel : RefRelation) (dst i j : Nat) (out : Destination loc s dst)
      (x : Operand loc s ty k true i) (y : Operand loc s ty k true j)
      (key : Declared src.records (useOf (Vive.Core.Keys.Kind.ofRef rel)) ty k) :
      Query loc s ty k (.relateRefs rel dst i j)

open Sites (Holds put)

def Query.prepare : Query loc s ty k op → Slots
  | .hash d i _ x _ => if d = i then s.set! loc.temporary (some x.value) else s
  | _ => s

/-- Compute the Boolean edge and slot changes from the contents of the
    original operands. -/
def Query.perform (s : Slots) : Query loc before ty k op → Bool × Slots
  | .hash d _ _ x _ => (true,put s d (k.hash x.value))
  | .hashRef d _ _ x _ => (true,put s d (k.hash x.value))
  | .compare d _ _ _ x y _ => (true,put s d (k.rank x.value y.value))
  | .equal _ _ x y _ => (k.same x.value y.value,s)
  | .relate .compare d _ _ _ x y _ => (true,put s d (k.rank x.value y.value))
  | .relate .equal d _ _ _ x y _ => (true,put s d (bit (k.same x.value y.value)))

/-- Effect in the authored frame. -/
def Query.eval (q : Query loc s ty k op) := q.perform s

/-- Implementation effect, including the temporary for an aliased hash. -/
def Query.concrete (q : Query loc s ty k op) := q.perform q.prepare

private theorem Operand.outside (x : Operand loc s ty k false i) (dst : Destination loc s d) (ne : ty ≠ .word) :
    d ≠ i := by
  intro eq; subst i
  exact ne (x.typeOf.symm.trans dst.type)

private theorem hash_value (cert : Covered t.selection) (out : Destination loc s dst)
    (x : Operand loc s ty k false i) (key : Declared src.records .structural ty k)
    (cmd : loc.instruction = .step (.hash dst i) y z) :
    loc.Effect pol m s y (put (if dst = i then s.set! loc.temporary (some x.value) else s) dst (k.hash x.value)) := by
  by_cases alias : dst = i
  · subst i
    have ty_ := x.typeOf.symm.trans out.type
    subst ty
    have ready := x.ready key
    cases key
    obtain ⟨word_,value_⟩ := ready
    have held : Holds s dst (.word word_) := value_ ▸ x.held
    have fit : loc.temporary < s.size := by rw [out.size]; exact loc.snapshot_inside cmd
    simp only [↓reduceIte,value_]
    exact loc.snapshot cert cmd out.type held out.local_ fit
  · rw [if_neg alias]
    exact loc.hash cert cmd (x.typeOf ▸ key) x.held (x.ready key) out.room alias

/-- All six key operations execute to precisely the modeled result in
    the reconstructed and selected graphs. They preserve the memory and
    every caller continuation, including during a nested activation. -/
theorem Query.executes (query : Query loc s ty k op) (cover : Covered t.selection)
    (cmd : loc.instruction = .step op y z) :
    loc.Effect pol m s (if query.eval.1 then y else z) query.concrete.2 := by
  cases query with
  | hash dst i out x key => exact hash_value cover out x key cmd
  | hashRef dst i out x key =>
    exact loc.hashRef cover cmd x.type key x.held (x.ready key) out.room (x.distinct out)
  | compare dst i j out a b key =>
    have diff (ne : loc.typeAt i ≠ .word) (_ : i ≠ j) : dst ≠ i ∧ dst ≠ j := by
      rw [a.typeOf] at ne
      exact ⟨a.outside out ne,b.outside out ne⟩
    obtain ⟨tag,rank,run_⟩ := loc.compare (pol := pol) (m := m) cover cmd (a.typeOf ▸ key)
      a.held b.held (a.ready key) (b.ready key) out.room diff
    rw [←Plan.ranks rank] at run_
    exact run_
  | equal i j a b key =>
    exact loc.equal cover cmd (a.typeOf ▸ key) a.held b.held (a.ready key) (b.ready key)
  | relate op dst i j out a b key =>
    obtain ⟨tag,answer,run_⟩ := loc.relate (pol := pol) (m := m) cover cmd a.type key a.held b.held
      (a.ready key) (b.ready key) out.room (a.distinct out) (b.distinct out)
    cases op with
    | compare => rw [←Plan.ranks answer] at run_; exact run_
    | equal => change tag = bit _ at answer; rw [answer] at run_; exact run_

def visible (loc : Site t) (s : Slots) : Slots := s.extract 0 loc.raw.decl.slots.length

omit [Resources] in
private theorem copied (loc : Site t) (s : Slots) (x : Value) (dst : Nat) (w : UInt64) :
    loc.visible (put (s.set! loc.temporary (some x)) dst w) = loc.visible (put s dst w) := by
  apply Array.ext_getElem?
  intro i
  simp only [visible,Array.getElem?_extract,Sites.put_size,Array.set!_eq_setIfInBounds,Array.size_setIfInBounds,Nat.sub_zero,Nat.zero_add]
  by_cases h : i < min loc.raw.decl.slots.length s.size
  · have before : loc.temporary ≠ i := by unfold temporary; omega
    simp [put,Array.getElem?_setIfInBounds,h,before]
  · simp only [if_neg h]

theorem Query.visible_eq (q : Query loc s ty k op) : loc.visible q.concrete.2 = loc.visible q.eval.2 := by
  cases q with
  | hash =>
    simp only [concrete,eval,prepare,perform]
    split
    · apply copied
    · rfl
  | relate kind => cases kind <;> rfl
  | _ => rfl

/-- The result of the mathematical operation is the visible frame at
    the aligned continuation. In particular, an aliased hash observes
    the old word, and its saved copy occupies a generated slot. -/
theorem Query.correct (q : Query loc s ty k op) (cover : Covered t.selection) (cmd : loc.instruction = .step op y z) :
    ∃ out, loc.Effect pol m s (if q.eval.1 then y else z) out ∧ loc.visible out = loc.visible q.eval.2 :=
  ⟨q.concrete.2,q.executes cover cmd,q.visible_eq⟩

end Site

end ViveProofs.Libraries.StructuralKeys
