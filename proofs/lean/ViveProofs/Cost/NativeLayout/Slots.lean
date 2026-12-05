-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Finite
import Vive.Core.Check.Growth

/-! A checked method accepts objects, byte ranges and opaque handles of
    disposable stores. Lexical declarations distinguish vtables from C products. -/
namespace ViveProofs.Cost.NativeLayout

open Vive.Core Vive.Core.Native

open Result

def Separate (rs : List Record) := ∀ r ∈ rs, r.reprC → r.vtable = []

def referent : Ty → Ty
  | .ref e | .slice e | .view true e => e
  | t => t

def Object (rs : List Record) (t : Ty) := (ObjectShape.ofType rs t).isOk

def StoreHandle (t : Ty) (mode : MethodMode) :=
  (mode ≠ .output ∧ ∃ e, t = .slots e ∨ t = .buf e) ∨
  (mode = .output ∧ ∃ e, t = .ref (.slots e) ∨ t = .ref (.buf e))

private theorem shared_store (loan : (Foreign.receiverStore? (ty,mode)).isSome) : StoreHandle ty mode := by
  unfold Foreign.receiverStore? at loan
  cases mode <;> cases ty <;> try contradiction
  rename_i elem
  cases elem <;> first | contradiction | exact .inr ⟨rfl,_,.inl rfl⟩ | exact .inr ⟨rfl,_,.inr rfl⟩

def ByteRange (t : Ty) := t.isByteView ∨ t = .slice .bytes

def Boundary (rs : List Record) (t : Ty) (mode : MethodMode) :=
  StoreHandle t mode ∨ ByteRange t ∨ Foreign.sharedInterface rs t ∨ Object rs (referent t)

def Member (rs : List Record) (m : String × MethodSlots) := ∀ x ∈ m.2, Boundary rs x.1 x.2

def Methods (rs : List Record) (r : Record) := ∀ m ∈ r.vtable, Member rs m

def Interfaces (rs : List Record) := ∀ r ∈ rs, Methods rs r

/-- Disposal is checked in the declaring catalog. Only the layout transfers to other catalogs. -/
theorem admitted (ok : Check.methodSlot p rs member ty mode = .ok u) :
    (StoreHandle ty mode ∧ (ty.referent.dropParams rs).isSome) ∨
      ByteRange ty ∨ Foreign.sharedInterface rs ty ∨ Object rs (referent ty) := by
  have branch {b : Bool} {x y : Result Unit} (h : (if b then x else y) = .ok u) :
      (b ∧ x = .ok u) ∨ y = .ok u := by split at h <;> simp_all
  simp only [Check.methodSlot,pure_bind] at ok
  rcases branch ok with ⟨store,ok⟩|ok
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    split at ok <;> try contradiction
    refine .inl ⟨?_,by assumption⟩
    rcases Bool.or_eq_true_iff.mp store with input | loan
    · obtain ⟨input,slots⟩ := Bool.and_eq_true_iff.mp input
      have live : mode ≠ .output := by rintro rfl; contradiction
      cases ty <;> first | contradiction | exact .inl ⟨live,_,.inl rfl⟩ | exact .inl ⟨live,_,.inr rfl⟩
    · exact shared_store loan
  apply Or.inr
  rcases branch ok with ⟨rows,_⟩|ok
  · exact .inl (.inr (eq_of_beq (Bool.and_eq_true_iff.mp rows).2))
  by_cases bytes : ty.isByteView
  · exact .inl (.inl bytes)
  apply Or.inr
  by_cases handle : Foreign.sharedInterface rs ty
  · exact .inl handle
  apply Or.inr
  have shape {o} (h : ObjectShape.ofType rs (referent ty) = .ok o) : Object rs (referent ty) := by
    unfold Object; rw [h]; rfl
  simp only [bytes,handle,Bool.false_eq_true,if_false] at ok
  repeat' first | exact shape (by assumption) | obtain ⟨_,_,ok⟩ := bind_ok ok | contradiction | split at ok

/-- An open method takes a live store. Its caller records a vacant
    actual on both success and refusal. -/
theorem taken_store (ok : Foreign.checkProfile d rs = .ok ())
    (table : d.nativeLeaf = some (.indirect member)) (borrows : d.foreignMode.borrowsBytes)
    (arg : s ∈ d.args.drop 1) (taken : Foreign.takesStore s) (outcome : Bool) :
    s.live = true ∧ d.liveOnExit outcome s = false ∧ Typing.capture g d args i s outcome = some .vacant := by
  have ordinary : (d.foreignMode == .transport) = false := by
    cases h : d.foreignMode <;> first | rfl | simp [h,ForeignMode.borrowsBytes] at borrows
  simp only [Foreign.checkProfile,borrows,ordinary,table,Bool.not_true,Bool.and_false,
    Bool.false_eq_true,↓reduceIte,pure_bind] at ok
  split at ok <;> try contradiction
  have checked_ := Check.forM_ok ok arg
  simp only [Foreign.checkScopedParam,table,taken,Bool.true_and,↓reduceIte] at checked_
  split at checked_ <;> try contradiction
  rename_i consumed
  simp only [Foreign.consumed,Bool.and_eq_true,Bool.not_eq_true'] at consumed
  obtain ⟨⟨live,yes⟩,no⟩ := consumed
  have vacant : d.liveOnExit outcome s = false := by cases outcome <;> assumption
  exact ⟨live,vacant,by simp [Typing.capture,vacant]⟩

theorem declared (decl : Check.checkDeclarations p locals mode = .ok rs) : Interfaces rs := by
  obtain ⟨ordered,_,rest⟩ := bind_ok decl
  obtain ⟨_,validated,rest⟩ := bind_ok rest
  have eq_ : ordered = rs := by
    repeat' first | split at rest | obtain ⟨_,_,rest⟩ := bind_ok rest
    all_goals cases rest; rfl
  rw [←eq_]
  apply each (p:=Methods ordered) validated
  intro r _ _ step
  simp only [pure_bind] at step
  constructor
  · repeat' first | contradiction | obtain ⟨_,_,step⟩ := bind_ok step | split at step
    all_goals cases step;exact ⟨_,rfl⟩
  by_cases no : r.vtable = []
  · simp [Methods,no]
  have present : (!r.vtable.isEmpty) = true := by simpa using no
  simp only [present,if_true] at step
  obtain ⟨_,_,step⟩ := bind_ok step
  cases e : r.allocator <;> simp only [e] at step
  all_goals first
    | obtain ⟨_,_,step⟩ := bind_ok step
    | split at step <;> try contradiction
      obtain ⟨_,_,step⟩ := bind_ok step
  all_goals
    obtain ⟨_,read,_⟩ := bind_ok step
    apply each (p:=Member ordered) read
    rintro ⟨name,slots⟩ _ _ step
    dsimp only at step
    split at step <;> try contradiction
    obtain ⟨_,read,step⟩ := bind_ok step
    cases step
    refine ⟨⟨_,rfl⟩,?_⟩
    apply each (p:=fun x : Ty × MethodMode => Boundary ordered x.1 x.2) read
    rintro ⟨ty,slotMode⟩ _ _ step
    obtain ⟨_,checked,step⟩ := bind_ok step
    cases step
    refine ⟨⟨_,rfl⟩,?_⟩
    exact (admitted checked).imp_left And.left

theorem checked (ok : check raw = .ok p) : Interfaces p.records := by
  obtain ⟨_,run,rfl⟩ := check_prepared ok
  obtain ⟨_,_,_,_,done⟩ := Admission.prepared_records run
  exact declared done

theorem rechecked {img : KeyLower.ConcreteImage} (ok : img.recheck = .ok p) : Interfaces p.records := by
  obtain ⟨_,run,rfl⟩ := img.recheck_prepared ok
  obtain ⟨_,_,_,_,done⟩ := Admission.prepared_records run
  exact declared done

end ViveProofs.Cost.NativeLayout
