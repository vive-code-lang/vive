-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Representation
import Vive.Core.Check.Permissions
import Vive.Core.Check.Join.Writes
import Vive.Core.Typing.Positions.Arguments

/-! Declaration formation keeps named parents inside the frame.
    A slot that may lose its value at a join cannot retain an origin. -/
namespace Vive.Core.Check.Join
open Typing

structure Source (g : Env) : Prop where
  layout : g.slots = g.caller.slots.toArray
  claims : Signature.Claims g
  normalized : ∀ s ∈ g.caller.slots, Admission.Normalized g.records s
  fields : ∀ r ∈ g.records, Nominal g.records r
  callee : ∀ {n d}, g.callee n = some d → Signature.Claims (g.withProc d)

theorem Source.produced {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (member : q ∈ p.procs) (local_ : q.LocalBody) : Source (env p q.decl plan) := by
  refine ⟨rfl,ok.claims member,ok.normalized member local_,?_,?_⟩
  · change ∀ r ∈ p.records, Nominal p.records r
    rw [ok.image,Methods.inherit_records,ByteLiterals.intern_records]
    exact (declaration_nominal_iff ok.declarations).mpr (variant_shapes ok.declarations)
  intro n d hit
  obtain ⟨callee,found,rfl⟩ := Option.map_eq_some.mp hit
  exact ok.claims (plan:=plan) (findDecl?_member found).1

variable {g : Env} {i : Nat}

theorem Source.slot (src : Source g) (hi : i < g.slots.size) : g.slot i ∈ g.caller.slots := by
  have h := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (g.member hi))
  simpa [src.layout] using h

theorem Source.match_ (src : Source g) (hi : i < g.slots.size) : RootsMatch g (g.slot i) :=
  (src.claims.1 _ (src.slot hi)).2

theorem Source.typed (src : Source g) (hi : i < g.slots.size) : SlotType g.records g.caller.params (g.ty i) :=
  (src.claims.1 _ (src.slot hi)).1

theorem Source.forget (src : Source g) (hi : i < g.slots.size) (can : (g.slot i).canForget) :
    Requirements.Valid g.records .forget (g.ty i) := (src.normalized _ (src.slot hi)).forget can

private theorem nominal_plain (legal : Duty.forget.children rs (.named name args) = some xs) :
    (Ty.named name params).scopedRoots? rs = none := by
  obtain ⟨r,known,ok⟩ := Option.bind_eq_some.mp legal
  apply nominal_unscoped known
  simp [Option.bind_eq_some,guard] at ok
  exact ok.1.2.2.2

theorem plain (valid : Requirements.Valid rs .forget t) : t.isLoan = false ∧ t.scopedRoots? rs = none := by
  obtain ⟨xs,legal,_⟩ := valid.children
  cases t <;> first | exact ⟨rfl,rfl⟩ | contradiction | skip
  exact ⟨rfl,nominal_plain legal⟩

theorem plain_subst {t : Ty} (valid : Requirements.Valid rs .forget (t.subst bs)) :
    t.isLoan = false ∧ t.scopedRoots? rs = none := by
  obtain ⟨xs,legal,_⟩ := valid.children
  cases t <;> first | exact ⟨rfl,rfl⟩ | skip
  all_goals simp only [Ty.subst] at legal
  all_goals try contradiction
  exact ⟨rfl,nominal_plain legal⟩

theorem unnamed (h : RootsMatch g s) (simple : s.ty.isLoan = false ∧ s.ty.scopedRoots? g.records = none) :
    s.origins = none := by
  rw [RootsMatch,simple.2] at h
  cases read : s.origins
  · rfl
  exact Bool.noConfusion (simple.1.symm.trans (h (by rw [read]; rfl)).1)

def ValueType (rs : List Record) (t : Ty) := t.isLoan = false ∧ t.scopedRoots? rs = none

theorem Source.value (src : Source g) (hi : i < g.slots.size) (value : ValueType g.records (g.ty i)) : g.roots i = none := by
  simp [Env.roots,origins,unnamed (src.match_ hi) value]

theorem Source.bare (src : Source g) (hi : i < g.slots.size) (can : (g.slot i).canForget) : g.roots i = none :=
  src.value hi (plain (src.forget hi can))

def FlatOrigin (r : Roots) := ∀ p f, r ≠ .exact p (some f)

theorem noField (hit : origins ns where_ slot = some r) : FlatOrigin r := by
  obtain ⟨o,_,rfl⟩ := Option.map_eq_some.mp hit
  cases o <;> simp [LoanOrigin.mapM,Id.run,pure,FlatOrigin]

abbrev Legal (g : Env) (i : Nat) := Mergeable (g.slot i) g.slots.size

theorem Source.live (src : Source g) (hi : i < g.slots.size) : Legal g i .live :=
  ⟨by intro _ h; contradiction,fun can => ⟨(src.normalized _ (src.slot hi)).forgettable can,rfl⟩,by intros; contradiction⟩

theorem Source.vacant (src : Source g) (hi : i < g.slots.size) : Legal g i .vacant :=
  ⟨(src.live hi).bound,(src.live hi).forget,by intros; contradiction⟩

theorem Source.declared (src : Source g) (h : g.roots i = some r) : Legal g i (.loan r) := by
  have hi := roots_bound h
  refine ⟨fun _ j => (src.match_ hi).bound src.layout h j,?_,?_⟩
  · intro can
    rw [src.bare hi can] at h
    contradiction
  exact fun p f eq => (noField h p f (SlotState.loan.inj eq)).elim

theorem Source.occupied (src : Source g) (hi : i < g.slots.size) :
    Legal g i ((g.roots i).elim .live .loan) := by
  cases h : g.roots i
  · exact src.live hi
  exact src.declared h

theorem Source.initial (src : Source g) : MergeableFrame g.slots (entry g) := by
  refine ⟨by simp [entry],?_⟩
  intro i hi
  have id_ : g.slots[i]! = g.slot i := by simp [Env.slot,hi,getElem!_def]
  rw [id_,getElem!_def,at_entry hi]
  dsimp only
  split
  · exact src.occupied hi
  exact src.vacant hi

theorem Source.issue (src : Source g) (legal : Legal g i (.loan r)) : Legal g i (issued g i r) := by
  unfold issued
  split
  · exact legal
  cases value : g.roots i
  · exact legal
  exact src.declared value

end Vive.Core.Check.Join
