-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Access
import Vive.Core.Typing.Positions
import Vive.Core.Typing.Positions.Scope
import Vive.Core.Typing.Rules

/-! Call signatures bind a scoped actual to the same number of
    descriptors as its formal. An already-live descriptor stays
    in the caller’s frame at both exits. -/
namespace Vive.Core.Typing

variable {g : Env} {f : Frame} {d : Proc} {i : Nat} {s : Slot} {args : List Nat}

def Env.withProc (g : Env) (d : Proc) :=
  {g with
    caller := d,slots := d.slots.toArray,
    windows := Thunk.mk fun _ => ⟨_,rfl⟩,places := Thunk.mk fun _ => ⟨_,rfl⟩}

def Headers (g : Env) := ∀ n d, g.callee n = some d → Signature (g.withProc d)

theorem WellTyped.headers (typed : WellTyped p root notes) : Headers (env p d notes.plan) := by
  intro name decl found
  obtain ⟨q,lookup,rfl⟩ := Option.map_eq_some.mp found
  rw [Checked.findProc?_eq] at lookup
  exact (typed.atProc _ (List.mem_of_find?_eq_some lookup)).1.1

theorem Application.member (app : Application g d ts args ws) (arg : (i,s) ∈ args.zip d.args) :
    let ty := s.ty.subst (d.params.zip ts)
    g.ty i = ty ∨ (g.ty i).lendsView ty := by
  obtain ⟨j,inside,eq⟩ := List.mem_iff_getElem.mp arg
  have pair : ((i,s),j) ∈ (args.zip d.args).zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨inside,eq⟩)
  exact (app.2.2.2.2.2.2.1 _ (List.mem_map_of_mem pair)).1

theorem Application.descriptor (app : Application g d ts args ws) (arg : (i,s) ∈ args.zip d.args)
    (loan : (g.ty i).isLoan) : s.ty.isLoan := by
  have valid := loan_subst (t := s.ty) (keys := d.params) app.2.2.1
  rw [←valid]
  rcases app.member arg with eq | shared
  · rwa [←eq]
  exact Ty.window_loan (Ty.lends_windows shared).2

theorem zip_formal (arg : (i,s) ∈ args.zip d.args) : s ∈ d.args := by
  obtain ⟨j,inside,eq⟩ := List.mem_iff_getElem.mp arg
  rw [List.getElem_zip] at eq
  cases eq
  exact List.getElem_mem _

theorem Signature.formal (sig : Signature (g.withProc d)) (member : s ∈ d.args) :
    SlotType g.records d.params s.ty ∧ RootsMatch (g.withProc d) s ∧
    (s.ty.isBorrowed ∧ s.origins.isNone → s.live ∧ s.name ∈ d.yes ∧ s.name ∈ d.no) ∧
    ∀ n ∈ s.roots, ∃ p ∈ d.args, p.name = n ∧ p.live ∧ n ∈ d.yes ∧ n ∈ d.no := by
  obtain ⟨j,inside,slot⟩ := List.mem_iff_getElem.mp member
  have at_ : (s,j) ∈ (g.withProc d).slots.toList.zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    simp [Env.withProc,Proc.slots,List.getElem?_append_left inside,inside,slot]
  obtain ⟨kind,roles,_,args⟩ := sig.2.2.2.2.2.2.2 _ at_
  simp only [Env.withProc,inside,↓reduceIte] at args
  exact ⟨kind,roles,args⟩

theorem Formal.incoming (formal : Formal g f d args i s) (before : Holds f i true) : s.live := by
  obtain ⟨v,eq,l⟩ := before
  cases flag : s.live <;> try rfl
  have empty := formal.1
  rw [flag] at empty
  change f[i]? = some .vacant at empty
  cases Option.some.inj (eq.symm.trans empty)
  contradiction

theorem capture_descriptor {callee : Env} (sig : Signature (callee.withProc d)) (app : Application g d ts args ws)
    (arg : (i,s) ∈ args.zip d.args) (given : Formal g f d args i s)
    (loan : (g.ty i).isLoan) (before : Holds f i true) : capture g d args i s ok = none := by
  obtain ⟨_,shape,retain,_⟩ := sig.formal (zip_formal arg)
  have live := given.incoming before
  have kind := app.descriptor arg loan
  have borrowed : s.ty.isBorrowed := by cases t : s.ty <;> rw [t] at kind <;> first | rfl | contradiction
  have empty : s.ty.scopedRoots? callee.records = none := by cases t : s.ty <;> rw [t] at kind <;> first | rfl | contradiction
  simp only [RootsMatch,Env.withProc,empty] at shape
  have none_ : s.origins = none := by
    cases eq : s.origins <;> try rfl
    have no := (shape (by simp [eq])).2.1
    simp [live] at no
  obtain ⟨_,yes,no⟩ := retain ⟨borrowed,by simp [none_]⟩
  have side : d.liveOnExit ok s := by cases ok <;> simp [Proc.liveOnExit,yes,no]
  simp [capture,formalRoots,origins,side,none_,borrowed]

end Vive.Core.Typing
