-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Resolved.Annotation
import ViveProofs.CoreSyntax.Header.Distinct

/-! Resolve arguments in source order. Their mode, origin annotation,
    loan identity and brand survive in the physical slot (VC-005/012). -/

namespace ViveProofs.CoreSyntax.Resolved
open Vive.Core
open Vive.Source (Signature Formal)
open Vive.Frontend.Header (Resolve argument slotType)
open CoreSyntax.Header (bind_iff)

/-- A declared type takes precedence over a typed result annotation.
    The implicit physical scalar type is word. -/
def spelling (s : Signature) (f : Formal) := (f.type <|> s.resultType f.name).getD "word"

def binding (f : Formal) :=
  if f.mode = .edit then some (FormalBinding.edit f.name) else none

def Argument (resolve : Resolve) (params : List String) (loc : String) (s : Signature)
    (formal : Formal) (slot : Slot) : Prop :=
  ∃ raw ty origins, Annotation (spelling s formal) raw origins ∧ resolve params raw = .ok ty ∧
    (formal.mode = .edit → formal.live) ∧
    slot = {name := formal.name, ty, live := formal.live, origins, location := some loc,
            brand := formal.brand, binding := binding formal}

private theorem editBinding_iff : Vive.Frontend.Header.editBinding f = .ok b ↔
    (f.mode = .edit → f.live) ∧ binding f = b := by
  by_cases edit : f.mode = .edit <;> cases live : f.live <;>
    simp [Vive.Frontend.Header.editBinding,binding,edit,live]

theorem argument_iff : argument resolve params loc s.declaredType f = .ok slot ↔
    Argument resolve params loc s f slot := by
  unfold argument slotType Argument
  simp only [bind_iff, editBinding_iff, pure, Except.pure, Except.ok.injEq, spelling]
  constructor
  · rintro ⟨_,⟨valid,rfl⟩,_, ⟨⟨raw,origin⟩, a, ty, t, rfl⟩, rfl⟩
    exact ⟨raw,ty,origin,annotation_iff.mp a,t,valid,rfl⟩
  · rintro ⟨raw,ty,origin,a,t,valid,rfl⟩
    exact ⟨_,⟨valid,rfl⟩,_, ⟨(raw,origin), annotation_iff.mpr a, ty, t, rfl⟩, rfl⟩

theorem Argument.roles (a : Argument resolve params loc s f slot) :
    slot.name = f.name ∧ slot.live = f.live ∧ slot.brand = f.brand ∧
      slot.binding = binding f ∧ slot.location = some loc := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := a
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Argument.origins (a : Argument resolve params loc s f slot) :
    ∀ n ∈ slot.roots, Header.Name n := by
  obtain ⟨_,_,origins,ann,_,_,rfl⟩ := a
  cases origins with
  | none => simp [Slot.roots]
  | some o => exact ann.names

inductive Arguments (resolve : Resolve) (params : List String) (loc : String) (s : Signature) :
    List Formal → List Slot → Prop where
  | nil : Arguments resolve params loc s [] []
  | cons (arg : Argument resolve params loc s f a) (rest : Arguments resolve params loc s fs args) :
      Arguments resolve params loc s (f :: fs) (a :: args)

theorem arguments_iff : (fs : List Formal).mapM (argument resolve params loc s.declaredType) =
    .ok args ↔ Arguments resolve params loc s fs args := by
  induction fs generalizing args with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons f fs ih =>
    rw [List.mapM_cons]
    simp only [bind_iff, argument_iff, ih, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨a, arg, args, rest, rfl⟩
      exact .cons arg rest
    · intro h
      cases h with | cons arg rest => exact ⟨_, arg, _, rest, rfl⟩

theorem Arguments.target (h : Arguments resolve params loc s fs args) (m : f ∈ fs) :
    ∃ a ∈ args, Argument resolve params loc s f a := by
  induction h with
  | nil => contradiction
  | cons first _ ih =>
    rcases List.mem_cons.mp m with rfl | hit
    · exact ⟨_,List.mem_cons_self,first⟩
    · obtain ⟨a,mem,read⟩ := ih hit
      exact ⟨a,List.mem_cons_of_mem _ mem,read⟩

theorem Arguments.names (h : Arguments resolve params loc s fs args) :
    args.map (·.name) = fs.map (·.name) := by
  induction h with
  | nil => rfl
  | cons arg rest ih => simp [arg.roles.1, ih]

theorem Arguments.atIndex {i : Nat} (h : Arguments resolve params loc s fs args) (at_ : fs[i]? = some f) :
    ∃ slot, args[i]? = some slot ∧ Argument resolve params loc s f slot := by
  induction h generalizing i with
  | nil => simp at at_
  | cons arg rest ih =>
    cases i with
    | zero => cases at_; exact ⟨_,rfl,arg⟩
    | succ i => exact ih at_

end ViveProofs.CoreSyntax.Resolved
