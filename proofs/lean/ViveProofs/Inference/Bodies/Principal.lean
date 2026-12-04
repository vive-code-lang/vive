-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Term

/-! The solved sharing of formal parameters is principal: a
    parameter or result cell has a known type exactly when all
    compatible source typings agree on that position. A free
    component admits every choice before restriction checking. -/
namespace ViveProofs.Inference.Bodies
open Vive.Surface Vive.Surface.Elaboration Unification

def Solution (q : Problem) (rule : Rule World β) (w : World) (v : β) (ds : List Demand) :=
  Alternatives q (world q) w ∧ rule w v ds

def ResolvesTo (read : Reading α β) (ctx : Assignment → World) (v : α) (cs : Checks) (z : Problem)
    (w : World) (t : β) (ds : List Demand) :=
  ∃ free, let σ := z.store.forest.resolve free
    ctx σ = w ∧ read.value v σ = t ∧ demands σ cs = ds

theorem solutions {read : Reading α β} (h : Generated read q (world q) rule v z checks phase)
    (scope : Captures q.store.size (world q)) :
    Solution q rule w t ds ↔ ResolvesTo read (world q) v checks z w t ds := by
  have repr := represents_model h.state.ready.valid
  constructor
  · rintro ⟨⟨σ,input,rfl⟩,typed⟩
    obtain ⟨τ,model,same,val,req⟩ := h.complete σ _ _ input typed
    refine ⟨τ,?_⟩
    have eq := Unification.Fits.resolve ((repr.models τ).mpr model)
    rw [←eq]
    exact ⟨scope σ τ same,val,req⟩
  · rintro ⟨free,ctx,val,req⟩
    let σ := z.store.forest.resolve free
    have model := (repr.models σ).mp (resolve_fits _ _)
    exact ⟨⟨σ,h.state.preserves σ model,ctx⟩,ctx ▸ val ▸ req ▸ h.sound σ model⟩

/-- Exactly the independent source typings are obtained by assigning
    the free classes in the store returned by expression generation. -/
theorem principal (shape : Term (Callable q) e) (ready : Ready q) (alloc : Allocated q)
    (ok : expression e none q = .ok v z) :
    ∃ checks, z.constraints.toList = q.constraints.toList ++ checks ∧ ∀ w t ds,
      Solution q (typing e q.path) w t ds ↔ ResolvesTo variableRead (world z) v checks z w t ds := by
  have typed := generates shape ready alloc
  rw [ok] at typed
  obtain ⟨cs,h⟩ := typed
  rw [same_world h.state.same]
  exact ⟨cs,h.state.checks,fun _ _ _ => solutions h (context ready alloc).captures⟩

theorem possible {read : Reading α β} (h : Defines read q (world q) rule res phase) :
    (∃ v z, res = .ok v z) ↔ ∃ w t ds, Solution q rule w t ds := by
  cases res with
  | error =>
    constructor
    · rintro ⟨_,_,bad⟩; cases bad
    · rintro ⟨_,_,_,⟨σ,model,rfl⟩,term⟩; exact (h σ _ _ model term).elim
  | ok v z =>
    obtain ⟨_,made⟩ := h
    obtain ⟨σ,sat⟩ := (represents_model made.state.ready.valid).satisfiable
    exact ⟨fun _ => ⟨_,_,_,⟨σ,made.state.preserves _ sat,rfl⟩,made.sound σ sat⟩,fun _ => ⟨_,_,rfl⟩⟩

theorem consistent (shape : Term (Callable q) e) (ready : Ready q) (alloc : Allocated q) :
    (∃ v z, expression e none q = .ok v z) ↔ ∃ w t ds, Solution q (typing e q.path) w t ds :=
  possible (generates shape ready alloc)

def Determines (q : Problem) (rule : Rule World β) (project : World → Option Ty) (ty : Ty) :=
  ∀ w t ds, Solution q rule w t ds → project w = some ty

def Allows (q : Problem) (rule : Rule World β) (project : World → Option Ty) (ty : Ty) :=
  ∃ w t ds, Solution q rule w t ds ∧ project w = some ty

theorem fixes {read : Reading α β} {project : World → β → Option Ty}
    (h : Generated read q (world q) rule v z cs phase) (scope : Captures q.store.size (world q))
    (input : ∀ σ, project (world q σ) (read.value v σ) = some (σ i)) :
    (z.store.typeOf i).1 = some ty ↔ ∀ w t ds, Solution q rule w t ds → project w t = some ty := by
  rw [(represents_model h.state.ready.valid).typeOf]
  constructor
  · intro fix w t ds seen
    obtain ⟨free,ctx,val,_⟩ := (solutions h scope).mp seen
    let σ := z.store.forest.resolve free
    rw [←ctx,←val,input]
    exact congrArg some (fix σ ((represents_model h.state.ready.valid).models σ |>.mp (resolve_fits _ _)))
  · intro fix σ model
    have all := fix _ _ _ ⟨⟨σ,h.state.preserves σ model,rfl⟩,h.sound σ model⟩
    exact Option.some.inj ((input σ).symm.trans all)

theorem flexible {read : Reading α β} {project : World → β → Option Ty}
    (h : Generated read q (world q) rule v z cs phase) (scope : Captures q.store.size (world q))
    (input : ∀ σ, project (world q σ) (read.value v σ) = some (σ i)) :
    (z.store.typeOf i).1 = none ↔ ∀ ty, ∃ w t ds, Solution q rule w t ds ∧ project w t = some ty := by
  constructor
  · intro free ty
    let σ := z.store.forest.resolve (fun _ => ty)
    have eq : σ i = ty := by
      unfold Store.typeOf Store.root at free
      dsimp only at free
      rw [(z.store.forest.find i).trace.types] at free
      simp [σ,Forest.resolve,free]
    refine ⟨world q σ,read.value v σ,demands σ cs,(solutions h scope).mpr ?_,by rw [input,eq]⟩
    exact ⟨fun _ => ty,rfl,rfl,rfl⟩
  · intro all
    cases answer : (z.store.typeOf i).1 with
    | none => rfl
    | some ty =>
      have same := (fixes h scope input).mp answer
      have any_ (t) : t = ty := by
        obtain ⟨w,_,_,typed,val⟩ := all t
        exact Option.some.inj (val.symm.trans (same w _ _ typed))
      cases (any_ .rawWord).trans (any_ .text).symm

theorem forced {read : Reading α β} {project : World → Option Ty}
    (h : Generated read q (world q) rule v z cs phase) (scope : Captures q.store.size (world q))
    (input : ∀ σ, project (world q σ) = some (σ i)) :
    (z.store.typeOf i).1 = some ty ↔ Determines q rule project ty :=
  fixes (project := fun w _ => project w) h scope input

theorem freedom {read : Reading α β} {project : World → Option Ty}
    (h : Generated read q (world q) rule v z cs phase) (scope : Captures q.store.size (world q))
    (input : ∀ σ, project (world q σ) = some (σ i)) :
    (z.store.typeOf i).1 = none ↔ ∀ ty, Allows q rule project ty :=
  flexible (project := fun w _ => project w) h scope input

def parameter (name : String) (k : Nat) (w : World) := (w.procedures name).bind (·.inputs[k]?)
def result (name : String) (w : World) := (w.procedures name).map Contract.result

structure Answers (q : Problem) (rule : Rule World β) (z : Problem) (i : Var) (project : World → Option Ty) : Prop where
  known : ∀ ty, (z.store.typeOf i).1 = some ty ↔ Determines q rule project ty
  free : (z.store.typeOf i).1 = none ↔ ∀ ty, Allows q rule project ty

theorem answers {read : Reading α β} {project : World → Option Ty} (h : Generated read q (world q) rule v z cs phase)
    (scope : Captures q.store.size (world q)) (input : ∀ σ, project (world q σ) = some (σ i)) :
    Answers q rule z i project := ⟨fun _ => forced h scope input,freedom h scope input⟩

structure SignatureAnswers (q : Problem) (rule : Rule World β) (z : Problem) : Prop where
  parameters : ∀ (n : String) f (k : Nat) slot, q.signatures[n]? = some f → f.params[k]? = some slot →
    Answers q rule z slot.2.1 (parameter n k)
  results : ∀ (n : String) f, q.signatures[n]? = some f → Answers q rule z f.result (result n)

theorem signature_answers {read : Reading α β} (h : Generated read q (world q) rule v z cs phase)
    (scope : Captures q.store.size (world q)) : SignatureAnswers q rule z := by
  constructor
  · intro n f k slot got param
    exact answers h scope (by intro σ; simp [parameter,world,contract,got,param])
  · intro n f got
    exact answers h scope (by intro σ; simp [result,world,contract,got])

theorem parameters (shape : Term (Callable q) e) (ready : Ready q) (alloc : Allocated q)
    (ok : expression e none q = .ok v z) : SignatureAnswers q (typing e q.path) z := by
  have h := generates shape ready alloc
  rw [ok] at h
  obtain ⟨_,made⟩ := h
  exact signature_answers made (context ready alloc).captures

end ViveProofs.Inference.Bodies
