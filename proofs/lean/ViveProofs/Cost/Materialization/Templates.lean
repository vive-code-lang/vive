-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.KeyRequests.Recipes
import ViveProofs.Diagnostics.KeySources.Library

/-! A program-independent library condition covers the three owner traversals. Record and integer relations and folds are synthesized directly. -/
namespace ViveProofs.Cost.Materialization

open Vive.Core KeyLower

open Keys
open KeyRequests (Concrete Recipe)
open Diagnostics.KeySources (spelling)

namespace Library

private def kinds : List Kind := [.foldRef,.equalRef,.compareRef]

def templates := kinds.map (spelling · .owner)

def Ready (lib : Program) := ∀ n ∈ templates, n ∈ lib.procs.map Proc.name

def Available := ∃ src, Diagnostics.KeySources.bundled = .ok src ∧ Ready (Keys.recipes src.program)

instance : Decidable (Ready lib) := by unfold Ready; infer_instance

/-- The compiler and this certificate read the same embedded source bytes. -/
def certify : Result (PLift Available) :=
  match read : Diagnostics.KeySources.bundled with
  | .error e => .error e
  | .ok src =>
    if h : Ready (Keys.recipes src.program) then .ok ⟨⟨src,read,h⟩⟩
    else .error "incomplete structural key templates"

private theorem Ready.read (loaded : input.get = .ok lib) (ready : Ready lib)
    (primitive : KeyRequests.Primitive k .owner) : ∃ proc, template input (spelling k .owner) = .ok proc := by
  have required : spelling k .owner ∈ templates := by
    cases k <;> simp_all [KeyRequests.Primitive,Kind.borrowed?,integerLeaf,templates,kinds]
  obtain ⟨d,mem,eq⟩ := List.mem_map.mp (ready _ required)
  have found : (lib.procs.find? (·.name == spelling k .owner)).isSome :=
    List.find?_isSome.mpr ⟨d,mem,beq_iff_eq.mpr eq⟩
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp found
  unfold template
  simp [pure,Except.pure,loaded,hit,bind,Except.bind]

private theorem prepare (loaded : input.get = .ok lib) (ready : Ready lib)
    (body_ : Recipe rs (k,t) children) : ∃ d, Keys.derive input rs k t name = .ok d := by
  cases body_ with
  | borrowed h => simp [pure,Except.pure,Keys.derive,h]
  | fold => simp [pure,Except.pure,Keys.derive,Kind.borrowed?,bind,Except.bind]
  | record op row => simp [pure,Except.pure,Keys.derive,op.1,op.2,row,integerLeaf,bind,Except.bind]
  | scalar op val =>
    cases val <;> try solve | simp [pure,Except.pure,Keys.derive,op.1,op.2,integerLeaf,bind,Except.bind]
    obtain ⟨_,hit⟩ := ready.read loaded op
    unfold spelling at hit
    simp [pure,Except.pure,Keys.derive,op.1,op.2,integerLeaf,hit,bind,Except.bind]

theorem generates {input : LibrarySource} (loaded : input.get = .ok lib) (ready : Ready lib)
    (values : ∀ key ∈ req, Concrete rs key.2) : ∃ out, generateFrom input rs req name = .ok out := by
  unfold generateFrom
  induction req with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    obtain ⟨k,t⟩ := x
    obtain ⟨valid,rest⟩ := List.forall_mem_cons.mp values
    obtain ⟨_,recipe⟩ := valid.recipe
    obtain ⟨d,one⟩ := prepare (name:=name) loaded ready recipe
    obtain ⟨ds,later⟩ := ih rest
    rw [List.mapM_cons]
    exact ⟨d::ds,by simp [pure,Except.pure,one,later,bind,Except.bind]⟩

theorem supplied (library_ : Available) (values : ∀ key ∈ req, Concrete rs key.2) :
    ∃ out, generate rs req name = .ok out := by
  obtain ⟨src,read,ready⟩ := library_
  apply generates ?_ ready values
  change ((Diagnostics.KeySources.bundled).map (fun d => Keys.recipes d.program)) = _
  rw [read];rfl

end Library

end ViveProofs.Cost.Materialization
