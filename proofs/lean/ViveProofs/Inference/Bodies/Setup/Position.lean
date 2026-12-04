-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Group.Solve
import ViveProofs.Inference.Bodies.Setup.Installed

/-! A source address consists of the procedure name and the
    parameter index, with the result following the parameters.
    The closed module reports exactly the forced addresses. -/
namespace ViveProofs.Inference.Bodies.Setup
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Address readPosition)

def position (addr : Address) (w : World) :=
  (w.procedures addr.1).bind fun f => (f.inputs ++ [f.result])[addr.2]?

theorem position_map (q : Problem) (σ : Assignment) (a : Address) :
    position a (world q σ) = (Headers.reference q a).map σ := by
  unfold position world Headers.reference
  cases sig : q.signatures[a.1]?
  · simp [sig]
  rename_i f
  simp only [sig]
  change ((contract σ f).inputs ++ [(contract σ f).result])[a.2]? = (Headers.refs f)[a.2]?.map σ
  rw [←List.getElem?_map]
  simp [contract,Headers.refs,Headers.vars,Function.comp_def]

theorem lookup_same {q z : Problem} (same : z.signatures = q.signatures) : Headers.reference z a = Headers.reference q a := by
  simp [Headers.reference,same]

theorem generated_position {read : Reading α β} (h : Generated read q (world q) rule v z checks phase)
    (scope : Captures q.store.size (world q)) (addr : Address) :
    Known z addr ty ↔ Determines q rule (position addr) ty := by
  unfold Known readPosition
  rw [lookup_same h.state.same.signatures]
  cases slot : Headers.reference q addr with
  | some i =>
    exact forced h scope (i := i) (by intro σ; simp [position_map,slot])
  | none =>
    constructor
    · intro bad; cases bad
    intro all
    obtain ⟨σ,model⟩ := (represents_model h.state.ready.valid).satisfiable
    have seen := all (world q σ) _ _ ⟨⟨σ,h.state.preserves σ model,rfl⟩,h.sound σ model⟩
    simp [position_map,slot] at seen

theorem same_positions {q z : Problem} (signatures : z.signatures = q.signatures)
    (positions : ∀ i, (z.store.typeOf i).1 = (q.store.typeOf i).1) : Known z = Known q := by
  funext a t
  simp only [Known,readPosition,lookup_same signatures,positions]

theorem built_positions (init : Captures q.store.size (world q)) (made : Group.Builds q work) (start : FreshBody q) (ok : Group.solve work q = .ok rows out)
    (addr : Address) : Known out addr ty ↔ Determines q (Group.language q work.toList) (position addr) ty := by
  obtain ⟨z,read,done_⟩ := (Group.stages ..).mp ok
  unfold Group.Builds at made
  change work.mapM infer q = .ok rows z at read
  rw [read] at made
  obtain ⟨cs,h⟩ := made
  have holds := Group.preserves start h.state done_
  have next := Persistence.solve_keeps.success done_
  have same (i : Var) : (out.store.typeOf i).1 = (z.store.typeOf i).1 := by
    apply Option.ext
    intro t
    change _ = some t ↔ _ = some t
    rw [holds.typeOf,(represents_model h.state.ready.valid).typeOf]
  rw [same_positions next.signatures same]
  exact generated_position h init addr

theorem solved_positions (src : Group.Profile allowed q work) (start : FreshBody q) (ok : Group.solve work q = .ok rows out)
    (addr : Address) : Known out addr ty ↔ Determines q (Group.language q work.toList) (position addr) ty :=
  built_positions src.start.inputs.captures (Group.generates src) start ok addr

end ViveProofs.Inference.Bodies.Setup
