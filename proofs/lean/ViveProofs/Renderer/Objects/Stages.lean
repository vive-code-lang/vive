-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Compiled
import Vive.Compiler.Rendered.ObjectExports

namespace ViveProofs.Renderer.Objects
namespace Public
open Vive Core Reference Native ObjectC.Machine
open Compiler.Rendered.ObjectExports (Artifact prepare context)
open C.Objects.Public (Pointer Values Position Writable Staged publish destinations)
open C.Objects.Machine (Bases)

variable {q : CheckedProc} {s : Slots} {c : Cells} {ctx : Scope} {d : Position}

private theorem present {x : Option Slot} (ok : x.any f) : ∃ v, x = some v ∧ f v := by
  cases x with
  | none => contradiction
  | some v => exact ⟨v,rfl,ok⟩

private theorem stages (out : Compiler.Rendered.ObjectExports.returns q.decl ctx w d)
    (typed : Typed.Parameters rs q.decl (q.decl.liveOnExit true) s) (match_ : Match ctx base m s c) :
    ∃ raw, c[d.1]?.join = some (.number raw) := by
  obtain ⟨a,hit,live⟩ := present out.1
  have h := (typed d.1 a hit).1
  rw [live,CallInventory.value_eq_join] at h
  obtain ⟨v,val⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_,pos,kind⟩ := match_.has (Scope.named out.2) (Option.join_eq_some.mp val)
  rw [out.2] at kind
  cases kind
  exact ⟨_,Option.join_eq_some.mpr pos⟩

private theorem actual (out : Compiler.Rendered.ObjectExports.returns q.decl ctx w d) :
    (outputs q.decl true c)[d.1]?.join = c[d.1]?.join := by
  obtain ⟨slot,found,live⟩ := present out.1
  have bound := (List.getElem?_eq_some_iff.mp found).1
  simp [outputs,bound,getElem!_def,found,live]

abbrev issued (e : Artifact p l root symbol action) (args : Slots) (dst : Nat → Pointer) (base : Bases)
    (m : Memory) (fuel : Nat) (helpers : C.Views.Helpers) :=
  C.Objects.Public.run e.unit.unit symbol (prepare args dst) base m.regions fuel helpers

/-- Valid live inputs and available, aligned output locations at
    entry. Only the slots used by the source have values. -/
structure Initial (e : Artifact p l root symbol action) (args : Slots) (dst : Nat → Pointer)
    (base : Bases) (m : Memory) : Prop where
  values : Objects.Initial e.worker base args m
  results : C.Objects.Public.Writable (destinations e.wrapper.header.parameters) (prepare args dst) base m.regions

/-- Result publication specified directly on the source's return
    tuple and complete final region table. -/
def writeback (e : Artifact p l root symbol action) (args : Slots) (dst : Nat → Pointer) (base : Bases)
    (flag : Bool) (items : List (Option Value)) (heap : Array ByteArray) :=
  if flag then publish base (prepare args dst) (fun i => (represent items)[i]?.join)
    (destinations e.wrapper.header.parameters) heap
  else some heap

/-- The worker's return guarantees enough room and initialized
    values for publication. The writeback uses exactly the values
    in the corresponding source return tuple. -/
theorem available {e : Artifact p l root symbol action} (input : Initial e args dst base m)
    (done : execute l root e.unit.unit base args m fuel = .returned flag c bytes)
    (match_ : outputs e.worker.link.image.proc.decl flag c = represent items) :
    ∃ final, writeback e args dst base flag items bytes = some final ∧
      C.Objects.Public.release e.wrapper.header (prepare args dst) base (.returned flag c bytes) = .returned flag final := by
  cases flag with
  | false => exact ⟨bytes,rfl,C.Objects.Public.refused⟩
  | true =>
    have agrees := execution e.worker input.values {} fuel
    rw [done] at agrees
    obtain ⟨_,_,_,_,typed,store⟩ := agrees.returned
    let ds := destinations e.wrapper.header.parameters
    let get : Values := fun i => c[i]?.join
    have staged : Staged ds get := fun d hit => stages (e.wrapper.results d hit) typed store
    have ready := C.Objects.Public.Writable.at input.results (C.Objects.Group.widths done)
    obtain ⟨final,published,_⟩ := C.Objects.Public.available ready staged
    refine ⟨final,?_,C.Objects.Public.released published⟩
    have same : ∀ d ∈ ds, (represent items)[d.1]?.join = get d.1 := by
      intro d hit
      rw [←match_]
      exact actual (e.wrapper.results d hit)
    rw [writeback,if_pos rfl,C.Objects.Public.publish_congr (f := fun i => (represent items)[i]?.join) same]
    exact published

end Public

end ViveProofs.Renderer.Objects
