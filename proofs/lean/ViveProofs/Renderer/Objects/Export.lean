-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Public
import Vive.C.Objects.Public.Separation

namespace ViveProofs.Renderer.Objects
namespace Public
open Vive Core Reference
open Compiler.Rendered.ObjectExports (Artifact prepare result_location)
open C.Objects.Public (Pointer destinations publish)
open Diagnostics.Debug.Definition (Includes joined)
variable {p : Checked} {l : Native.Lowering} {e : Artifact p l root symbol action} {i : Nat}

theorem definition (e : Artifact p l root symbol action) :
    ∃ text, action = .ok e.unit ∧ Includes text e.unit.code ∧
      C.Objects.Public.Parser.parse (C.Objects.Declarations.registry e.unit.unit.declarations) text = some e.wrapper.header ∧
      e.wrapper.header.name = symbol := by
  obtain ⟨text,last,parsed⟩ := Option.bind_eq_some.mp e.wrapper.parsed
  obtain ⟨w,read,match_⟩ := Option.bind_eq_some.mp parsed
  by_cases named : w.name = symbol
  · simp [guard,named] at match_
    subst w
    have member := List.mem_of_getLast? last
    exact ⟨text,e.emitted,(joined (List.mem_append_right _ member) _).after _,read,named⟩
  · simp [guard,named] at match_
    cases match_

/-- Each returned scalar occupies its own declared range. Reading
    that range in the final byte table gives the little-endian
    representation of the corresponding original source value. -/
theorem resultBytes (input : Initial e args dst base m) (ok : admitted e args dst base)
    (done : writeback e args dst base true slots heap = some final)
    (pos : e.wrapper.header.parameters[i]? = some (.result ty)) :
    ∃ raw, (represent slots)[i]?.join = some (.number raw) ∧ ∀ j < ty.width,
      final[(dst i).region]!.data[(dst i).offset.toNat+j]? = some ((raw >>> (8*j).toUInt64).toUInt8) := by
  have declared : (i,ty) ∈ destinations e.wrapper.header.parameters := C.Objects.Public.destination_iff.mpr pos
  have unique := C.Objects.Public.Admitted.distinct ok input.results
  obtain ⟨ptr,at_,_⟩ := input.results _ declared
  rw [result_location at_] at at_
  obtain ⟨raw,value⟩ := C.Objects.Public.staged done _ declared
  exact ⟨raw,value,fun j lt => C.Objects.Public.published unique declared value at_ j lt done⟩

/-- Publication touches only the bytes designated by the caller's
    result pointers. Refusal publishes no bytes. -/
theorem frame (done : writeback e args dst base flag slots heap = some final)
    (outside : C.Objects.Public.Outside (prepare args dst) (destinations e.wrapper.header.parameters) r off) :
    final[r]!.data[off]? = heap[r]!.data[off]? := by
  cases flag with
  | false => cases done; rfl
  | true => exact C.Objects.Public.retained outside done

/-- The worker's last bytes in every input range survive wrapper
    publication, including when outputs occupy another part of the
    same allocation. -/
theorem inputBytes (input : Initial e args dst base m) (ok : admitted e args dst base)
    (done : writeback e args dst base flag slots heap = some final)
    (hit : e.wrapper.header.parameters[i]? = some (.span edit ty width align))
    (bound : j < C.Objects.Public.amount e.wrapper.header.parameters (prepare args dst) i) :
    let ptr := (prepare args dst)[i]!.pointer
    final[ptr.region]!.data[ptr.offset.toNat+j]? = heap[ptr.region]!.data[ptr.offset.toNat+j]? :=
  frame done (C.Objects.Public.Admitted.input ok input.results hit bound)

end Public

end ViveProofs.Renderer.Objects
