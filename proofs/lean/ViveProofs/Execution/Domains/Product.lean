-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.State

/-! Packing and unpacking transport the mathematical values of all fields in order. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

variable {g : Env} {ids : List Nat} {vs : List Value}
theorem Contents.cons (left : Valid rs t v) (right : Contents rs (.product ts) (.record vs)) :
    Contents rs (.product (t::ts)) (.record (v::vs)) := by
  cases right with
  | plain => contradiction
  | product size items =>
    refine .product (by simp [size]) ?_
    intro ty w hit
    rcases List.mem_cons.mp hit with same | mem
    · cases same; exact left
    exact items ty w mem

theorem State.gather (h : State g s) (read : ids.mapM (liveAt s) = .ok vs) :
    Contents g.records (.product (ids.map g.ty)) (.record vs) := by
  induction ids generalizing vs with
  | nil => cases read; exact .product rfl (by simp)
  | cons i ids ih =>
    rw [List.mapM_cons] at read
    obtain ⟨v,got,next⟩ := Result.bind_ok read
    obtain ⟨rest,raw,done⟩ := Result.bind_ok next
    cases done
    exact .cons (h.read got) (ih raw)

theorem Values.spread (h : Values g.records g.slots s) (fields : Contents g.records (.product (ids.map g.ty)) (.record vs)) :
    Values g.records g.slots ((ids.zip vs).foldl (fun (s : Slots) (i,v) => s.set! i v) s) := by
  apply h.assign
  intro i v hit
  obtain ⟨j,bound,eq⟩ := List.mem_iff_getElem.mp hit
  rw [List.getElem_zip] at eq
  cases eq
  simp only [List.length_zip] at bound
  exact fields.field (i:=j) (by simp [show j < ids.length by omega]) (getElem?_pos _ _ (by omega))

theorem State.pack (h : State g s) (shape : Shape g (.pack dst ids))
    (run : runOp policy s m (.pack dst ids) = .ok out) : Values g.records g.slots out.slots := by
  obtain ⟨vs,read,done⟩ := Result.bind_ok run
  cases done
  exact (h.values.remove ids).put (.from (Typed.product_layout shape.2) rfl (h.gather read))

theorem State.unpack (h : State g s) (shape : Shape g (.unpack src ids))
    (run : runOp policy s m (.unpack src ids) = .ok out) : Values g.records g.slots out.slots := by
  obtain ⟨v,read,done⟩ := Result.bind_ok run
  cases v <;> try contradiction
  cases done
  exact (h.values.clear src).spread ((h.read read).atType (Typed.product_layout shape.2))

end ViveProofs.Execution.Domains
