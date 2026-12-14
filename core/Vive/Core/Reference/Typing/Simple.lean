-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Access
import Vive.Core.Reference.Typing.Operands
import Vive.Core.Reference.Typing.Rows
import Vive.Core.Reference.FrameOccupancy.Operations

/-! Ordered writes in the logical transfer correspond to the actual
    interpreter's writes, including last-use clearing of several loans. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (simple simple_sound layout Fact Edges)

variable {resources : Resources}

macro "reduce_writes" : tactic =>
  `(tactic| (simp only [Typing.result, Typing.updates, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; operand_facts at ⊢))

theorem clear_reverse (ids : List Nat) (f : Frame) :
    ids.reverse.foldl (fun s i => s.setIfInBounds i .vacant) f = ids.foldl (fun s i => s.setIfInBounds i .vacant) f :=
  assign_perm (List.reverse_perm ids) (fun _ => .vacant) f

def Fresh [Resources] (m : Memory) (op : Op) :=
  ∀ dst src, op.lend? = some (dst,src) → Resources.bytes m.regions.size

theorem Realizes.windowRegion (st : Realizes g f s) (shape : Shape g op) :
    ∀ w parent, op = .openWindow w → readByteView s w.source = .ok parent → Resources.admits parent.region := by
  rintro w _ rfl read
  exact st.byteRegion (octet_layout (Ty.byteWindow_parent shape.2.2)) read

theorem Realizes.simple (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (success : out.ok)
    (known : simple g.caller (row g f) op = some e) :
    Realizes g (result g f op true) out.slots := by
  have matched := (simple_sound (st.facts (args := #[])) ran known (st.windowRegion shape)).next
  simp only [Edges.observed, success, if_true] at matched
  apply Describes.realizes _ matched
  have base := st.describes
  have refs := sources reads
  cases op <;> cases known
  case bank | protocol | choice => cases ran
  case endLoans ids =>
    reduce_writes
    simp [Function.comp_def, List.foldl_map]
    rw [List.foldr_map, ← List.foldl_reverse]
    change Describes g (ids.reverse.foldl (fun a i => a.setIfInBounds i .vacant) f) _
    rw [clear_reverse]
    exact base.clearMany _
  case openWindow w =>
    obtain ⟨d,src,first,n,series⟩ := w
    have k : layout g.records (g.ty d) = .bytes := octet_layout shape.2.1
    cases series <;> reduce_writes <;> simp [Option.mapM, StateT.run_bind, StateT.run_pure, recordArg_run]
    all_goals exact base.write (fact := .bytes) (by rw [k]; rfl)
  case lookup | store =>
    reduce_writes
    operand_facts at refs
    simp only [Shape] at shape
    exact base.same (by rw [refs, shape]; rfl)
  case drop | clear | releaseEmpty =>
    reduce_writes
    exact base.clear _
  case move src dst =>
    reduce_writes
    rw [Array.setIfInBounds_comm _ _ shape.1.symm]
    operand_facts at refs
    exact (base.clear src).write (by rw [refs, shape.2.1]; rfl)
  case divmod q r =>
    reduce_writes
    rw [Array.setIfInBounds_comm _ _ shape.2.2.symm]
    apply Describes.write
    · exact base.write (by rw [shape.1]; rfl)
    · rw [shape.2.1]; rfl
  all_goals
    reduce_writes
    simp only [Shape] at shape
    first | exact base | exact base.write (by simp [shape, layout, Fact.kind])

end Vive.Core.Reference.Typed
