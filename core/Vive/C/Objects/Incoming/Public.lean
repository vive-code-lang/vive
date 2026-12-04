-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Incoming.Execution
import Vive.C.Objects.Public.Invoke
import Vive.C.Objects.Public.Separation

namespace Vive.C.Objects.Incoming
open Machine (Bases)
open Public (Shape Arguments)

structure Header extends Public.Wrapper where
  slices : List Nat
  deriving Repr, DecidableEq

def wrapper (u : TranslationUnit) (name : String) : Option Header := do
  let (w,slices) ← Public.Parser.describe (Declarations.registry u.declarations) (← u.definitions.getLast?)
  guard (w.name == name)
  return ⟨w,slices⟩

def exportCall (u : TranslationUnit) (name : String) (args : Arguments) (base : Bases) (heap : Memory)
    (fuel : Nat) (helpers := Views.Helpers.specified) (engine : Public.Engine := run) :=
  match wrapper u name with
  | none => Public.Status.undefined
  | some w => Public.invoke w.toWrapper u args base heap fuel helpers engine

def extent (ps : List Shape) (args : Arguments) (i : Nat) :=
  args[i]!.pointer.covers (Public.amount ps args i)

/-- The union of the public mutable input extents. No result
    staging or internal object belongs to this range. -/
def writes (ps : List Shape) (args : Arguments) (r k : Nat) :=
  ∃ i ty width align, ps[i]? = some (.span true ty width align) ∧ extent ps args i r k

theorem apart (h : Public.Admitted ps args base)
    (writer : ps[i]? = some (.span true w stride align)) (reader : ps[j]? = some (.span false t width alignment)) :
    ∀ r k, extent ps args i r k → ¬extent ps args j r k := by
  have has : Views.Region.view i true ∈ Public.regions ps := Public.member writer rfl
  have see : Views.Region.view j false ∈ Public.regions ps := Public.member reader rfl
  have diff : Views.Region.view i true ≠ Views.Region.view j false := by simp
  have spans := h.2
  rw [Public.pair has see diff] at spans
  have sized (idx : Nat) (edit : Bool) (v : String) (stride a : Nat) (hit : ps[idx]? = some (.span edit v stride a)) :
      Public.amount ps args idx < 2^64 := (h.1 idx (by simp [Public.param,hit,Shape.input])).1
  intro r k ⟨eq,lo,hi⟩ ⟨eq',lo',hi'⟩
  let x := k-args[i]!.pointer.offset.toNat
  let y := k-args[j]!.pointer.offset.toNat
  have pos : x < ((Views.Region.view i true).range (Public.addresses ps args base)).size.toNat := by
    change x < Public.amount ps args i % 2^64
    rw [Nat.mod_eq_of_lt (sized _ _ _ _ _ writer)]; omega
  have pos' : y < ((Views.Region.view j false).range (Public.addresses ps args base)).size.toNat := by
    change y < Public.amount ps args j % 2^64
    rw [Nat.mod_eq_of_lt (sized _ _ _ _ _ reader)]; omega
  have a : (Public.address args base i).toNat + x < 2^64 := by
    rcases spans.fits _ has with empty|⟨_,limit⟩
    · rw [empty] at pos; cases pos
    · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left pos _) limit
  have b : (Public.address args base j).toNat + y < 2^64 := by
    rcases spans.fits _ see with empty|⟨_,limit⟩
    · rw [empty] at pos'; cases pos'
    · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left pos' _) limit
  have ne := spans.address_ne has see diff rfl x y pos pos'
  change (Public.address args base i).toNat+x ≠ (Public.address args base j).toNat+y at ne
  simp only [Public.address,Public.Pointer.address,←eq,←eq',UInt64.toNat_add] at a b ne
  omega

theorem protected_ (h : Public.Admitted ps args base) (slice : ps[j]? = some (.span false t w a))
    (pos : extent ps args j r k) : ¬writes ps args r k :=
  fun ⟨_i,_ty,_width,_align,writer,edit⟩ => apart h writer slice r k edit pos

end Vive.C.Objects.Incoming
