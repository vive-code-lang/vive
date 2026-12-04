-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Dispatch.Selection.Graph

/-! Inspect just the relevant forms of a checked instruction.
    Matching the call projection recovers its actual type arguments. -/
namespace ViveProofs.CoreSyntax.Dispatch.Selection
open Vive.Core

structure Test where
  tag : Nat
  value : UInt64
  yes : Nat
  no : Nat

structure Arm where
  name : String
  args : List Nat
  ok : Nat
  err : Nat
  deriving DecidableEq

def test? : Option Instr → Option Test
  | some (.step (.cmp .eq (.reg index) (.lit n)) yes no) => some ⟨index,n,yes,no⟩
  | _ => none

def arm? : Option Instr → Option Arm
  | some (.step (.call name _ args []) ok err) => some ⟨name,args,ok,err⟩
  | _ => none

def jump? : Option Instr → Option Nat
  | some (.jump pc) => some pc
  | _ => none

def ret? : Option Instr → Option Bool
  | some (.ret ok) => some ok
  | _ => none

theorem test_iff : test? site = some t ↔ site = some (.step (.cmp .eq (.reg t.tag) (.lit t.value)) t.yes t.no) := by
  constructor
  · unfold test?; split <;> intro h <;> cases h; rfl
  · rintro rfl; rfl

theorem arm_iff : arm? site = some a ↔ ∃ params, site = some (.step (.call a.name params a.args []) a.ok a.err) := by
  constructor
  · unfold arm?; split <;> intro h <;> cases h; exact ⟨_,rfl⟩
  · rintro ⟨_,rfl⟩; rfl

theorem jump_iff : jump? site = some pc ↔ site = some (.jump pc) := by
  constructor
  · unfold jump?; split <;> intro h <;> cases h; rfl
  · rintro rfl; rfl

theorem ret_iff : ret? site = some ok ↔ site = some (.ret ok) := by
  constructor
  · unfold ret?; split <;> intro h <;> cases h; rfl
  · rintro rfl; rfl

instance : Decidable (Bound q f d) := by
  unfold Bound Supplied
  cases d.transfer with
  | call => infer_instance
  | tail =>
    letI (i : Nat) (ok : Bool) : Decidable (q.code[i]? = some (.ret ok)) :=
      decidable_of_iff _ ret_iff
    infer_instance

end ViveProofs.CoreSyntax.Dispatch.Selection
