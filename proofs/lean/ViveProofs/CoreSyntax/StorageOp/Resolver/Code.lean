-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Resolver.Line
import ViveProofs.CoreSyntax.StorageOp.Resolver.ReadOnly
import ViveProofs.CoreSyntax.Decode.Body

/-! The prepared body resolves to an indexed code array
    exactly when each line has its declared instruction
    and obeys the projected-actual write restriction. -/
namespace ViveProofs.CoreSyntax.StorageOp.Resolver
open Vive.Core
open Admission (Resolution)

def Decoded (r : Resolution) (pc : Nat) (src : Line) (out : Instr) :=
  Instruction r.program.records r.operands r.labels r.prepared.decl.body.size pc src (r.prepared.callAt pc) out ∧
    Projection.Allowed r src out

theorem decoded_iff : Decode.Decoded r pc line ins ↔ Decoded r pc line ins := by
  simp only [Decoded,Decode.Decoded,instruction_iff,Projection.allowed_iff]

theorem row_iff (r : Resolution) : r.instruction pc line = .ok ins ↔ Decoded r pc line ins :=
  (Decode.instruction_iff r).trans decoded_iff

def Code (r : Resolution) (code : Array Instr) :=
  code.size = r.decl.body.size ∧ ∀ (pc : Nat) line, r.decl.body[pc]? = some line →
    ∃ ins, code[pc]? = some ins ∧ Decoded r pc line ins

theorem all_iff : Decode.Rows r code ↔ Code r code := by
  constructor
  · intro h
    refine ⟨h.length,fun pc line hit => ?_⟩
    obtain ⟨ins,loc,ok⟩ := h.at_index hit
    exact ⟨ins,loc,decoded_iff.mp ok⟩
  · rintro ⟨len,all⟩
    refine ⟨len,fun pc h => ?_⟩
    obtain ⟨ins,loc,ok⟩ := all pc _ (Array.getElem?_eq_getElem (len ▸ h))
    cases Option.some.inj ((Array.getElem?_eq_getElem h).symm.trans loc)
    exact decoded_iff.mpr ok

theorem code_iff (r : Resolution) : r.code = .ok code ↔ Code r code := (Decode.code_iff r).trans all_iff

theorem code_refused_iff (r : Resolution) : (∃ err, r.code = .error err) ↔ ¬∃ code, Code r code := by
  simp only [←code_iff]
  cases r.code <;> simp

end ViveProofs.CoreSyntax.StorageOp.Resolver
