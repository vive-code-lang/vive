-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Execution

/-! The meaning of a resolved Surface module, before its physical
    layout or lowering. A procedure call names another resolved
    definition in this module. The executable and relational
    interpretations both use these logical names directly. -/
namespace Vive.Compiler.Correspondence.Lexical
def findFunction (m : Surface.CheckedModule) (name : String) :=
  m.functions.find? (fun f => f.decl.name.text == name)

namespace Program

def ofModule (m : Surface.CheckedModule) : Program := fun key => do
  let fn ← findFunction m key
  let proc ← (Procedure.read m.types fn).toOption
  return ⟨proc,some⟩

theorem ofModule_iff : ofModule m key = some defn ↔
    ∃ fn proc, findFunction m key = some fn ∧ Procedure.read m.types fn = .ok proc ∧ defn = ⟨proc,some⟩ := by
  cases h : findFunction m key with
  | none => simp [ofModule,h]
  | some f => cases r : Procedure.read m.types f <;> simp [ofModule,h,r,Except.toOption,eq_comm]

/-- The operands of each request are the values computed by this
    resolved body. Its reply comes from the named declaration, whose
    own execution is interpreted by the same rule. -/
theorem module_produces : (ofModule m).produces name args value ↔
    ∃ fn proc log, findFunction m name = some fn ∧ Procedure.read m.types fn = .ok proc ∧
      args.length = proc.arity ∧ proc.yields args log value ∧
      ∀ ev ∈ log, (ofModule m).Answers (Request.localKey some ev.request) ev.args ev.answer := by
  constructor
  · intro h
    cases h with
    | invoke d count run replies =>
      obtain ⟨fn,proc,found,src,rfl⟩ := ofModule_iff.mp d
      exact ⟨fn,proc,_,found,src,count,run,replies⟩
  · rintro ⟨fn,proc,tr,found,src,count,run,replies⟩
    exact .invoke (ofModule_iff.mpr ⟨fn,proc,found,src,rfl⟩) count run replies

theorem module_return : (ofModule m).returns name args value ↔
    ∃ fn proc log, findFunction m name = some fn ∧ Procedure.read m.types fn = .ok proc ∧
      args.length = proc.arity ∧ proc.yields args log (Packet.atom value) ∧
      ∀ ev ∈ log, (ofModule m).Answers (Request.localKey some ev.request) ev.args ev.answer := module_produces

end Program

end Vive.Compiler.Correspondence.Lexical
