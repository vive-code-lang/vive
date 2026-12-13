-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed
import ViveProofs.Parser.Layout.Retained.Replay

/-! Connect the original physical header, its indented lexical
    block and the operand timeline of a completed logical return. -/
namespace ViveProofs.Framed
open Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Framed
open Vive.Core Vive.Core.Reference
open Vive.Surface.Frame.Logical (Header)
open Parser.Layout.Retained (AuthoredAt)

/-- The header orders the written names. Return events use their physical
    operand spellings, including the protected name for `else`. -/
def destinations (header : Header) (ok : Bool) :=
  (if ok then header.outputs.map (·.name) else header.failure).map Vive.SourceSlots.operandName

theorem header_results {src : Frame.Source} (captured : AuthoredAt snapshot file codes row header src.body)
    (ok : Bool) : FrameOrigin.authored.outputs src ok = some (destinations header ok) := by
  have fields := Parser.Layout.exit_names header captured.ambientExits
  cases ok <;> simp [FrameOrigin.outputs,exitNames,destinations,fields.2.1,fields.2.2.1]

variable {src : Frame.Source} {ctx : Selection.Context} {g : Checked} {q : CheckedProc} {b : Body src ctx g q}

theorem header_names (captured : AuthoredAt snapshot file codes row header src.body)
    (checked : b.Properties) (plan : readProgram src q.decl.origin = .ok p)
    (direct : p.origin = .authored) (member : site ∈ p.exits.toList) (tuple : site.tuple? = some ret) :
    destinations header ret.spec.1 = ret.result.values.map ReturnedPlace.destination := by
  have names := checked.names_at plan member tuple
  rw [direct,header_results captured] at names
  exact Option.some.inj names

theorem header_singleton (captured : AuthoredAt snapshot file codes row header src.body)
    (checked : b.Properties) (plan : readProgram src q.decl.origin = .ok p)
    (direct : p.origin = .authored) (member : site ∈ p.exits.toList) (name : destinations header ok = [dst])
    (parsed : Statement.parse site.parser site.header = .ok (.returnValues ok [e])) :
    ∃ result : Returned ok [e], site.tuple? = some ⟨(ok,[e]),result⟩ ∧
      result.values.map ReturnedPlace.destination = [dst] :=
  checked.singleton plan member (by rw [direct,header_results captured,name]) parsed

/-- The original header supplies the ordered destinations on the
    selected exit. Each operand value is recovered from the same
    sequence of observations of the concrete provider execution. -/
theorem header_returned (captured : AuthoredAt snapshot file codes row header src.body)
    (checked : b.Properties) (plan : readProgram src q.decl.origin = .ok p) (direct : p.origin = .authored)
    (size : args.size = q.decl.args.length)
    (run : Provider.Execution g policy oracle (Machine.frame q args) [] m state (.returned ok slots) mem final) :
    ∃ pc events i, Frame.Order.Actual g q policy (entrySlots q args) pc slots events ∧
      q.code[pc]? = some (.ret ok) ∧ Frame.Order.Reached (Frame.Expansion.source b) q i pc ∧
      ∀ site ∈ p.exits.toList, ∀ ret, site.tuple? = some ret → ret.result.returnPC b.script = .ok i →
        ret.spec.1 = ok ∧ destinations header ok = ret.result.values.map ReturnedPlace.destination ∧
          ret.result.Timeline (Frame.Expansion.source b) q policy (entrySlots q args) slots events := by
  obtain ⟨pc,events,i,prior,end_,here,_,result⟩ := checked.publications.execution plan size run
  refine ⟨pc,events,i,prior,end_,here,?_⟩
  intro site member ret tuple reached
  obtain ⟨end_,values⟩ := result site member ret tuple reached
  exact ⟨end_,end_ ▸ header_names captured checked plan direct member tuple,values⟩

end ViveProofs.Framed
