-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Directive
import ViveProofs.Diagnostics.Scheduled

/-! VC-018. Given the native emitter for an issuing worker, its PC
    marker recovers exactly the source file and row of the operation
    reported by Reference. The member's source name survives in both
    the parsed declaration and the specialized worker. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core Native

private theorem positive (hit : textAt texts path number = some text) : number > 0 := by
  cases number with
  | zero => cases hit
  | succ => omega

/-- One path and row observable both in the source snapshot and from
    the independently parsed native directive. -/
def Marked (files : Vive.Source.Files) (e : Emitter) (info : DebugInfo) (pc : Nat) (s : Vive.C.Statement) :=
  ∃ modules, files.modules = .ok modules ∧
    ∃ u ∈ modules, ∃ d ∈ u.declarations.toList, ∃ name,
      (d.procedure.bind fun p => (declaredProc p.name).toOption.map (·.name)) = some name ∧
      e.proc.decl.sourceName = d.sourceName?.getD name ∧
      ∃ line ∈ d.body.toList, ∃ text, textAt files.sourceTexts (fileOf u line) line.number = some text ∧
        explicit line.words ∧ (explicit (Vive.Source.tokens text) ∨ CallsFault line text) ∧
        (siteAt e.proc pc).location = address u line ∧
        ∃ marker, e.atPC pc s = .located marker s ∧
          readDirective marker = some (info.sourcePath (fileOf u line),line.number)

theorem marked (e : Emitter) (enabled : e.debugInfo = some info)
    (site : Origin files input named e.proc pc i) : Marked files e info pc s := by
  obtain ⟨owner,mem,decl,contains,⟨spelling,sourceName,_⟩,line,written,explicit_,location,text,at_,op⟩ := site.written
  have original : textAt files.sourceTexts (fileOf owner line) line.number = some text := by simpa using at_
  have inside := site.present
  have here := getElem?_pos e.proc.decl.body pc inside
  have loc : e.proc.decl.body[pc].location = s!"{fileOf owner line}:{line.number}" := by
    simpa only [siteAt,here,Option.map_some,Option.getD_some,address] using location
  refine ⟨site.modules,site.captured,owner,mem,decl,contains,_,spelling,site.sourceName.trans sourceName.symm,
    line,written,text,original,explicit_,op,location,?_⟩
  exact atPC e enabled here loc (positive original) s

/-- A host-issued fault and the native marker at its PC share an
    underlying source declaration, text and location. The emitter
    must use the same worker as the one reported by the host. -/
theorem issuer {c : Report files root} (h : Issuer c f msg) (e : Emitter) (uses : e.proc = f.proc) (enabled : e.debugInfo = some info) :
    msg = (siteAt e.proc f.pc).message ∧ Marked files e info f.pc s := by
  obtain ⟨i,⟨origin⟩⟩ := h.source
  rw [←uses] at origin
  exact ⟨by rw [uses]; exact h.diagnostic,marked e enabled origin⟩

end ViveProofs.Diagnostics.Debug
