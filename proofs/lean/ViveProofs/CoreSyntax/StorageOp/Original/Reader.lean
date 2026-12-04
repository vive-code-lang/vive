-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Original.Block

/-! For an eligible ordinary procedure, public compiler success
    supplies a grammatical derivation on the literal source rows
    of its header and body, prior to all lowering. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Source (Module)
open Vive.Frontend (SourceDeclarations declarations)
open Ebnf (Reference)
open Grammar (Rules)

def Procedures (g : Rules) (text : String) (file : Option String) (ms : List Module) (m : Module) (ds : SourceDeclarations) :=
  ∃ v, ∀ d ∈ m.declarations.toList, Ebnf.Ordinary.Prefix d →
    ∃ document stop pre hd rows last tail, File.Document text document stop ∧
      document = pre ++ hd :: (rows ++ last :: tail) ∧ File.Interval file hd rows d ∧ File.written last = ["end"] ∧
      ∃ p ∈ ds.program.procs, Nonempty (Linked.AuthoredWorker ms v m d p) ∧ (Rows rows → Parameters p → Complete g hd rows)

theorem procedures (r : Reference md) (h : Bound.Headers r.rules text file ms m ds o) :
    Procedures r.rules text file ms m ds := by
  obtain ⟨v,claim⟩ := h
  refine ⟨v,fun d mem prefix_ => ?_⟩
  obtain ⟨loc,p,worker,w,_,run⟩ := claim d mem prefix_
  obtain ⟨doc,stop,origin,pre,hd,rows,last,tail,split,site,ending⟩ := loc
  exact ⟨doc,stop,pre,hd,rows,last,tail,origin,split,site,ending,p,worker,⟨w⟩,complete r prefix_ site w run⟩

theorem fromSource (r : Reference md) (physical : File.standalone text) (ok : Vive.Compiler.fromSource text = .ok checked) :
    ∃ m defs, Vive.Source.parse text = .ok m ∧ declarations [m] = .ok defs ∧ Procedures r.rules text none [m] m defs := by
  obtain ⟨m,ds,parsed,typed,_,_,heads⟩ := Bound.fromSource r physical ok
  exact ⟨m,ds,parsed,typed,procedures r heads⟩

theorem fromFiles (r : Reference md) (ok : Vive.Compiler.fromFiles files = .ok checked) :
    ∃ ms defs, files.modules = .ok ms ∧ declarations ms = .ok defs ∧
      ∀ path text, (path,text) ∈ files.texts → File.Immediate.originalFile files path text →
        ∃ m ∈ ms, files.moduleAt path text = .ok m ∧ Procedures r.rules text (some path) ms m defs := by
  obtain ⟨ms,ds,parsed,typed,_,_,each⟩ := Bound.fromFiles r ok
  refine ⟨ms,ds,parsed,typed,?_⟩
  intro path text file origin
  obtain ⟨m,mem,at_,heads⟩ := each path text file origin
  exact ⟨m,mem,at_,procedures r heads⟩

end ViveProofs.CoreSyntax.StorageOp.Original
