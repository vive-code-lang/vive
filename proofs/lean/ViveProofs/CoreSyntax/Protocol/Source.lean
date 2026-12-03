-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Clauses
import ViveProofs.CoreSyntax.Protocol.Nominal
import ViveProofs.CoreSyntax.Linked.CapturedFields

/-! At compiler admission, an ordinary worker from a captured
    physical file receives just the protocol grants in its own
    original header. The source witness gives the indexed row,
    its Unicode tokenization, the complete preamble and the three
    clauses, including which exits inherit the incoming grants. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Source (Files Module Procedure)
open Vive.Source.Rows (Row all)
open Vive.Core.IR (CapabilityFrame)
open Vive.Std (Library)
open ViveProofs.Diagnostics.Captured (Textual)
open Ebnf (Segments)

structure Original (text : String) (number : Nat) (libs : List Library) (g : CapabilityFrame) where
  row : Row
  atLine : (all text)[number-1]? = some row
  position : File.Authored text row
  procedure : Procedure
  lead : List String
  clauses : Segments
  tokens : Unicode.Sentence row.slice.toString.toList (lead ++ clauses.words)
  preamble : Preamble lead procedure
  delimiters : clauses.canonical
  frame : clauses.Forms procedure.frame
  written : Clauses libs clauses g

private theorem physical {n : Nat} (read : File.Document text rows stop)
    (site : File.Site file rows raw) (number : n = raw.header.number)
    (parsed : Header.Declared raw.header.words p) (auth : Authority libs p.frame g) :
    Nonempty (Original text n libs g) := by
  obtain ⟨⟨r,index,at_,eq⟩,_⟩ := site.positions read
  obtain ⟨pre,c,words,head,valid,frm⟩ := source_clauses parsed
  refine ⟨⟨r,by rw [←read.all] at index; simpa [number] using index,at_,p,pre,c,?_,head,valid,frm,(clauses_iff frm).mp auth⟩⟩
  rw [←words,eq]
  exact (at_.words _).mp at_.written

theorem moduleAt (input : Textual files path text) (read : files.moduleAt path text = .ok unit)
    (mem : d ∈ unit.declarations.toList) (kind : Linked.Physical d.header.words)
    (opened : d.procedure = some q) (auth : Authority libs q.frame g) :
    Nonempty (Original text d.header.number libs g) := by
  obtain ⟨m,parse,link⟩ := Diagnostics.Captured.moduleAt input.toReads read
  obtain ⟨d',member,corresponds⟩ := link.each d mem
  have shape := corresponds.form (by simp [opened]) kind
  obtain ⟨_,_,cache,parsed⟩ := Linked.parseAt_original input parse
  obtain ⟨rows,_,doc,site⟩ := File.procedure_named (Bool.and_eq_true_iff.mp input.format).2 cache parsed member shape.block
  have eq := corresponds.frame
  rw [opened] at eq
  cases first : d'.procedure
  · simp [first] at eq
  · simp [first] at eq
    rw [eq] at auth
    obtain ⟨raw,p,loc,decl,_,head,_,markers⟩ := authored_at site first
    exact physical doc decl (corresponds.header.trans loc) head (markers.authority.mpr auth)

def Sourced (files : Files) (select : String → String → Prop) (modules : List Module) (out : Vive.Frontend.SourceDeclarations) :=
  ∃ v, ∀ path text, (path,text) ∈ files.texts → select path text →
    ∃ m ∈ modules, files.moduleAt path text = .ok m ∧
      ∀ d ∈ m.declarations.toList, Linked.Physical d.header.words →
        ∃ p ∈ out.program.procs, p.origin = path ∧ Nonempty (Linked.AuthoredWorker modules v m d p) ∧
          Nonempty (Original text d.header.number p.imports p.capabilities)

def Admission (files : Files) (select : String → String → Prop) (cfg : Vive.Core.Program → Vive.Core.Result Vive.Core.Program)
    (checked : Vive.Core.Checked) :=
  ∃ modules out program, Surface.OrderedModules files modules ∧ Vive.Frontend.declarations modules = .ok out ∧
    Sourced files select modules out ∧ cfg out.program = .ok program ∧ Vive.Core.check program = .ok checked

theorem admit {select : String → String → Prop} (done : Vive.Compiler.fromFiles files cfg = .ok checked)
    (physical_ : ∀ path text, (path,text) ∈ files.texts → select path text → Textual files path text) :
    Admission files select cfg checked := by
  obtain ⟨ms,out,_,ordered,parse,setup,check_⟩ := (Surface.admit_iff ..).mp done
  obtain ⟨v,workers⟩ := Linked.declarations_prepared parse
  refine ⟨ms,out,_,ordered,parse,⟨v,fun path text mem which => ?_⟩,setup,check_⟩
  obtain ⟨unit,here,read⟩ := Linked.loaded ordered mem
  have region := physical_ _ _ mem which
  obtain ⟨file,local_⟩ := Linked.moduleAt_local region read
  refine ⟨unit,here,read,fun d hit form => ?_⟩
  obtain ⟨p,worker,⟨w⟩⟩ := workers _ here d hit form (local_ d hit form)
  refine ⟨p,worker,by rw [w.typed.lexical.1,w.toWorker.path,file]; rfl,⟨w⟩,?_⟩
  rw [w.typed.lexical.2.2.2.2.2.2]
  exact moduleAt region read hit form w.opening w.authority

theorem fromFiles (done : Vive.Compiler.fromFiles files cfg = .ok checked) :
    Admission files (Textual files) cfg checked := admit done fun _ _ _ h => h

end ViveProofs.CoreSyntax.Protocol
