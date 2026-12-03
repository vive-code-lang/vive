-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Declaration
import ViveProofs.CoreSyntax.Linked.Fault

/-! Recover original declaration and row coordinates through both
    layout resolution and linked procedure typing. The signature is
    interpreted with the concrete types produced by layout inference. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Module Declaration Procedure statement)
open Vive.Core (Proc Line)
open Vive.Frontend (Vocabulary Inputs SourceDeclarations declarations locatedLine)
open Header (bind_iff)

def Compiled (modules : List Module) (out : SourceDeclarations) :=
  ∃ prepared files scope, Vive.Frontend.Layouts.resolve modules = .ok prepared ∧ Plan prepared files scope out

theorem declarations_iff : declarations modules = .ok out ↔ Compiled modules out := by
  simp only [declarations,bind_iff,parseLinked_iff,Compiled,exists_and_left]

/-- A module and declaration prior to layout elaboration supply
    this typed worker, with a one-to-one body row correspondence. -/
structure Worker (v : Vocabulary) (m : Module) (d : Declaration) (p : Proc) where
  input : Inputs
  path : input.path = m.file.getD ""
  declaration : Declaration
  retained : Layouts.SameDecl d declaration
  source : Procedure
  parsed : declaration.procedure = some source
  typed : Typed v input declaration source p

theorem Worker.identity (w : Worker v m d p) :
    ∃ s, d.procedure = some s ∧ Lexical w.input d s p ∧
      Types.Declaration s.name ⟨p.name,p.params,p.keyParams,p.orderParams,p.floatFamily⟩ := by
  obtain ⟨q,parsed,name,cold⟩ := w.retained.proc w.parsed
  have info := w.typed.lexical
  have shape := w.typed.signature.1
  rw [name] at shape
  have priv : w.declaration.isPrivate = d.isPrivate := by simp only [Declaration.isPrivate,w.retained.header]
  unfold Lexical at info
  rw [w.retained.header,w.retained.names.1,w.retained.names.2,priv,cold] at info
  exact ⟨q,parsed,info,shape⟩

def Worker.assigned (w : Worker v m d p) (i pc : Nat) (ln : Line) := AtPC v w.input w.declaration p i pc ln

theorem Worker.pc_iff (w : Worker v m d p) : p.body[pc]? = some row ↔ ∃ i, w.assigned i pc row := w.typed.pc_iff

theorem Worker.unique (w : Worker v m d p) (one : w.assigned i pc a) (two : w.assigned j pc b) : i = j ∧ a = b :=
  AtPC.unique one two

theorem Worker.site (w : Worker v m d p) (site : w.assigned i pc row) :
    ∃ ln, d.body[i]? = some ln ∧ row.location = (locatedLine (m.file.getD "") ln).location ∧
      (row.words = ["fault"] → (statement ln.words).2 = ["fault"]) := by
  obtain ⟨revised,in_,loc,mark⟩ := AtPC.origin site
  obtain ⟨ln,hit,same⟩ := w.retained.lines.index (i := i) (b := revised) (by simpa using in_)
  refine ⟨ln,by simpa using hit,?_,fun e => same.command.fault.mp (mark e)⟩
  simp only [loc,locatedLine,w.path,same.number,same.file]

/-- Every ordinary declaration in the original module list
    contributes a worker, with the same lexical header and sites. -/
theorem declarations_physical (run : declarations modules = .ok out) :
    ∃ v, ∀ m ∈ modules, ∀ d ∈ m.declarations.toList, Physical d.header.words →
      ∃ p ∈ out.program.procs, Nonempty (Worker v m d p) := by
  obtain ⟨ms,files,v,layout,plan⟩ := declarations_iff.mp run
  have same := Layouts.resolve layout
  refine ⟨v,fun m has d mem original => ?_⟩
  obtain ⟨unit,member,kept⟩ := same.target has
  obtain ⟨cooked,found,rel⟩ := kept.decls.target mem
  have physical : Physical cooked.header.words := by rwa [rel.header]
  obtain ⟨f,src,p,input,parsed,pub,typed⟩ := plan.physical member found physical
  have path : f.path = m.file.getD "" := by rw [(inventory input).1,kept.file]
  exact ⟨p,pub,⟨⟨f,path,cooked,rel,src,parsed,typed⟩⟩⟩

structure SourceFault (modules : List Module) (p : Proc) (pc : Nat) (row : Line) where
  unit : Module
  member : unit ∈ modules
  declaration : Declaration
  authored : declaration ∈ unit.declarations.toList
  form : Physical declaration.header.words
  scope : Vocabulary
  worker : Worker scope unit declaration p
  index : Nat
  assigned : worker.assigned index pc row
  line : Vive.Source.Line
  selected : declaration.body[index]? = some line
  location : row.location = (locatedLine (unit.file.getD "") line).location
  explicit_ : (statement line.words).2 = ["fault"]

/-- A fault in a raw Core program resolves to the explicit source
    command in the original module set passed to declarations. -/
theorem declarations_fault (run : declarations modules = .ok out) (published : p ∈ out.program.procs)
    (hit : p.body[pc]? = some row) (op : row.words = ["fault"]) : Nonempty (SourceFault modules p pc row) := by
  obtain ⟨ms,files,v,layout,plan⟩ := declarations_iff.mp run
  obtain ⟨origin⟩ := plan.fault published hit op
  obtain ⟨m,member,same⟩ := (Layouts.resolve layout).member origin.member
  obtain ⟨d,found,rel⟩ := same.decls.member origin.authored
  have head := origin.form
  rw [rel.header] at head
  have path : origin.file.path = m.file.getD "" := by rw [(inventory origin.parsed).1,same.file]
  let worker : Worker v m d p := ⟨_,path,_,rel,_,origin.header,origin.typed⟩
  obtain ⟨ln,idx,loc,signal⟩ := worker.site origin.site
  exact ⟨⟨m,member,d,found,head,v,worker,origin.index,origin.site,ln,idx,loc,signal op⟩⟩

end ViveProofs.CoreSyntax.Linked
