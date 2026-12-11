-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Reader
import Vive.Compiler.Correspondence.Specialization
import ViveProofs.Diagnostics.Scan
import Vive.Core.Check.Capabilities
import Vive.Core.Result.Attach

/-! For an explicit fault, check which original declaration owns the
    instruction and which physical line of the captured input contains it.
    The checked graph may use a different PC and a private worker symbol. -/
namespace ViveProofs.Diagnostics
open Vive.Core Reference Reference.Machine Vive.Compiler.Correspondence
open Vive

def fileOf (u : Source.Module) (l : Source.Line) := l.file.getD (u.file.getD "")

def address (u : Source.Module) (l : Source.Line) := s!"{fileOf u l}:{l.number}"

def textAt (texts : Source.Texts) (file : String) (number : Nat) : Option String := do
  guard (number > 0)
  let text ← texts.lookup file
  (text.splitOn "\n")[number-1]?

def names (u : Source.Module) (d : Source.Declaration) (original : Proc) : Prop :=
  (d.procedure.bind fun p => (declaredProc p.name).toOption.map (·.name)) = some original.name ∧
    d.sourceName?.getD original.name = original.sourceName ∧ address u d.header = original.location

def explicit (words : List String) := (Source.statement words).2 = ["fault"]

/-- A framed fault is written as a call, possibly inside another
    statement. Confirm both the physical spelling at the emitted column
    and the lexed empty argument list at that position. -/
def CallsFault (l : Source.Line) (text : String) : Prop :=
  let ts := (Vive.Surface.lexFrame "" text l.number).toOption.getD #[]
  l.column > 0 ∧ (text.drop (l.column - 1)).take 5 = "fault" ∧
    ∃ i ∈ List.range ts.size, ts[i]?.map (·.column) = some l.column ∧
      ts[i]?.map (·.text) = some "fault" ∧ ts[i+1]?.map (·.text) = some "(" ∧
      ts[i+2]?.map (·.text) = some ")"

instance : Decidable (CallsFault l text) := by unfold CallsFault; infer_instance

/-- One originating operation in a specific procedure. Both the declaration
    reader and the independently inspected physical source line identify an
    explicit fault. A label and a trailing comment are permitted. -/
def Written (texts : Source.Texts) (modules : List Source.Module) (original : Proc) (location : String) :=
  ∃ u ∈ modules, ∃ d ∈ u.declarations.toList, names u d original ∧
    ∃ l ∈ d.body.toList, explicit l.words ∧ location = address u l ∧
      ∃ text ∈ (textAt texts (fileOf u l) l.number).toList, explicit (Source.tokens text) ∨ CallsFault l text

instance : Decidable (Written texts modules original location) := by
  unfold Written names explicit
  infer_instance

/-- The runtime symbol maps to a concrete instance of this original.
    Its faulting PC is linked through a reached pair to a PC in the
    original instruction array, with a body entry at the reported line. -/
structure Origin (files : Source.Files) (input : Checked) (named : Selection.Names)
    (target : CheckedProc) (pc originalPC : Nat) where
  instance_ : ProcInstance
  selected : Selection.instanceOf named target.decl.name = some instance_
  original : CheckedProc
  definition : input.findProc? instance_.name = some original
  sourceName : target.decl.sourceName = original.decl.sourceName
  present : pc < target.decl.body.size
  instruction : original.code[originalPC]? = some .fault
  location : original.decl.body[originalPC]?.map (·.location) = some (siteAt target pc).location
  modules : List Source.Module
  captured : files.modules = .ok modules
  written : Written files.sourceTexts modules original.decl (siteAt target pc).location

private def checkOrigin (files : Source.Files) (modules : List Source.Module)
    (captured : files.modules = .ok modules) (input : Checked) (named : Selection.Names)
    (target : CheckedProc) (pc originalPC : Nat) : Result (Origin files input named target pc originalPC) := do
  let site := siteAt target pc
  match selected : Selection.instanceOf named target.decl.name with
  | none => throw s!"{site.location}: generated worker '{site.worker}' has no source instance"
  | some i =>
    match found : input.findProc? i.name with
    | none => throw s!"{site.location}: missing original definition '{i.name}'"
    | some original =>
      if back : target.decl.sourceName = original.decl.sourceName ∧ pc < target.decl.body.size ∧
          original.code[originalPC]? = some .fault ∧
          original.decl.body[originalPC]?.map (·.location) = some site.location then
        if written : Written files.sourceTexts modules original.decl site.location then
          return ⟨i,selected,original,found,back.1,back.2.1,back.2.2.1,back.2.2.2,modules,captured,written⟩
        else throw s!"{site.location}: expected a source fault in '{original.decl.sourceName}'"
      else throw s!"{site.location}: fault in '{site.worker}' differs from original PC {originalPC} of '{i.name}'"

variable {input graph : Checked} {named : Selection.Names} {root : String}
  {v : Selection.Validation (Selection.standalone input) input graph named root}

abbrev Origins (files : Source.Files) (v : Selection.Validation (Selection.standalone input) input graph named root) :=
  Claims graph v.meaning (fun target pc _ i => Nonempty (Origin files input named target pc i))
    (graph.procs.any Capabilities.usesSchedule)

/-- Tie each reachable explicit fault in this selection to its declaration
    in the captured module. Report the first unsupported provenance. -/
def inspectOrigins (files : Source.Files) (v : Selection.Validation (Selection.standalone input) input graph named root)
    (parsed : {modules // files.modules = .ok modules}) : Result (PLift (Origins files v)) :=
  let read := fun target pc (_ : CheckedProc) i => do
    let origin ← checkOrigin files parsed.val parsed.property input named target pc i
    return (⟨⟨origin⟩⟩ : PLift (Nonempty (Origin files input named target pc i)))
  inspect graph v.meaning read (graph.procs.any Capabilities.usesSchedule)

def checkOrigins (files : Source.Files) (v : Selection.Validation (Selection.standalone input) input graph named root) :
    Result (PLift (Origins files v)) :=
  Result.attach files.modules >>= inspectOrigins files v

/-- In a scheduled graph the check covers every fault PC. Find the
    matching point in the directional correspondence and its original
    instruction and physical source token. -/
theorem Origins.worker (sites : Origins files v) (scheduled : graph.procs.any Capabilities.usesSchedule)
    (member : graph.findProc? q.decl.name = some q) (instruction : q.code[pc]? = some .fault) :
    ∃ original j, v.meaning.findProc? q.decl.name = some original ∧ Alignment.Point graph v.meaning q original pc j ∧
      Nonempty (Origin files input named q pc (Alignment.head original j)) := by
  obtain ⟨a,j,found,point⟩ := sites.complete scheduled q member pc instruction
  exact ⟨a,j,found,point,sites.aligned _ _ _ _ _ member found point instruction⟩

/-- Original PC and physical line of the precise fault that stopped this
    execution. The original selected worker reaches it with the same active
    slots and after following the same chain of calls. -/
theorem Origins.explains (sites : Origins files v)
    (entry : graph.findProc? root = some proc) (original : v.meaning.findProc? root = some src)
    (fault : Fault graph proc policy oracle args m start f ks before after final) :
    ∃ g ls, Fault v.meaning src policy oracle args m start g ls before after final ∧
      workers (.next g ls before) = workers (.next f ks before) ∧ g.slots = f.slots ∧
      Nonempty (Origin files input named f.proc f.pc g.pc) := by
  have local_ : proc.decl.nativeLeaf = none := by
    simpa only [entry, Option.any_some, Option.isNone_iff_eq_none] using v.local_
  exact fault.transfer v.backward sites.aligned entry original local_

end ViveProofs.Diagnostics
