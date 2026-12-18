-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Analysis.Associations
import Vive.Core.SSA.IR
import Vive.Core.IR.Cleanup

namespace Vive.Core

def Proc.withoutRefusal (d : Proc) (code : Array Instr) : Bool :=
  match d.nativeLeaf with
  | some (.linked call) => call.withoutRefusal
  | _ => !code.isEmpty && !code.any (fun i => i matches .ret false)

structure CheckedProc where
  decl : Proc
  graph : SSA.Graph
  /-- Live owning slots before each instruction; an exceptional call releases
      only the caller's unpassed slots because its callee owns the rest. -/
  cleanup : Cleanup := .explicit #[]
  /-- Bit i records that slot i is occupied on entry to the block. -/
  occupancy : Array Occupancy := #[]
  /-- Instructions that implicitly discard a value whose permission depends on type arguments. -/
  implicitForgets : List (Nat × Ty) := []
  /-- The admitted call edge for a foreign driver. Its source declaration
      keeps the authored callback even when an instance selects an override. -/
  selectedCallback? : Option (String × List Ty) := none
  deriving Repr, Inhabited
@[inline] def CheckedProc.unwindAt? (p : CheckedProc) := p.cleanup.at?
@[inline] def CheckedProc.unwindAt (p : CheckedProc) (pc : Nat) := (p.unwindAt? pc).getD []
def CheckedProc.unwind (p : CheckedProc) := p.cleanup.rows

def CheckedProc.priorityGroupsAt (p : CheckedProc) (pc : Nat) : List (List Nat) :=
  (p.decl.body[pc]?.map Line.priorities).getD []

def CheckedProc.prioritiesAt (p : CheckedProc) (pc : Nat) : List Nat :=
  (p.priorityGroupsAt pc).flatten

/-- Explicit masks are a package wire format and an inspection product. -/
def CheckedProc.occupied (p : CheckedProc) := p.occupancy.map Occupancy.mask

@[inline] def CheckedProc.occupiedAt (p : CheckedProc) (pc i : Nat) : Bool :=
  p.occupancy[pc]?.any (·.contains i)

/-- The checked frame allocation, shared by executable semantics and native targets. -/
@[inline] def CheckedProc.code (p : CheckedProc) := p.graph.frame

/-- Find the next instruction, declining cycles of unconditional jumps. -/
def CheckedProc.followJumps? (p : CheckedProc) (pc : Nat) : Option Nat := Id.run do
  let mut next := pc
  for _ in [:p.code.size] do
    if let .jump i := p.code[next]! then next := i else return some next
  return none

structure Checked where
  records : List Record
  procs : List CheckedProc
  byteData : Array (Array UInt8) := #[]
  methods : MethodTable := []
  /-- Private resident workers issued by exclusive-slice lowering. -/
  residentEdits : List (String × ResidentCall) := []
  /-- Additional independent entries of one native translation unit. -/
  coEntries : List String := []
  deriving Repr, Inhabited

def Checked.findRecord? (p : Checked) (name : String) :=
  findDecl? p.records Record.name name

@[simp] theorem Checked.findRecord?_eq (p : Checked) (name : String) :
    p.findRecord? name = p.records.find? (·.name == name) :=
  findDecl?_eq _ _ _

/-- The first procedure with this name in declaration order. -/
def Checked.findProc? (p : Checked) (name : String) : Option CheckedProc :=
  findDecl? p.procs (·.decl.name) name

def Checked.procedure (p : Checked) (name : String) : Result CheckedProc :=
  (p.findProc? name).elim (.error s!"unknown procedure '{name}'") .ok

@[simp] theorem Checked.findProc?_eq (p : Checked) (name : String) :
    p.findProc? name = p.procs.find? (·.decl.name == name) :=
  List.findM?_id _ _

/-- Project the first body with each name into a shared lookup table. -/
@[inline] def Checked.indexByName (p : Checked) (value : CheckedProc → α) : Std.HashMap String α :=
  Analysis.Associations.indexBy (·.decl.name) value p.procs

theorem Checked.indexByName_eq (p : Checked) (value : CheckedProc → α) (name : String) :
    (p.indexByName value)[name]? = (p.findProc? name).map value := by
  simp [Checked.indexByName,Analysis.Associations.lookup_indexBy]

def Checked.proceduresByName (p : Checked) : Std.HashMap String CheckedProc :=
  p.indexByName id

theorem Checked.proceduresByName_eq (p : Checked) (name : String) : p.proceduresByName[name]? = p.findProc? name := by
  simp [Checked.proceduresByName,Checked.indexByName_eq]

def Checked.entry (p : Checked) (name : String) : Result CheckedProc :=
  (p.findProc? name).elim (.error (if name == "main" then "expected a main procedure" else s!"unknown procedure '{name}'")) pure

end Vive.Core
