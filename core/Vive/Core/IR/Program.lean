-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build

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
  unwind : Array (List Nat) := #[]
  /-- Bit i records that slot i is occupied on entry to the block. -/
  occupied : Array Nat := #[]
  /-- Instructions that implicitly discard a value whose permission depends on type arguments. -/
  implicitForgets : List (Nat × Ty) := []
  deriving Repr, Inhabited
/-- The checked frame allocation, shared by executable semantics and native targets. -/
@[inline] def CheckedProc.code (p : CheckedProc) := p.graph.frame

def CheckedProc.ofCode (decl : Proc) (code : Array Instr) (unwind : Array (List Nat) := #[])
    (occupied : Array Nat := #[]) (calls : SSA.Signatures := {}) : CheckedProc :=
  ⟨decl, SSA.build decl code calls, unwind, occupied, []⟩

/-- A control-flow or operand edit creates a new graph with new SSA bindings.
    Certificates remain indexed by the exact checked procedure they describe. -/
def CheckedProc.withCode (p : CheckedProc) (code : Array Instr)
    (retained : String → List Nat := fun _ => []) : CheckedProc :=
  {p with graph := SSA.build p.decl code p.graph.calls retained}

structure Checked where
  records : List Record
  procs : List CheckedProc
  byteData : Array (Array UInt8) := #[]
  methods : MethodTable := []
  /-- Private resident workers issued by exclusive-slice lowering. -/
  residentEdits : List (String × ResidentCall) := []
  deriving Repr, Inhabited

/-- Find the first named declaration in source order. The concrete name projection
    specializes into the list walk. -/
@[inline] def findDecl? (decls : List α) (nameOf : α → String) (name : String) : Option α :=
  decls.findM? (m := Id) fun decl => nameOf decl == name

/-- Targets that do not execute ISA instructions take the unchanged refusal
    exit. Native optimization keeps the original opaque effect boundary. -/
def Checked.declineAssembly (p : Checked) : Checked :=
  {p with procs := p.procs.map fun proc =>
    match proc.decl.nativeLeaf with
    | some (.assembly _) =>
      let decl := {proc.decl with nativeLeaf := none}
      let live := decl.args.zipIdx.foldl (fun mask (s,i) => if s.live then mask ||| (1 <<< i) else mask) (0 : Nat)
      CheckedProc.ofCode decl #[.ret false] #[[]] #[live] proc.graph.calls
    | _ => proc}

/-- The first procedure with this name in declaration order. -/
def Checked.findProc? (p : Checked) (name : String) : Option CheckedProc :=
  findDecl? p.procs (·.decl.name) name

def Checked.procedure (p : Checked) (name : String) : Result CheckedProc :=
  (p.findProc? name).elim (.error s!"unknown procedure '{name}'") .ok

/-- Index repeated lookups while preserving declaration order for the first match. -/
def Checked.proceduresByName (p : Checked) : Std.HashMap String CheckedProc :=
  p.procs.foldr (fun q byName => byName.insert q.decl.name q) {}

@[simp] theorem Checked.findProc?_eq (p : Checked) (name : String) :
    p.findProc? name = p.procs.find? (·.decl.name == name) :=
  List.findM?_id _ _

def Checked.entry (p : Checked) (name : String) : Result CheckedProc :=
  (p.findProc? name).elim (.error (if name == "main" then "expected a main procedure" else s!"unknown procedure '{name}'")) pure

end Vive.Core
