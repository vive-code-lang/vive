-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build

namespace Vive.Core

def Proc.withoutRefusal (d : Proc) (code : Array Instr) : Bool :=
  match d.nativeLeaf with
  | some (.linked call) => call.withoutRefusal
  | _ => !code.isEmpty && !code.any (fun i => i matches .ret false)

/-- One small frame fits in a word. Larger frames share their unchanged
    machine-word chunks across control-flow edges and point queries. -/
inductive Occupancy where
  | narrow (bits : Nat)
  | wide (words : Std.TreeMap Nat UInt64)
  deriving Inhabited

def Occupancy.contains : Occupancy → Nat → Bool
  | .narrow bits, i => bits.testBit i
  | .wide words, i => ((words.getD (i/64) 0) &&& (1 <<< (i%64).toUInt64)) != 0

def Occupancy.set (slots : Occupancy) (i : Nat) (present : Bool) : Occupancy :=
  if slots.contains i == present then slots else match slots with
    | .narrow bits => .narrow (bits ^^^ (1 <<< i))
    | .wide words =>
      let atWord := i/64
      let bits := words.getD atWord 0 ^^^ (1 <<< (i%64).toUInt64)
      .wide (if bits == 0 then words.erase atWord else words.insert atWord bits)

def Occupancy.mask : Occupancy → Nat
  | .narrow n => n
  | .wide words => words.foldl (fun n i w => n ||| (w.toNat <<< (64*i))) 0

instance : Repr Occupancy := ⟨fun occ n => reprPrec occ.mask n⟩

/-- The declaration fixes destructor order once. Each instruction supplies
    the state of the owning homes in that order, including open partitions. -/
inductive Cleanup where
  | masks (order : List Nat) (rows : Array Occupancy)
  | explicit (rows : Array (List Nat))
  deriving Inhabited, Repr

def Cleanup.at? : Cleanup → Nat → Option (List Nat)
  | .explicit rows,pc => rows[pc]?
  | .masks order rows,pc => rows[pc]?.map fun bits => order.filter bits.contains

def Cleanup.rows : Cleanup → Array (List Nat)
  | .explicit rows => rows
  | .masks order bits => bits.map fun row => order.filter row.contains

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
  /-- Package admission proved every explicit fault unreachable under the callable's input contract. -/
  excludesExplicitFault : Bool := false
  deriving Repr, Inhabited
@[inline] def CheckedProc.unwindAt? (p : CheckedProc) := p.cleanup.at?
@[inline] def CheckedProc.unwindAt (p : CheckedProc) (pc : Nat) := (p.unwindAt? pc).getD []
def CheckedProc.unwind (p : CheckedProc) := p.cleanup.rows

/-- Explicit masks are a package wire format and an inspection product. -/
def CheckedProc.occupied (p : CheckedProc) := p.occupancy.map Occupancy.mask

@[inline] def CheckedProc.occupiedAt (p : CheckedProc) (pc i : Nat) : Bool :=
  p.occupancy[pc]?.any (·.contains i)

/-- The checked frame allocation, shared by executable semantics and native targets. -/
@[inline] def CheckedProc.code (p : CheckedProc) := p.graph.frame

def CheckedProc.ofFrame (decl : Proc) (code : Array Instr) (cleanup : Cleanup)
    (occupancy : Array Occupancy := #[]) (calls : SSA.Signatures := {}) : CheckedProc :=
  ⟨decl, SSA.build decl code calls, cleanup, occupancy, [], false⟩

def CheckedProc.ofCode (decl : Proc) (code : Array Instr) (unwind : Array (List Nat) := #[])
    (occupied : Array Nat := #[]) (calls : SSA.Signatures := {}) : CheckedProc :=
  .ofFrame decl code (.explicit unwind) (occupied.map Occupancy.narrow) calls

/-- A control-flow or operand edit creates a new graph with new SSA bindings.
    Certificates remain indexed by the exact checked procedure they describe. -/
def CheckedProc.withCode (p : CheckedProc) (code : Array Instr)
    (retained : String → List Nat := fun _ => []) : CheckedProc :=
  {p with graph := SSA.build p.decl code p.graph.calls retained, excludesExplicitFault := false}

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
