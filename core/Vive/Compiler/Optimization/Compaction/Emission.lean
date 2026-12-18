-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Entries
import Vive.C.Statement.Render
import Vive.Compiler.Optimization.Compaction.Source
import Vive.C.Compaction.Parser
import Vive.Core.Native.Instructions
import Vive.Core.Native.WorkerSelection

/-! Compare each parsed C instruction with the slot roles, element type
and branch decisions of the corresponding physical worker. -/
namespace Vive.Compiler.Optimization.Compaction
open Core Core.Native C.Compaction
open C.Scalar (Expr)

def Request.skips (q : Request) (w : Optimizer.Procedure) (pc : Nat) : Bool :=
  match q.kind with
  | .start _ => !q.op.canTakeFailure
  | .next => w.cursors.admits pc q.cursor
  | .keep => w.vacancies.admits pc q.cursor
  | .stop => CursorClose.admits w.proc pc q.cursor
  | _ => false

def Kind.move (arg : Arg → Option Expr) (ty : String) (copy skip : Bool) : Kind → Option Move
  | .start x => (arg x).map .start
  | .stop => some (.stop skip)
  | .next => some (.next ty copy)
  | .nextBack => some (.nextBack ty copy)
  | .keep => some (.keep ty copy)
  | .last => some (.last ty)

def position (e : Emitter) : Arg → Option Expr
  | .lit w => some (.literal .u64 w.toNat)
  | .reg i => do
    let p ← C.Scalar.Parser.parsePlace (e.place i)
    let x := Expr.load (.outer p)
    return if e.lowWords.contains i then .cast .u64 x else x

structure Site where
  request : Request
  yes : Nat
  no : Nat
  deriving DecidableEq

namespace Site

def ofInstr : Instr → Option Site
  | .step op yes no => (Request.ofOp op).map (⟨·,yes,no⟩)
  | _ => none

def expected (site : Site) (e : Emitter) (pc : Nat) : Option Block := do
  let q := site.request
  let skip := q.skips e.toProcedure pc
  let slot ← e.proc.decl.slots[q.cursor]?
  let .compact t := if q.kind matches .last then slot.ty.referent else slot.ty | none
  let move ← q.kind.move (position e) (e.layout.ctype t) (e.layout.hostBinding t).isSome skip
  let cursor ← C.Scalar.Parser.parsePlace (e.storagePlace q.cursor slot.ty)
  let item ← C.Scalar.Parser.parsePlace (e.place q.item)
  return ⟨⟨move,cursor,item⟩,C.label site.yes,if skip then none else some (C.label site.no)⟩

def statement (site : Site) (e : Emitter) (pc : Nat) : Option C.Statement :=
  (Instructions.emitOp e [] pc site.request.op site.yes site.no .ordinary).toOption

def parsed (site : Site) (e : Emitter) (pc : Nat) : Option Block := do
  let stmt ← site.statement e pc
  C.Compaction.read (C.Statement.renderLines [stmt])

def valid (site : Site) (e : Emitter) (pc : Nat) :=
  (site.expected e pc).any fun b => decide (site.parsed e pc = some b)

def agreed (e : Emitter) (row : Nat × Site) :=
  row.2.valid e row.1 && row.2.valid (variantFrame .checked e) row.1

end Site

def sites (p : CheckedProc) : List (Nat × Site) :=
  Analysis.Indexed.entries p.code Site.ofInstr

structure Issue where
  worker : String
  pc : Nat

def occurrences (l : Lowering) :=
  l.workerFrames.flatMap fun f => (sites f.proc).map (f,·)

def verify (l : Lowering) : Except Issue Nat :=
  let rows := occurrences l
  match rows.find? fun (f,row) => !Site.agreed (l.emitter f) row with
  | some (f,pc,_) => .error ⟨f.proc.decl.name,pc⟩
  | none => .ok rows.length

end Vive.Compiler.Optimization.Compaction
