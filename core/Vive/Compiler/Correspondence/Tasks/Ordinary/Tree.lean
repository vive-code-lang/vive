-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Ordinary.Inputs

namespace Vive.Compiler.Correspondence.Tasks.Ordinary
open Core Reference

open Prefix (Homes)
open Reply (Buffer Monitor)
open Interleaving (Body plainCut)

structure Gate (p : Checked) (q : CheckedProc) (pc : Nat) where
  site : Parallel.Site
  found : Parallel.site q pc = .ok site
  fallible : q.decl.body[pc]!.totalFork = false
  left : Body p site.left.name
  right : Body p site.right.name
  cut : Capabilities.forkCut q site left.proc.decl right.proc.decl = plainCut

def readGate (p : Checked) (q : CheckedProc) (pc : Nat) : Result (Gate p q pc) :=
  match found : Parallel.site q pc with
  | .error why => .error why
  | .ok site => do
    let left ← Partition.ordinary p site.left.name
    let right ← Partition.ordinary p site.right.name
    if h : q.decl.body[pc]!.totalFork = false ∧ Capabilities.forkCut q site left.proc.decl right.proc.decl = plainCut then
      return ⟨site,found,h.1,left,right,h.2⟩
    throw "expected a fallible pair without local grants"

structure Fork (p : Checked) (q : CheckedProc) (pc : Nat) (row : Homes) (job : Worker) extends Gate p q pc where
  worker : Matches job right.proc (capture row site.right)

def readFork (p : Checked) (q : CheckedProc) (pc : Nat) (row : Homes) (job : Worker) :
    Result (Fork p q pc row job) := do
  let gate ← readGate p q pc
  if h : Matches job gate.right.proc (capture row gate.site.right) then return ⟨gate,h⟩
  throw s!"capture or signature differs for '{job.name}'"

/-- Each generated left helper implements the remaining lexical
    launches. The right arm always starts the next authored child. -/
inductive Tree (p : Checked) : CheckedProc → Homes → List Worker → Option Worker → Buffer → Type where
  | idle (ret : q.code[0]? = some (.ret true)) : Tree p q row [] none .empty
  | foreground (who : Matches job q row) : Tree p q row [] (some job) job.signature.buffer
  | node (size : row.size = q.decl.args.length) (f : Fork p q 0 (enter q row) job)
      (next : Tree p f.left.proc (capture (enter q row) f.site.left) jobs fore prev)
      (outputs : Monitor q 0 f.site (prev.layout job.signature) ((prev.layout job.signature).ports row.size)) :
    Tree p q row (job::jobs) fore ((prev.layout job.signature).buffer row.size)

def readTree [DecidableEq Instr] (p : Checked) (q : CheckedProc) (row : Homes) (jobs : List Worker) (fore : Option Worker) :
    Result ((buf : Buffer) × Tree p q row jobs fore buf) :=
  match jobs,fore with
  | [],none => if h : q.code[0]? = some (.ret true) then .ok ⟨_,.idle h⟩ else .error "expected an idle return"
  | [],some j => if h : Matches j q row then .ok ⟨_,.foreground h⟩ else .error s!"capture or signature differs for '{j.name}'"
  | j::js,f => do
    if count : row.size = q.decl.args.length then
      let fork ← readFork p q 0 (enter q row) j
      let ⟨buf,next⟩ ← readTree p fork.left.proc (capture (enter q row) fork.site.left) js f
      let out ← Reply.monitor fork.found fork.fallible (buf.layout j.signature) ((buf.layout j.signature).ports row.size)
      return ⟨_,.node count fork next out⟩
    throw "incorrect generated helper arity"

end Vive.Compiler.Correspondence.Tasks.Ordinary
