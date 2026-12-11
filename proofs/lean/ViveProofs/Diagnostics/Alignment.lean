-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Whole
import ViveProofs.Diagnostics.Scan

/-! Refine the existing translation validator with source locations at
    faulting instructions. Walk the same reachable PC pairs that the
    validator uses, including any jumps inserted by specialization. -/
namespace ViveProofs.Diagnostics
open Vive.Core Reference Reference.Machine Vive.Compiler.Correspondence Vive.Analysis.Reachable

private def compareSites : Inspect SameSite := fun a i b j => do
  if agrees : (siteAt a i).procedure = (siteAt b j).procedure ∧ (siteAt a i).location = (siteAt b j).location then return ⟨agrees⟩
  else throw s!"{a.decl.name}: {(siteAt a i).message} becomes {(siteAt b j).message}"

def locate (p q : Checked) : Result (PLift (Located p q)) :=
  inspectFaults p q compareSites

variable {v : Selection.Validation src linked graph named root}

/-- A translation has the same diagnostic for each corresponding
    reachable fault, in either direction. -/
structure Certificate (t : Whole.Certificate catalog v) : Prop where
  forward : Located t.meaning graph
  backward : Located graph t.meaning

def check (t : Whole.Certificate catalog v) : Result (PLift (Certificate t)) := do
  let left ← locate t.meaning graph
  let right ← locate graph t.meaning
  return ⟨⟨left.down,right.down⟩⟩

/-- The expanded source and selected graph have identical possible
    serial stops, including the complete fault message. The two
    executions also end with the same memory and provider state. -/
theorem Certificate.execution_iff {t : Whole.Certificate catalog v} (cert : Certificate t)
    (left : t.meaning.findProc? root = some a) (right : graph.findProc? root = some b) :
    Provider.Execution t.meaning policy oracle (frame a args) [] m start stop n final ↔
      Provider.Execution graph policy oracle (frame b args) [] m start stop n final := by
  have local_ : b.decl.nativeLeaf = none := by
    simpa only [right,Option.any_some,Option.isNone_iff_eq_none] using v.local_
  have body : Alignment.Body t.meaning graph t.forward.names a b := by
    simpa [Alignment.Covered,-Checked.findProc?_eq,left,right] using t.forward.lookup root t.forward.rootMem
  exact ⟨cert.forward.execution t.forward left right (body.header.2.1.trans local_),
    cert.backward.execution t.backward right left local_⟩

end ViveProofs.Diagnostics
