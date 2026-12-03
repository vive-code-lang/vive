-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tables.Reader
import Vive.Compiler.Correspondence.Sources
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Native.Prepare
import ViveProofs.Tables.Worker
import ViveProofs.CoreSyntax.Physical.Tables.Image

/-! # Literal tables

    Select a root and find a table worker in its graph. The certificate
    identifies the lexical declaration in the captured file closure and
    the actual checked instructions used by Reference. The declaration
    denotes the concatenation of its decoded lines. This includes
    generated offset tables from declarations with named rows.

    `Capture.lexical` traces this value to the numeric literals, decoded
    byte sequences and big-endian words in the retained rows.
    `Capture.rows_exec_iff` gives the complete reference result from those
    sequences for every index and instruction budget.

    `Capture.exec_iff` characterizes every word index, instruction fuel,
    return frame and final memory. A lookup takes two instructions.
    A hit replaces its single word argument with the selected element,
    and a miss returns refusal with the original index. To use this
    result inside an ordered caller history, apply `entry.checked.called`
    with `entry.found`.

    `Capture.emit` prepares the graph as in `vive coverage` and reads
    the complete table worker from the rendered translation unit.
    `Emission.lookup` proves its result in the scalar C model for
    each key, including the word in the parameter object on refusal. -/

namespace ViveProofs.Tables
open Vive.Core Reference Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Tables

structure Capture (files : Vive.Source.Files) (root name : String) where
  input : Checked
  loaded : Vive.Compiler.fromFiles files = .ok input
  graph : Checked
  named : Selection.Names
  selected : input.prepareRoots root = .ok (graph,named)
  entry : Entry (fileTables files input) graph named name

def certify (files : Vive.Source.Files) (root : String) (name : String := root) :
    Result (Capture files root name) := do
  match loaded : Vive.Compiler.fromFiles files with
  | .error why => throw why
  | .ok input =>
    match selected : input.prepareRoots root with
    | .error why => throw why
    | .ok (graph,named) =>
      return ⟨input,loaded,graph,named,selected,
        ← Vive.Compiler.Correspondence.Tables.certify (fileTables files input) graph named name⟩

theorem Capture.retained (t : Capture files root name) :
    Retained (Definitions.index t.input) files.modules t.entry.source.symbol t.entry.source.raw :=
  t.entry.source.source

theorem Capture.exec_iff (t : Capture files root name) :
    Machine.exec t.graph policy fuel (Machine.frame t.entry.proc (argument i)) [] m = .ok (result,final) ↔
      2 ≤ fuel ∧ (value t.entry.source.raw i).map (outcome i) = .ok result ∧ final = m :=
  t.entry.checked.exec_iff

theorem Capture.lexical (t : Capture files root name) :
    ∃ rows, CoreSyntax.Physical.Tables.Image t.entry.source.raw t.entry.checked.lookup.table.width rows ∧
      ∀ i : UInt64, value t.entry.source.raw i = .ok rows.flatten[i.toNat]? := by
  obtain ⟨rows,src,eq⟩ := CoreSyntax.Physical.Tables.image_iff.mp t.entry.checked.table
  exact ⟨rows,src,fun i => by rw [t.entry.checked.read,eq]; simp⟩

theorem Capture.rows_exec_iff (t : Capture files root name) :
    ∃ rows, CoreSyntax.Physical.Tables.Image t.entry.source.raw t.entry.checked.lookup.table.width rows ∧
      ∀ policy fuel (i : UInt64) m result final,
        Machine.exec t.graph policy fuel (Machine.frame t.entry.proc (argument i)) [] m = .ok (result,final) ↔
          2 ≤ fuel ∧ outcome i rows.flatten[i.toNat]? = result ∧ final = m := by
  obtain ⟨rows,src,read⟩ := t.lexical
  refine ⟨rows,src,?_⟩
  intro policy fuel i mem result final
  rw [t.exec_iff,read]
  simp [Except.map]

structure Emission (t : Capture files root name) where
  lowering : Native.Lowering
  generated : Native.Lowering.prepare t.graph root "" false (admittedByteLoans := true) = .ok lowering
  worker : Native.ScalarC.Verified t.graph lowering name

def Capture.emit (t : Capture files root name) : Result (Emission t) := do
  match generated : Native.Lowering.prepare t.graph root "" false (admittedByteLoans := true) with
  | .error why => throw why
  | .ok lowering => return ⟨lowering,generated,← Native.ScalarC.verify t.graph lowering name⟩

theorem Emission.lookup {t : Capture files root name} (product : Emission t) (key : UInt64) (extra : Nat := 0) :
    Reads product.worker t.entry.source.raw key extra := by
  have same := Option.some.inj (t.entry.found.symm.trans product.worker.image.selected)
  exact rendered product.worker (same ▸ t.entry.checked) key extra

end ViveProofs.Tables
