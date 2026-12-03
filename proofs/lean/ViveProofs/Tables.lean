-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tables.Reader
import Vive.Compiler.Correspondence.Sources
import Vive.Compiler.Load
import Vive.Core.KeyLower

/-! # Literal tables

    Select a root and find a table worker in its graph. The certificate
    identifies the lexical declaration in the captured file closure and
    the actual checked instructions used by Reference. The declaration
    denotes the concatenation of its decoded lines. This includes
    generated offset tables from declarations with named rows.

    `Capture.exec_iff` characterizes every word index, instruction fuel,
    return frame and final memory. A lookup takes two instructions.
    A hit replaces its single word argument with the selected element,
    and a miss returns refusal with the original index. To use this
    result inside an ordered caller history, apply `entry.checked.called`
    with `entry.found`. -/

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

end ViveProofs.Tables
