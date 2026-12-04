-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Adapter.Layout

/-! The Surface result tag determines the raw Core exit. A
    projection chooses its payload slots and omits consumed
    inputs before checking the raw selected procedure. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
def scalar (n : Nat) (value := false) (moves : List Nat := []) : Layout :=
  let vars := List.range n
  let extra := if value then [Layout.Place.vacant] else []
  { input := vars.map .input ++ extra
    status := .tag (.output n) 0
    success := (vars.map fun i => if moves.contains i then .vacant else .output i) ++
      (if value then [.output (n+1)] else [])
    refusal := vars.map .output ++ extra }

def packed (slots : List (Option Nat)) (answer : Nat) : Layout where
  input := slots.map fun i => i.elim .vacant .input
  status := .tag ((Layout.Place.output answer).field 0) 0
  success := slots.map fun i => i.elim ((Layout.Place.output answer).field 1) .output
  refusal := slots.map fun i => i.elim .vacant .output

def borrow (n : Nat) : Layout :=
  {scalar n true with success := (List.range n).map .output ++ [(Layout.Place.output (n+1)).loan]}

def fromFamily [DecidableEq W] [DecidableEq V] (text : Meaning) (layout : Layout)
    (spec : I → Call) (cfg : (p : Checked) → Family spec K W V p) : Rule :=
  ⟨text,I,.counted,layout.spec spec,fun p proc => (cfg p).project? layout proc⟩

def project [DecidableEq W] [DecidableEq V] (text : Meaning) (layout : Layout)
    (spec : I → Call) (cfg : (p : Checked) → Cases spec K W V p) : Rule :=
  ⟨text,I,.counted,layout.spec spec,fun p proc => (cfg p).project? layout proc⟩
end Catalog

end ViveProofs.Libraries.Authored
