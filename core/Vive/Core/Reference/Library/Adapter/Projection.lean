-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Contract
import Vive.Core.Reference.Library.Adapter.Layout

/-! Project modeled outcome tags and payloads onto the caller's exit
    and slots before checking the selected procedure. -/
namespace Vive.Core.Reference.Library.Adapter.Raw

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
    (spec : I → Call) (cfg : (p : Checked) → Family spec K W V p) : Contract :=
  ⟨text,I,layout.spec spec,fun p proc => (cfg p).project? layout proc⟩

def project [DecidableEq W] [DecidableEq V] (text : Meaning) (layout : Layout)
    (spec : I → Call) (cfg : (p : Checked) → Cases spec K W V p) : Contract :=
  ⟨text,I,layout.spec spec,fun p proc => (cfg p).project? layout proc⟩

end Vive.Core.Reference.Library.Adapter.Raw
