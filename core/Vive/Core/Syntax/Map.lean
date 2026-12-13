-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Source.Signature.Modes
import Vive.SourceSlots.Names

/-! The source contract and the checked loop use the same concrete layouts. -/
namespace Vive.Core.Syntax

structure MapHeader where
  name : String
  src : String
  dst : String
  mapper : String
  capture : Option MapCapture
  reverseInput : Bool
  spawn? : Option Bool

def MapHeader.readCapture : List String → Result (Option MapCapture)
  | [] => pure none
  | ["with", "word"] => pure (some .word)
  | ["with", "bytes"] => pure (some .bytes)
  | _ => throw "expected map option 'with word' or 'with bytes'"

def MapHeader.parse (args : List String) : Result MapHeader := do
  let message := "expected 'map name [reverse] input-layout output-layout procedure' or 'map name inplace layout procedure'"
  let name :: layouts := args | throw message
  let reverseInput := layouts.head? == some "reverse"
  let src :: dst :: mapper :: opts := (if reverseInput then layouts.drop 1 else layouts) | throw message
  let (spawn?,opts) := Source.splitSpawn opts
  let capture ← readCapture opts
  let name ← SourceSlots.declaration name
  unless SourceSlots.symbol mapper || (mapper.splitOn ".").all (Identifier.valid · true) do throw s!"invalid map procedure '{mapper}'"
  return {name, src, dst, mapper, capture, reverseInput, spawn?}

def MapHeader.spec (h : MapHeader) (isPrivate : Bool) : Result MapSpec := do
  let dst ← ByteLayout.parse h.dst
  let inplace := h.src == "inplace"
  let input ← if inplace then pure dst else ByteLayout.parse h.src
  return {input, separateOutput := if inplace then none else some dst,
          mapper := h.mapper, capture := h.capture, reverseInput := h.reverseInput,
          spawn? := Source.spawnPermission isPrivate h.spawn?}

end Vive.Core.Syntax
