-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Inference
import Vive.Surface.Elaboration
import Vive.Surface.Declarations

open Vive.Surface

private def check (text : String) : Except String CheckedModule := do
  let m ← parseModule "inference.vive" text
  Elaboration.check "inference.vive" m

private def domainPair := "module values;
pub domain A = 0..15;
pub domain B = 0..15;
pub test(a:A) -> A {
  u := 1;
  v := 2;
  l := A(u);
  r := B(v);
  return "

/-- A late equality merges two unanchored operands. A genuine anchor wins
    over both conversion hints. Otherwise two different hints conflict even
    when their nominal ranges are identical. -/
private def lateMerge : Bool := Id.run do
  let .ok ok := check (domainPair ++ "a + (u + v); }") | return false
  let h := ok.functions[0]!
  if h.bindings[(5,3)]? != some (.named "A") || h.bindings[(6,3)]? != some (.named "A") then
    return false
  let .error fail := check (domainPair ++ "A(u + v); }") | return false
  return (fail.splitOn "ambiguous conversion operand").length > 1

#guard lateMerge

/- One declared numeric domain still does not anchor a comparison. -/
#guard !(check "module values; domain N=0..9; pub f()->Bool { return 1 < 2; }").isOk
#guard (check "module values; domain N=0..9; pub f()->Bool { return N(1) < 2; }").isOk
