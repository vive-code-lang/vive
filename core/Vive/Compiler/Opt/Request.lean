-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonInput
import Vive.Compiler.Opt.ProbeCase
import Vive.Core.Optimize.Loops.Select
import Vive.Core.Optimize.Options

namespace Vive.Compiler.Opt
open Core Lean

structure Request extends ProbeInput where
  root : String
  worker : Option String := none
  stage : String := "bounds"
  site : Option String := none
  options : Optimizer.Options := {}
  output : Option System.FilePath := none
  saveC : Option System.FilePath := none
  saveCase : Option System.FilePath := none
  json : Bool := false
  emit : String := "ssa"
  replacement : Option String := none
  oracle : Option String := none
  policy : Loops.PolicyFile := {}
  runtime : Option String := none
  nativeFlags : List String := []
  trusted : List String := []
  predicate : String := "kept"

def stages := ["input","borrows","constants","accesses","calls","bounds","guards","frontier","loops","c"]

def parse (r : Request) : List String → Result Request
  | [] => pure r
  | "--proc" :: w :: rest => parse {r with worker := some w} rest
  | "--through" :: s :: rest => do
    unless stages.contains s do throw s!"unknown stage '{s}'"
    parse {r with stage := s} rest
  | "--without" :: p :: rest => do
    parse {r with options := ← r.options.disable p, disabled := r.disabled.insert p} rest
  | "--expect" :: s :: rest => do
    parse {r with expected := ← fromJson? (← JsonInput.parse s)} rest
  | "--use-module" :: src :: impl :: rest =>
    parse {r with nativeFlags := r.nativeFlags ++ ["--use-module",src,impl]} rest
  | flag@"--trust-asm-module" :: path :: rest | flag@"--trust-region-module" :: path :: rest
  | flag@"--trust-foreign-module" :: path :: rest =>
    parse {r with nativeFlags := r.nativeFlags ++ [flag,path]} rest
  | "--runtime" :: path :: rest => parse {r with runtime := some path} rest
  | "--replace" :: op :: rest => parse {r with replacement := some op} rest
  | "--oracle" :: exe :: rest => parse {r with oracle := some exe} rest
  | "--at" :: a :: rest => parse {r with site := some a} rest
  | "--save-c" :: p :: rest => parse {r with saveC := some p} rest
  | "--save-case" :: p :: rest => parse {r with saveCase := some p} rest
  | "--out" :: p :: rest => parse {r with output := some p} rest
  | "--emit" :: e :: rest => do
    unless ["ssa","c","bounds","reference"].contains e do throw "expected --emit ssa, bounds, c or reference"
    parse {r with emit := e} rest
  | "--keep" :: p :: rest => do
    unless ["proved","kept","mismatch"].contains p do throw "expected --keep proved, kept or mismatch"
    parse {r with predicate := p} rest
  | "--json" :: rest => parse {r with json := true} rest
  | "--" :: args => pure {r with inputs := args}
  | other => throw s!"unexpected option {other.head!}"

end Vive.Compiler.Opt
