-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Opt.ProbeCase
import Vive.Core.KeyLower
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
    parse {r with expected := ← fromJson? (← Json.parse s)} rest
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

def matchesSource (p : CheckedProc) (sel : String) (pc : Nat) :=
  (p.decl.body[pc]?).any fun line => line.location == sel || ((String.intercalate " " line.words).splitOn sel).length > 1

/-- Decimal selectors address the current graph directly. Other selectors
    match source locations or instruction fragments in graph order. -/
def selectSites (size : Nat) (sel : String) (bySource : Nat → Bool) : List Nat :=
  if let some pc := sel.toNat? then if pc < size then [pc] else []
  else (List.range size).filter bySource

def concreteWorker (source : Checked) (r : Request) : Result (Checked × String × List (String × String)) := do
  let (graph,names) ← source.reachableNamed r.root
  let name := r.worker.getD r.root
  let resolved ← if (graph.findProc? name).isSome then pure name else
    match names.filter (fun (i,_) => i.spelling == name || i.name == name) with
    | [(_,symbol)] => pure symbol
    | [] => pure name
    | hits => throw ("ambiguous instance: " ++ String.intercalate ", " (hits.map fun (i,_) => i.spelling))
  return (graph,resolved,names.map fun (i,n) => (i.spelling,n))

end Vive.Compiler.Opt
