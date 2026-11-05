-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.Rust

/-- The safe backend can express closed products and alternatives of scalar
    values directly. Source custody is checked before this runtime layout. -/
structure Values where
  types : List Ty := []
  records : List Record := []
  deriving Inhabited

private partial def collect (rs : List Record) (seen : List Ty) (t : Ty) : Result (List Ty) := do
  let .named name args := t | return seen
  if seen.contains t then return seen
  let some r := rs.find? (·.name == name) | throw s!"unknown type '{name}'"
  if r.anchor.isSome || r.pairedFields.isSome then throw "borrowed Rust export cannot store a scoped position"
  if r.isHostOwned || r.isHostView then
    throw "borrowed Rust export needs scalar value fields"
  let mut built := seen
  for f in r.fieldsAt args do
    match f.ty with
    | .word | .boolean => pure ()
    | .named .. => built ← collect rs built f.ty
    | _ => throw "borrowed Rust export needs scalar value fields"
  return built ++ [t]

def Values.ofProgram (p : Checked) : Result Values := do
  let types ← p.procs.foldlM (init := []) fun previous q =>
    q.decl.slots.foldlM (fun seen s => collect p.records seen s.ty) previous
  return ⟨types,p.records⟩

def Values.name (v : Values) (t : Ty) := s!"ViveValue{v.types.idxOf t}"

private def Values.member (v : Values) : Ty → String
  | .word => "u64"
  | .boolean => "bool"
  | t => v.name t

def Values.declarations (v : Values) : List String := v.types.map fun t => Id.run do
  let .named n args := t | unreachable!
  let r := (v.records.find? (·.name == n)).get!
  let name := v.name t
  if r.cases.isEmpty then
    let fs := (r.fieldsAt args).zipIdx.map fun (f,i) => s!"f{i}: {v.member f.ty}"
    return "#[derive(Clone,Copy,Default)]\nstruct " ++ name ++ " { " ++ String.intercalate ", " fs ++ " }"
  let arms := r.cases.zipIdx.map fun (_,i) =>
    let ts := (r.caseFields args i).map fun (f,_) => v.member f.ty
    s!"C{i}(" ++ String.intercalate ", " ts ++ ")"
  let zeroes := (r.caseFields args 0).map fun _ => "Default::default()"
  return "#[derive(Clone,Copy)]\nenum " ++ name ++ " { " ++ String.intercalate ", " arms ++ " }\n" ++
    "impl Default for " ++ name ++ " { fn default() -> Self { Self::C0(" ++ String.intercalate ", " zeroes ++ ") } }"

end Vive.Core.Rust
