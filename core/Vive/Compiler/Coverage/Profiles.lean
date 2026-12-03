-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Peeling
import Vive.Compiler.Rendered.Motion

/-! The report identifies the proof family which checked the
    correspondence between the two C optimization profiles. -/
namespace Vive.Compiler.Coverage

inductive Variant where
  | peeling | motion

def Variant.find? (check : C.Scalar.Profiles.Strategy → Bool) : Option Variant :=
  if check C.Scalar.Peeling.strategy then some .peeling
  else if check C.Scalar.Motion.Combined.strategy then some .motion
  else none

def Variant.workerClaims (v : Variant) (hosted : Bool) :=
  let family := match v with
    | .peeling => "ViveProofs.Renderer.Peeling."
    | .motion => "ViveProofs.Renderer.Motion."
  let service := if hosted then "hosted_" else "closed_"
  ["to_c","to_source","defined"].map (fun s => family ++ service ++ s)

def Variant.wrapperClaims : Variant → List String
  | .peeling => ["ViveProofs.Exports.Peeling.source_iff","ViveProofs.Exports.Peeling.returns"]
  | .motion => ["ViveProofs.Exports.Motion.source_iff","ViveProofs.Exports.Motion.returns"]

def Variant.frame : Variant → String
  | .peeling => "Worker cells have the types of the private automatic objects in its C definition"
  | .motion => "Worker storage is allocated from its C declarations, with each incoming word parameter initialized in range"

end Vive.Compiler.Coverage
