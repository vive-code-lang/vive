-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Host.Optimization
import Vive.Compiler.Rendered.Views.Profile

/-! Check both optimization profiles of the same issued host export. -/
namespace Vive.Compiler.Rendered.Host.Profile
open Core
open Rendered.Views.Profile (output)

structure Side (input : Checked) (name : String) (req : Request) (original : Result C.Export) (fast : Bool) where
  artifact : Artifact input name req (output (some fast) original)
  certificate : Certificate artifact

def side (input : Checked) (name : String) (req : Request) (original : Result C.Export) (fast : Bool) :
    Result (Side input name req original fast) := do
  let a ← readArtifact input name req (output (some fast) original)
  return ⟨a,← verify a⟩

structure Both (input : Checked) (name : String) (req : Request) (original : Result C.Export) where
  cold : Side input name req original false
  hot : Side input name req original true

def Both.choose (b : Both input name req original) : (fast : Bool) → Side input name req original fast
  | false => b.cold
  | true => b.hot

def read (input : Checked) (name : String) (req : Request) (original : Result C.Export) :
    Result (Both input name req original) := do
  return ⟨← side input name req original false,← side input name req original true⟩

end Vive.Compiler.Rendered.Host.Profile
