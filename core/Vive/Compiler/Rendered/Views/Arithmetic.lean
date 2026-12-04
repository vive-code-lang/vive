-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Preprocessor.Arithmetic
import Vive.Compiler.Rendered.Views.Profile

/-!
Select the guarded region prologues and optimization mode of one actual export. The selected unit preserves the public symbols and ABI declarations.
-/

namespace Vive.Compiler.Rendered.Views.Arithmetic

open Core
open C.Preprocessor (Settings Defines)
open C.Preprocessor.Arithmetic (enabled)

def pick (region : Bool) (product : C.Export) :=
  (C.Preprocessor.Arithmetic.specialize region product.unit).map fun u => {product with unit:=u}

def configured (cfg : Settings) (defs : Defines) (product : C.Export) :=
  (C.Preprocessor.Arithmetic.actual cfg defs product.unit).map fun u => {product with unit:=u}

theorem linked (cfg : Settings) (defs : Defines) : configured cfg defs = pick (enabled defs) := by
  funext product
  rw [configured,C.Preprocessor.Arithmetic.selected]
  rfl

def emit (region : Bool) (mode : Option Bool) (output : Result C.Export) : Result C.Export := do
  let raw ← output
  let some reduced := pick region raw | throw "invalid arithmetic-region conditional"
  Profile.output mode (.ok reduced)

def configuredEmit (cfg : Settings) (defs : Defines) (output : Result C.Export) : Result C.Export := do
  let raw ← output
  let some reduced := configured cfg defs raw | throw "invalid arithmetic-region conditional"
  let some active := Profile.active cfg defs reduced | throw "unrecognized conditional C body"
  return active

theorem issued (cfg : Settings) (defs : Defines) (output : Result C.Export) :
    configuredEmit cfg defs output = emit (enabled defs) (some (C.Preprocessor.Speed.enabled defs)) output := by
  unfold configuredEmit emit
  rw [linked,Profile.linked]
  rfl

theorem fallback (cfg : Settings) (off : enabled defs = false) (output : Result C.Export) :
    configuredEmit cfg defs output = emit false (some (C.Preprocessor.Speed.enabled defs)) output := by
  rw [issued,off]

end Vive.Compiler.Rendered.Views.Arithmetic
