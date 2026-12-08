-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! Assembly alternatives and their target-specific text. -/
namespace Vive.Core.Syntax.Assembly
open Vive.Core.Assembly (Arch Feature Variant)

def architecture : String → Option Arch
  | "aarch64" => some .aarch64
  | "x86_64" => some .x86_64
  | name => if name.startsWith "__" && Vive.Identifier.valid name then some (.targetMacro name) else none

def target (location name : String) (words : List String) : Result Variant := do
  let some arch := architecture name | throw s!"{location}: expected an architecture or target macro"
  let features ← words.mapM fun word => do
    let some f := Feature.parse arch word | throw s!"{location}: invalid ISA feature '{word}'"
    return f
  return {arch,features}

def add (variants : List Variant) (line : Line) : Result (List Variant) := do
  match line.words, variants with
  | "target" :: arch :: features, previous =>
    return (← target line.location arch features) :: previous
  | "clobber" :: regs, v :: tail =>
    unless regs.all Vive.Core.Assembly.validClobber do throw s!"{line.location}: invalid register clobber"
    return {v with clobbers := v.clobbers ++ regs} :: tail
  | "operand" :: kind :: name :: rest, v :: tail =>
    let some mode := Vive.Core.Assembly.InputMode.parse? kind
      | throw s!"{line.location}: expected operand rm or operand scratch"
    let names := name :: rest
    unless names.all (Vive.Identifier.valid ·) do throw s!"{line.location}: invalid assembly operand name"
    return {v with inputModes := v.inputModes ++ names.map (·,mode)} :: tail
  | ["|", instruction], v :: tail =>
    return {v with instructions := v.instructions.push instruction} :: tail
  | _, _ => throw s!"{line.location}: expected target, register clobber, operand rm NAME..., operand scratch NAME... or | instruction"

end Vive.Core.Syntax.Assembly
