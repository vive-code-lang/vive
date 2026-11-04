-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier

namespace Vive.Core.Assembly

inductive Arch where | aarch64 | x86_64 | targetMacro (name : String)
  deriving Repr, Inhabited

def Arch.macroName : Arch → String
  | .aarch64 => "__aarch64__"
  | .x86_64 => "__x86_64__"
  | .targetMacro name => name

inductive Register where | eax | ebx | ecx | edx
  deriving Repr, Inhabited, BEq

def Register.name : Register → String
  | .eax => "eax" | .ebx => "ebx" | .ecx => "ecx" | .edx => "edx"

structure CpuBit where
  leaf : UInt32
  register : Register
  bit : Fin 32
  deriving Repr, Inhabited

structure Feature where
  macroName : String
  probe : Option CpuBit := none
  deriving Repr, Inhabited

def Feature.parse (arch : Arch) (text : String) : Option Feature := do
  match text.splitOn "." with
  | [name] => guard (Vive.Identifier.valid name); return {macroName := name}
  | [name,leaf,reg,bit] =>
    let .x86_64 := arch | none
    guard (Vive.Identifier.valid name)
    let some register := [Register.eax,.ebx,.ecx,.edx].find? (·.name == reg) | none
    let leaf ← leaf.toNat?
    guard (leaf < 2^32)
    let bit ← bit.toNat?
    if h : bit < 32 then return {macroName := name, probe := some ⟨leaf.toUInt32,register,⟨bit,h⟩⟩}
    else none
  | _ => none

structure Variant where
  arch : Arch
  features : List Feature
  clobbers : List String := []
  instructions : Array String := #[]
  deriving Repr, Inhabited

/-- GNU named operands have the form %[name] or %k[name], with an optional
    single-letter target modifier. %% escapes a literal register prefix. -/
def operands : List Char → List String
  | '%' :: '%' :: rest => operands rest
  | '%' :: '[' :: rest => String.mk (rest.takeWhile (· != ']')) :: operands rest
  | '%' :: c :: '[' :: rest => if c.isAlpha then String.mk (rest.takeWhile (· != ']')) :: operands rest else operands rest
  | _ :: rest => operands rest
  | [] => []

end Vive.Core.Assembly
