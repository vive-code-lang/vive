-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Vive.Core.Assembly.Operands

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

inductive Feature where
  | compiler (macroName : String) (probe : Option CpuBit)
  | cpu (name : String)
  | hwcap (macroName flag extension : String)
  deriving Repr, Inhabited

def Feature.parse (arch : Arch) (text : String) : Option Feature := do
  match arch,text.splitOn "." with
  | _,[name] => guard (Vive.Identifier.valid name); return .compiler name none
  | .aarch64,[name,flag,extension] =>
    guard (Vive.Identifier.valid name && Vive.Identifier.valid flag && Vive.Identifier.valid extension)
    guard ((flag.startsWith "HWCAP_" && flag != "HWCAP_") ||
           (flag.startsWith "HWCAP2_" && flag != "HWCAP2_"))
    return .hwcap name flag extension
  | .x86_64,[name,leaf,reg,bit] =>
    guard (Vive.Identifier.valid name)
    let some register := [Register.eax,.ebx,.ecx,.edx].find? (·.name == reg) | none
    let leaf ← leaf.toNat?
    guard (leaf < 2^32)
    let bit ← bit.toNat?
    if h : bit < 32 then return .compiler name (some ⟨leaf.toUInt32,register,⟨bit,h⟩⟩)
    else none
  | .x86_64,"cpu" :: name :: suffix =>
    guard (Vive.Identifier.valid name true)
    guard (suffix.all fun part => !part.isEmpty && part.toSubstring.all Char.isAlphanum)
    return .cpu (text.drop 4)
  | _,_ => none

/-- MIPS uses a leading dollar sign in GNU register names. -/
def registerBase (name : String) :=
  if name.front == '$' then name.drop 1 else name

/-- Keep each clobber in its authored form through checking and linking. -/
def registerRange? (text : String) : Option (String × Nat × Nat) := do
  let [bank,range] := text.splitOn "[" | none
  guard (Vive.Identifier.valid (registerBase bank) && range.endsWith "]")
  let [low,high] := (range.dropRight 1).splitOn ".." | none
  let first ← low.toNat?
  let stop ← high.toNat?
  guard (first < stop)
  return (bank,first,stop)

def validClobber (text : String) :=
  Vive.Identifier.valid (registerBase text) || (registerRange? text).isSome

/-- An unconstrained input keeps its ordinary read-only register. -/
inductive InputMode where | rm | scratch
  deriving Repr, Inhabited, DecidableEq

def InputMode.parse? : String → Option InputMode
  | "rm" => some .rm
  | "scratch" => some .scratch
  | _ => none

structure Variant where
  arch : Arch
  features : List Feature
  inputModes : List (String × InputMode) := []
  clobbers : List String := []
  instructions : Array String := #[]
  deriving Repr, Inhabited

def Variant.inputMode? (v : Variant) (name : String) :=
  (v.inputModes.find? (·.1 == name)).map Prod.snd

def Variant.references? (v : Variant) : Option (List String) :=
  v.instructions.toList.flatMapM (fun line => operands? line.toList)

end Vive.Core.Assembly
