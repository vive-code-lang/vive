-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Package
import Vive.Compiler.Package.Native
import Vive.Surface.Package.ABI
import ViveProofs.ABI.Inputs

/-! Follow a public logical package member through its ABI declaration
and the ranges carried by its native host export. -/
namespace ViveProofs.ABI.Packages
open Vive.Compiler
open Vive.Surface.Package (Interface Member memberName memberABI)
open ValueABI Contracts

def entryRanges (call : Package.CallContract) := call.ranges.filter (·.when == "entry")

structure MemberInput (types : Vive.Surface.TypeEnv) (m : Interface) (n : String) where
  member : Member
  declaration : m.members[n]? = some member
  visible : member.public ∧ member.name.text = n
  abi : Vive.Surface.Package.ABI
  built : memberABI types m member = .ok abi
  schema : PackageInput types (memberName m.package m.name n) (entryRanges abi.contract)

def memberInput (types : Vive.Surface.TypeEnv) (m : Interface) (n : String) :
    Except String (MemberInput types m n) := do
  match found : m.members[n]? with
  | none => throw s!"no member {m.name}.{n}"
  | some member =>
    if visible : member.public ∧ member.name.text = n then
      let ⟨abi,built⟩ ← Vive.Core.Result.attach (memberABI types m member)
      let checked ← packageInput types (memberName m.package m.name n) (entryRanges abi.contract)
      return ⟨member,found,visible,abi,built,checked⟩
    throw s!"{m.name}.{n} is not a public member"

structure Host (types : Vive.Surface.TypeEnv) (m : Interface) (n : String) (request : Package.Export)
    (recipe : Package.Recipe) where
  input : MemberInput types m n
  named : request.name = memberName m.package m.name n
  selected : request.host ∧ recipe.host ∧ recipe.symbol = request.symbol
  requested : request.entryRanges = entryRanges input.abi.contract
  stored : recipe.entryRanges = request.entryRanges

def host (types : Vive.Surface.TypeEnv) (m : Interface) (n : String) (request : Package.Export)
    (recipe : Package.Recipe) : Except String (Host types m n request recipe) := do
  let src ← memberInput types m n
  if h : request.name = memberName m.package m.name n ∧
      (request.host ∧ recipe.host ∧ recipe.symbol = request.symbol) ∧
      request.entryRanges = entryRanges src.abi.contract ∧ recipe.entryRanges = request.entryRanges then
    return ⟨src,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  throw s!"{m.name}.{n}: host selection or input ranges differ between the member, export and recipe"

/-- The package run query and the stored host recipe receive precisely
the constraints for the selected public declaration. -/
theorem Host.checked (c : Host types m n request recipe)
    (given : supplied w a c.input.schema.shape.width) :
    recipe.entryRanges.any (fun r => !(r.accepts a)) = false ↔ c.input.schema.shape.legal w 0 := by
  rw [c.stored, c.requested]
  exact c.input.schema.checked given

end ViveProofs.ABI.Packages
