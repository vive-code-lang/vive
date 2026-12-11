-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Parser
import Vive.C.Service.Execution
import Vive.C.TranslationUnit
import Vive.Compiler.Service.Prepared
import Vive.Core.HostEntry
import Vive.Core.Native.Prepare

/-! Match both parsed forms of the emitted service main to the
declared worker and public frame. The checker uses the actual unit
retained by the service product. -/
namespace Vive.Compiler.Service.Wrapper
open Core
open C.Service (TypeName Argument Invocation Cleanup Disclosure)

private def slotType : Ty → Option TypeName
  | .word => some .word | .owner => some .owner | _ => none

private def channel (request : Prepared) : Option (Bool × Bool) :=
  let g := request.grants.ends
  if g.tx || g.rx || request.lowering.protocolOps.any (·.library == .channel) then some (g.tx,g.rx) else none

def libraries (g : Runtime.Service.Grants) : List Std.Library :=
  (if g.ends.tx || g.ends.rx then [.channel] else []) ++
  (if g.publication then [.publication] else []) ++
  (if g.transaction then [.transaction] else [])

def mask (d : Proc) (ok : Bool) :=
  if d.args.isEmpty then [false] else d.withHostExit ok d.args.length fun live => d.args.map live

def reveal (d : Proc) (grants : Runtime.Service.Grants) : Disclosure :=
  let copies := d.args.zipIdx.filterMap fun (s,i) => if s.ty == .word then some (i,i) else none
  ⟨mask d true,mask d false,copies,d.args.length,d.args.length,libraries grants⟩

def invoke (s : Prepared) : Invocation :=
  let indices := List.range s.root.decl.args.length
  let banks := if s.lowering.frames.banked "main" then some indices else none
  ⟨s.lowering.toModule.symbol "main",banks,indices⟩

def cleanup (s : Prepared) (observe : Bool) : List C.Service.Cleanup :=
  let n := s.root.decl.args.length
  let saved := (s.lowering.frames.saved.getD "main" []).filter (· < n)
  if n == 0 then [] else if observe || saved.length == n then [.rows n] else saved.map .saved

/-- The required address, status and observation interface for the
given compiler mode. A live word is published exactly on the exits
that declare it. -/
def declared (s : Prepared) (observe : Bool) : Option C.Service.Wrapper := do
  let args ← s.root.decl.args.zipIdx.mapM fun (slot,i) => do return Argument.mk i (← slotType slot.ty)
  let n := args.length
  let faulty := s.lowering.faulty.contains "main"
  let dispose := cleanup s observe
  return {
    environment := s.lowering.entryFP, channel := channel s, arguments := args,
    extent := max 1 n, initial := n, call := invoke s,
    fault := if faulty then some dispose else none, test := if faulty then .positive else .nonzero,
    disclosure := if observe then some (reveal s.root.decl s.grants) else none,
    cleanup := dispose, exit := if observe then .zero else .status }

def entries (unit : C.TranslationUnit) := unit.definitions.filter (·.startsWith "int main(")

structure Image (unit : C.TranslationUnit) (s : Prepared) (observe : Bool) where
  text : String
  unique : entries unit = [text]
  body : C.Service.Wrapper
  parsed : C.Service.Parser.wrapper text observe = .ok body
  shape : declared s observe = some body

def read (unit : C.TranslationUnit) (s : Prepared) (observe : Bool) : Result (Image unit s observe) := do
  match unique : entries unit with
  | [text] =>
    match parsed : C.Service.Parser.wrapper text observe with
    | .error why => throw why
    | .ok body =>
      if shape : declared s observe = some body then return ⟨text,unique,body,parsed,shape⟩
      throw "the service wrapper differs from the requested worker interface"
  | _ => throw "expected a unique main definition in the emitted service"

theorem Image.definition (c : Image unit s observe) : c.text ∈ unit.definitions :=
  (List.mem_filter.mp (show c.text ∈ entries unit by simp [c.unique])).1

theorem Image.target (c : Image unit s observe) :
    c.body.call = invoke s ∧ c.body.environment = s.lowering.entryFP := by
  have eq := c.shape
  unfold declared at eq
  obtain ⟨_,_,same⟩ := Option.bind_eq_some.mp eq
  rw [←Option.some.inj same]
  exact ⟨rfl,rfl⟩

end Vive.Compiler.Service.Wrapper
