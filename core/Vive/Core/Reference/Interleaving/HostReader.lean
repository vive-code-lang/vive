-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Reader
import Vive.Core.Reference.Interleaving.HostProfile

/-! Certify hosted worker control flow over a checked frame graph. -/
namespace Vive.Core.Reference.Interleaving.Hosted
open FrameOccupancy

def allowProviders
    (c : Composition.Certificate source graph root) :
    Composition.Certificate source graph root true :=
  ⟨c.names,c.root,by
    intro name member
    rcases c.bodies name member with ready | ⟨bad,_⟩
    · exact .inl ready
    · cases bad⟩

structure Certificate (source : Program) (p : Checked) (name : String) (mode : Bool := false) where
  proc : CheckedProc
  resolved : p.findProc? name = some proc
  ordinary : proc.decl.nativeLeaf.isSome = false
  frame : Composition.Certificate source p name true
  control : Control p frame.names mode

private def boundary (ins : Instr) : String :=
  match ins with
  | .step (.call name ..) .. => s!"call to '{name}' lacks a verified placement for its operands"
  | .fault => "explicit fault unwinding"
  | _ => "instruction can leave the procedure"

private def checkProc (p : Checked) (names : List String) (child : String) (q : CheckedProc) (mode : Bool) :
    Certification.Result (PLift (Admitted p names q mode)) := do
  if provider : q.decl.nativeLeaf.isSome then
    if ok : Admitted p names q mode then return ⟨ok⟩
    if let .error why := Foreign.checkShape q.decl p.records then throw ⟨child,none,why⟩
    throw ⟨child,none,"provider requires a callback or changes a scoped declaration"⟩
  else if body : 0 < q.code.size then
    let sites ← Certification.indices (P := fun i : Fin q.code.size => supported p names q i mode) fun i => do
      if valid : supported p names q i mode then return ⟨valid⟩
      throw ⟨child,some i,boundary q.code[i]⟩
    return ⟨fun bad => (provider bad).elim,fun _ => body,sites.down⟩
  else throw ⟨child,none,"missing worker body"⟩

def controlFor (p : Checked) (names : List String) (mode : Bool) :
    Certification.Result (PLift (Control p names mode)) :=
  Certification.all (xs := names) fun child => do
    match resolved : p.findProc? child with
    | none => throw ⟨child,none,"missing callee"⟩
    | some q =>
      let ok ← checkProc p names child q mode
      return ⟨by simpa [resolved] using ok.down⟩

def check (frame : Composition.Certificate source p name true) (mode : Bool := false) :
    Certification.Result (Certificate source p name mode) := do
  match resolved : p.findProc? name with
  | none => throw ⟨name,none,"missing entry"⟩
  | some q =>
    if plain : q.decl.nativeLeaf.isSome = false then
      let control ← controlFor p frame.names mode
      return ⟨q,resolved,plain,frame,control.down⟩
    throw ⟨name,none,"entry is a native provider"⟩

def certify (source : Program) (p : Checked) (name : String) : Certification.Result (Certificate source p name) := do
  check (← Composition.certifySupplied source p name)

end Vive.Core.Reference.Interleaving.Hosted
