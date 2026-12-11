-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Resume
import Vive.Compiler.ValueABI.Results.Steps

/-! Check each call against the proved contract of the actual helper.
A result destination is uniquely restored. The false successor keeps
knowledge of every slot outside the call's argument list. -/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference Reference.Machine SlotTransfer
variable {entry : Plan} {s : Site entry}

def Delegates (g : Checked) (q : CheckedProc) (s : Site entry) (next : List (Site entry)) :=
  ∀ {w slots}, Known s.bound slots w → ∀ {pol m fuel out final},
    exec g pol fuel ⟨q,s.pc,slots⟩ [] m = .ok (.returned true out,final) →
      ∃ t ∈ next, ∃ k later m', k < fuel ∧ Covers t.bound later ∧ exec g pol k ⟨q,t.pc,later⟩ [] m' = .ok (.returned true out,final)

theorem delegates (c : Contract g)
    (loc : q.code[s.pc]? = some (.step (.call name tys args []) yes no))
    (same : c.name = name) (ordinary : c.proc.decl.nativeLeaf.isNone)
    (call : Invocation args c.layout.inputs.width c.layout.output.width s.bound.homes.size)
    (ok : proves s.bound.context c.layout.inputs 0 (gatherArgs s.bound.homes args) s.bound.facts)
    (after : resume? s.bound args c.layout = some known) :
    Delegates g q s [⟨yes,known⟩,⟨no,s.bound.park args⟩] := by
  intro w slots h pol m fuel out final run
  obtain ⟨flag,vals,k,mid,j,small,finished,rest⟩ := split_call loc (same ▸ c.resolved) ordinary run
  cases flag
  · exact ⟨_,.tail _ (.head _),j,_,mid,small,⟨w,h.park args vals⟩,rest⟩
  · have supplied := proves_sound _ c.layout.parameters ok (projected h.env call.inside) h.context h.path
    have enc := c.holds (by simpa using call.size) supplied finished
    exact ⟨_,.head _,j,_,mid,small,resumed h call after enc,rest⟩

private def member (available : Contracts g) (name : String) (pc : Nat) : Verdict (Contract g) :=
  match available[name]? with
  | none => .error ⟨pc,s!"missing result contract for call to {name}"⟩
  | some (.error e) => .error ⟨pc,s!"{name}: {e.explain}"⟩
  | some (.ok c) => .ok c

def invoke (g : Checked) (available : Contracts g) (q : CheckedProc) (s : Site entry)
    (loc : q.code[s.pc]? = some (.step (.call name tys args []) yes no)) :
    Verdict {next // Delegates g q s next} := do
  let c ← member available name s.pc
  if h : c.name = name ∧ c.proc.decl.nativeLeaf.isNone then
    if physical : Invocation args c.layout.inputs.width c.layout.output.width s.bound.homes.size then
      if valid : proves s.bound.context c.layout.inputs 0 (gatherArgs s.bound.homes args) s.bound.facts then
        match e : resume? s.bound args c.layout with
        | some _ => return ⟨_,delegates c loc h.1 h.2 physical valid e⟩
        | none => throw ⟨s.pc,s!"{name}: missing result homes"⟩
      throw ⟨s.pc,s!"{name}: cannot establish the caller's supplied value"⟩
    throw ⟨s.pc,s!"{name}: invalid positional argument or result mapping"⟩
  throw ⟨s.pc,s!"{name}: expected an ordinary value worker"⟩

end Vive.Compiler.ValueABI.Results
