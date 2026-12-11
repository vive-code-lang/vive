-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Lexical.Layout

/-! A pinned symbolic slot denotes the original descriptor of its
    lexical view parameter. Every continuation re-establishes those
    descriptors even when the region's contents have changed. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference

private def State.attachPort (s : State) (p : Port) : State :=
  {s with bank := s.bank.put p.slot (.borrow p.name p.medium)}

def State.pin (s : State) (ports : Ports) := ports.foldr (fun p x => x.attachPort p) s

theorem State.Valid.pin {ports : Ports} (h : State.Valid s v slots width) (held : ports.hold v.roots slots) :
    (s.pin ports).Valid v slots width := by
  induction ports with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp held
    have seen := ih tail
    change ((s.pin xs).attachPort x).Valid _ _ _
    refine ⟨seen.facts,?_,seen.size,seen.measured⟩
    intro i
    by_cases eq : i = x.slot
    · subst i; simpa [State.attachPort,Bank.put_at,Cell.holds] using head
    · simpa [State.attachPort,Bank.put_at,eq] using seen.bank i

def State.port (s : State) (name : String) (index : Nat) :
    Result {medium : Medium // ∀ {v slots width}, s.Valid v slots width → retained v.roots name medium slots[index]?} :=
  match value : s.bank index with
  | .borrow n k =>
    if h : n = name then .ok ⟨k,fun valid => by simpa [value,Cell.holds,h] using valid.bank index⟩
    else .error s!"expected view '{name}', received '{n}'"
  | _ => .error s!"expected view '{name}' in slot {index}"

def State.checkPort (s : State) (p : Port) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → retained v.roots p.name p.medium slots[p.slot]?)) := do
  let ⟨k,keep⟩ ← s.port p.name p.slot
  if h : k = p.medium then return ⟨h ▸ keep⟩
  throw s!"expected {repr p.medium} for '{p.name}'"

def State.checkPorts (s : State) (ports : Ports) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → ports.hold v.roots slots)) := do
  let checked ← Certification.all (s.checkPort ·) ports
  return ⟨fun hv p h => checked.down p h hv⟩

theorem held_live (value : slots[i]? = some (some v)) : liveAt slots i = .ok v := by simp [liveAt,value]

def State.readOperand (s : State) (arg : Arg) (t : Term) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → readArg slots arg = .ok (t.eval v))) := do
  let ⟨found,read⟩ ← s.bank.operand arg
  let same ← s.same found t
  return ⟨fun {v} _ _ h => by rw [←same.down v h.facts]; exact Bank.read h.bank read⟩

def State.readWords (s : State) (root : String) (src : Nat) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width →
      ∃ xs, v.roots root = some (.words xs) ∧ liveAt slots src = .ok (.span xs))) := do
  let held ← s.checkPort ⟨root,.words,src⟩
  return ⟨fun valid => by
    obtain ⟨v,eq,k,loc⟩ := held.down valid
    cases v with
    | words xs => exact ⟨xs,eq,held_live loc⟩
    | bytes _ => cases k⟩

def State.readBytes (s : State) (root : String) (src : Nat) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width →
      ∃ b, v.roots root = some (.bytes b) ∧ liveAt slots src = .ok (.byteView b))) := do
  let held ← s.checkPort ⟨root,.bytes,src⟩
  return ⟨fun valid => by
    obtain ⟨v,eq,k,loc⟩ := held.down valid
    cases v with
    | words _ => cases k
    | bytes b => exact ⟨b,eq,held_live loc⟩⟩

end Vive.Compiler.Correspondence.Lexical
