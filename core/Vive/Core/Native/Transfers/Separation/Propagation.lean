-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.Core.Native.Transfers.Separation.Plan
import Vive.Core.Optimize.Elision.Provider

/-! Carry separation obligations through every finite source
    invocation prefix. The two descriptors originate in separate
    caller ranges or in statically separated windows of one range. -/
namespace Vive.Core.Native.Transfers.Separation
open Reference
variable {p : Checked} {q root : CheckedProc}

def Supplied (d : Proc) (s : Slots) := ∀ i j, ByteRanges.separateArgs d i j → Separate s i j

def Accounts (demands : List Demand) (q : CheckedProc) (s : Slots) :=
  ∀ d ∈ demands, d.proc = q.decl.name → Separate s d.source d.target

variable (c : Certificate p name needs) (cover : c.kept.Covers grant)

private theorem lookup {q : CheckedProc} (called : p.procs.find? (·.decl.name == target) = some q) :
    target = q.decl.name ∧ p.findProc? q.decl.name = some q := by
  have h := List.find?_some called
  have eq : q.decl.name = target := by simpa using h
  exact ⟨eq.symm,by simpa [eq] using called⟩

include cover in
theorem Certificate.history (held : Accounts c.claims q start) (found : p.findProc? q.decl.name = some q)
    (run : Provider.History p policy grant q start pc s) : Accounts c.claims q s := by
  intro d used key
  have src : (q.decl.name,d.source) ∈ fields c.claims := List.mem_flatMap.mpr ⟨d,used,by simp [key]⟩
  have dst : (q.decl.name,d.target) ∈ fields c.claims := List.mem_flatMap.mpr ⟨d,used,by simp [key]⟩
  exact (held d used key).retain (c.kept.keptWith cover run (c.kept.seed src) found)
    (c.kept.keptWith cover run (c.kept.seed dst) found)

theorem Certificate.forward {pc : Nat} (member : q ∈ p.procs) (known : Accounts c.claims q s)
    (site : q.code[pc]? = some (.step (.call target types args ws) y no))
    (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (found : p.procs.find? (·.decl.name == target) = some proc) :
    Accounts c.claims proc (entrySlots proc actual) := by
  intro d used key
  have hit := c.calls d used q member _ (Array.mem_toList.mpr (Array.mem_of_getElem? site))
  have edge : meets c.claims q.decl.name d args ws := hit ((lookup found).1.trans key.symm)
  unfold meets at edge
  split at edge
  next a b l r =>
    have i := (List.getElem?_eq_some_iff.mp l).1
    have j := (List.getElem?_eq_some_iff.mp r).1
    have next : Separate actual d.source d.target := by
      rcases edge with ⟨bytes, origins | ⟨same,split⟩⟩
      · exact (known _ origins rfl).call prepared l r bytes
      · exact split.call bytes (by simp [l,r,same]) prepared
    exact next.entry ((prepare_size prepared).symm ▸ i) ((prepare_size prepared).symm ▸ j)
  next => contradiction

theorem Certificate.origin (found : p.findProc? name = some root) (input : Supplied root.decl args) :
    Accounts c.claims root args := by
  obtain ⟨eq,_⟩ := lookup (by simpa using found)
  intro d used key
  have h := c.publicAt d used (key.trans eq.symm)
  rw [found] at h
  exact input _ _ h

include cover in
theorem Certificate.arrival (found : p.findProc? name = some root) (input : Supplied root.decl args)
    (arrived : Provider.Arrival p policy grant root args q start) :
    p.findProc? q.decl.name = some q ∧ Accounts c.claims q start := by
  induction arrived with
  | root => exact ⟨(lookup (by simpa using found)).2,c.origin found input⟩
  | called _ path _ site prepared target ih =>
    obtain ⟨key,held⟩ := ih
    have active := c.history cover held key path
    exact ⟨(lookup target).2,c.forward (List.mem_of_find?_eq_some (by simpa using key)) active site prepared target⟩

include cover in
theorem Certificate.current (found : p.findProc? name = some root) (input : Supplied root.decl args)
    (now : Provider.Current p policy grant root args f stack) (wanted : ⟨f.proc.decl.name,i,j⟩ ∈ needs) :
    Separate f.slots i j := by
  obtain ⟨start,parents,his⟩ := now
  obtain ⟨here,held⟩ := c.arrival cover found input (Provider.Arrival.root.saved parents)
  exact c.history cover held here his _ (c.seed _ wanted) rfl

end Vive.Core.Native.Transfers.Separation
