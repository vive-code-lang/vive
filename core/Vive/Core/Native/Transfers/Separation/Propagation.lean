-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.Core.Native.Transfers.Separation.Plan
import Vive.Core.Optimize.Elision.Provider

/-! Carry separation obligations through every finite source
    invocation prefix. The two descriptors originate in separate
    caller ranges or in statically separated windows of one range. -/
namespace Vive.Core.Native.Transfers.Separation
open Reference
variable {p : Checked} {q root : CheckedProc}

def Supplied (d : Proc) (s : Slots) := ∀ i j, initialPair d i j → Separate s i j

def Accounts (demands : List Demand) (q : CheckedProc) (s : Slots) :=
  ∀ d ∈ demands, d.proc = q.decl.name → Separate s d.source d.target

variable (c : Certificate p name needs) (cover : c.kept.Covers grant (c.kept.claims ++ fields c.claims))

private theorem lookup {q : CheckedProc} (called : p.procs.find? (·.decl.name == target) = some q) :
    target = q.decl.name ∧ p.findProc? q.decl.name = some q := by
  have h := List.find?_some called
  have eq : q.decl.name = target := by simpa using h
  exact ⟨eq.symm,by simpa [eq] using called⟩

private theorem pairFields (used : d ∈ claims) (key : d.proc = n) :
    (n,d.source) ∈ fields claims ∧ (n,d.target) ∈ fields claims := by
  constructor <;> exact List.mem_flatMap.mpr ⟨d,used,by simp [key]⟩

private theorem Certificate.sent {pc : Nat} (used : (q.decl.name,i) ∈ fields c.claims)
    (found : p.findProc? q.decl.name = some q) (site : q.code[pc]? = some (.step (.call target ts args ws) y z))
    (pos : (i,j) ∈ args.zipIdx) (plain : ∀ w ∈ ws, w.position ≠ j) : (target,j) ∈ c.kept.claims := by
  apply c.kept.seed
  apply List.mem_flatMap.mpr
  exact ⟨_,used,by simpa only [found,Option.map_some,Option.getD_some] using forwarding site pos plain⟩

private theorem Certificate.atSite {pc : Nat} (used : d ∈ c.claims) (key : d.proc = q.decl.name)
    (found : p.findProc? q.decl.name = some q) (site : q.code[pc]? = some item) : prior c.claims d item :=
  (c.edges d used q (List.mem_of_find?_eq_some (by simpa using found))
    item (Array.mem_toList.mpr (Array.mem_of_getElem? site))).2 key

include cover in
theorem Certificate.history (held : Accounts c.claims q start) (found : p.findProc? q.decl.name = some q)
    (run : Provider.History p policy grant q start pc s) : Accounts c.claims q s := by
  have kept : c.kept.Covers grant := fun claim hit site in_ callee leaf _ _ _ reply =>
    cover (List.mem_append.mpr (.inl claim)) hit site in_ callee leaf reply
  revert held found
  induction run with
  | entry => exact fun h _ => h
  | jump _ _ ih | denied _ _ _ ih | windowRefused _ _ _ ih => exact ih
  | scheduled _ site raw ih =>
    intro held found d used key
    have safe := c.atSite used key found site
    have obs := raw
    cases raw <;> exact (ih held found d used key).retain (scheduled safe.1 obs) (scheduled safe.2 obs)
  | op _ site raw ih =>
    intro held found d used key
    have here := ih held found
    have safe := c.atSite used key found site
    unfold prior at safe
    split at safe
    · rename_i w _ _ e
      cases e
      exact (here d used key).window (here _ safe key) raw
    · rename_i ids _ _ e
      cases e
      cases raw
      exact (here d used key).clear ids
    · exact (here d used key).retain (primitive safe.1 raw) (primitive safe.2 raw)
  | call _ site prepared hit before _ ih _ =>
    intro held found d used key
    obtain ⟨src,dst⟩ := pairFields used key
    apply (ih held found d used key).retain
    all_goals
      refine caller prepared (fun _ => ⟨by rw [before.frame_size]; simp [entrySlots],?_⟩)
      intro j pos plain
      have need := c.sent (by assumption) found site pos plain
      have inside := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp pos)).1
      exact input_eq (by rw [prepare_size prepared]; exact inside) (c.kept.keptWith kept before need (by simpa using hit))
  | native _ site prepared hit leaf given ih =>
    intro held found d used key
    obtain ⟨src,dst⟩ := pairFields used key
    apply (ih held found d used key).retain
    all_goals
      apply caller prepared
      intro sent
      have reply := cover (List.mem_append.mpr (.inr (by assumption))) found site sent (by simpa using hit) leaf given
      refine ⟨reply.1,?_⟩
      intro j pos plain
      apply reply.2
      rw [←(lookup hit).1]
      exact c.sent (by assumption) found site pos plain

theorem Certificate.forward {pc : Nat} (member : q ∈ p.procs) (known : Accounts c.claims q s)
    (site : q.code[pc]? = some (.step (.call target types args ws) y no))
    (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (found : p.procs.find? (·.decl.name == target) = some proc) :
    Accounts c.claims proc (entrySlots proc actual) := by
  intro d used key
  have hit := c.edges d used q member _ (Array.mem_toList.mpr (Array.mem_of_getElem? site))
  have edge : meets p c.claims q.decl.name d args ws := hit.1 ((lookup found).1.trans key.symm)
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
  next =>
    rw [key,(lookup found).2] at edge
    apply Separate.empty
    simpa [prepare_size prepared] using edge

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
