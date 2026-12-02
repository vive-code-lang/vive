-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Requires
import Vive.Core.Reference.Interleaving.HostLoans

/-! Attach an ordered list of provider replies to a sequential invocation.
    Each managed return appends exactly the replies from that callee. -/
namespace Vive.Core.Reference.Provider.Requires

structure Reply where
  leaf : NativeLeaf
  args : Slots
  ok : Bool
  slots : Slots

inductive Trail {p : Checked} {policy : RunPolicy} :
    {q : CheckedProc} → {start : Slots} → {pc : Nat} → {s : Slots} →
    Interleaving.Hosted.Path p policy q start pc s → List Reply → Prop
  | entry : Trail .entry []
  | jump (past : Trail path log) : Trail (.jump path site) log
  | op (past : Trail path log) : Trail (.op path site ran) log
  | denied (past : Trail path log) : Trail (.denied path site can) log
  | scheduled (past : Trail path log) : Trail (.scheduled path site effect) log
  | refused (past : Trail path log) : Trail (.windowRefused path site refused) log
  | call (past : Trail path log) (inside : Trail body tail) :
      Trail (.call path site prepared found body ret) (log ++ tail)
  | native (past : Trail path log) (given : Interleaving.Hosted.Supply p child.decl values ok slots)
      (native : (child : CheckedProc).decl.nativeLeaf = some leaf) :
      Trail (.native path site prepared found native given) (log ++ [⟨leaf,values,ok,slots⟩])

theorem Trail.excludes {path : Interleaving.Hosted.Path p policy q start pc s}
    (seen : Trail path log) (missing : ∀ r ∈ log, test r.leaf = true → r.ok = false) :
    Provider.History p policy (Requires.excludes test) q start pc s := by
  induction seen with
  | entry => exact .entry
  | jump _ ih => exact .jump (ih missing) (by assumption)
  | op _ ih => exact .op (ih missing) (by assumption) (by assumption)
  | denied _ ih => exact .denied (ih missing) (by assumption) (by assumption)
  | scheduled _ ih => exact .scheduled (ih missing) (by assumption) (by assumption)
  | refused _ ih => exact .windowRefused (ih missing) (by assumption) (by assumption)
  | call _ _ left right =>
    exact .call (left (fun r m => missing r (List.mem_append_left _ m))) (by assumption)
      (by assumption) (by assumption) (right (fun r m => missing r (List.mem_append_right _ m))) (by assumption)
  | native _ given native ih =>
    apply Provider.History.native (ih (fun r m => missing r (List.mem_append_left _ m)))
      (by assumption) (by assumption) (by assumption) native
    intro tested
    simp only [native,Option.any] at tested
    exact missing _ (List.mem_append_right _ (List.mem_cons_self ..)) tested

/-- Success must have occurred in this invocation or in one of its
    completed descendants. Earlier invocations cannot meet the test. -/
theorem Trail.before {path : Interleaving.Hosted.Path p policy q start pc s}
    (seen : Trail path log) (accepted : check p test cut = true)
    (guarded : (avoids? cut q target).isSome = true)
    (site : q.code[pc]? = some ins) (hit : target ins = true) :
    ∃ r ∈ log, test r.leaf = true ∧ r.ok = true := by
  apply Classical.byContradiction
  intro absent
  have missing : ∀ r ∈ log, test r.leaf = true → r.ok = false := by
    intro r member selected
    exact Bool.eq_false_iff.mpr (fun ok => absent ⟨r,member,selected,ok⟩)
  have reached := reachable (checked accepted) (seen.excludes missing)
  obtain ⟨evidence,_⟩ := Option.isSome_iff_exists.mp guarded
  rw [evidence.down _ reached _ site] at hit
  contradiction

end Vive.Core.Reference.Provider.Requires
