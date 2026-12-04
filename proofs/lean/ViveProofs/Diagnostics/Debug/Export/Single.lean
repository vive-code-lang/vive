-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Emission
import ViveProofs.Diagnostics.Specialization.Issued

/-! The single-root export chooses a concrete instance instead of the shared-table path. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core

namespace Export
open Native
open Vive.Compiler.Rendered (Request)

def single (symbol : String) (trusted : List String) (placement : Vive.C.Placement)
    (policy : Loops.PolicyFile) (options : Optimizer.Options) : Request :=
  {symbol,placement,policy,options := {trusted,optimizer := options}}

open Std.DHashMap.Internal in
private theorem equivalent (f : (String × String) → β → Option γ) :
    ((∅ : Std.HashMap (String × String) β).filterMap f).Equiv ∅ := by
  let m := (Raw₀.emptyWithCapacity 8 : Raw₀ (String × String) (fun _ => β))
  let n := (Raw₀.emptyWithCapacity 8 : Raw₀ (String × String) (fun _ => γ))
  refine ⟨⟨⟨?_⟩⟩⟩
  change (toListModel (m.filterMap f).1.buckets).Perm (toListModel n.1.buckets)
  refine (Raw₀.toListModel_filterMap (m := m) (f := f)).trans ?_
  simp [m,n]

private theorem missing (f : (String × String) → β → Option γ) (k : String × String) :
    ((∅ : Std.HashMap (String × String) β).filterMap f)[k]? = none := by
  exact ((equivalent f).getElem?_eq (k := k)).trans Std.HashMap.getElem?_empty

private theorem empty (f : Array UInt64 → α) :
    (PreparedTables.empty.mapSuccess f).find? = fun _ => none := by
  funext t
  unfold TableResults.find? PreparedTables.mapSuccess PreparedTables.empty
  simp [Thunk.get,missing]

theorem single_emission (run : renderExport input target symbol trusted placement policy options = .ok out) :
    ∃ graph entry, lowerKeys input target = .ok graph ∧
      Exports.Emission (single symbol trusted placement policy options) input graph target entry out := by
  obtain ⟨graph,choice,ran⟩ := Result.bind_ok run
  obtain ⟨_,foreign,ran⟩ := Result.bind_ok ran
  obtain ⟨_,native,ran⟩ := Result.bind_ok ran
  have allowed : Exports.Authorized graph trusted := (Exports.authorized_iff ..).mpr ⟨foreign,native⟩
  cases placement
  all_goals
    obtain ⟨entry,prepared,ran⟩ := Result.bind_ok ran
    obtain ⟨workers,render,ran⟩ := Result.bind_ok ran
    obtain ⟨_,objects,ran⟩ := Result.bind_ok ran
    cases Except.ok.inj ran
    obtain ⟨body,layout,decls⟩ := Exports.rendered_declarations _ render
    refine ⟨graph,entry,choice,allowed,prepared,rfl,rfl,rfl,rfl,?_,⟨body,layout,?_⟩,objects⟩
    · change ∃ chosen, entry.lowering.definitions chosen PreparedTables.empty
        (PreparedTables.empty.mapSuccess LinearByteFold.Analysis.ofWords).find? [entry.wrapper.code] = .ok workers.definitions
      rw [empty]
      exact ⟨_,Exports.rendered_defs _ render⟩
    · rw [decls]
      rfl


/-- The two production root selectors. A batch can reuse a closed
    concrete graph, while the direct exporter rechecks the image. -/
inductive Selector where
  | group
  | direct

def Selector.select (mode : Selector) (p : Checked) (root : String) :=
  match mode with
  | .group => p.reachableNamed root
  | .direct => lowerKeysNamed p root

theorem named (run : lowerKeys p root = .ok g) : ∃ syms, lowerKeysNamed p root = .ok (g,syms) := by
  obtain ⟨inst,chosen,run⟩ := Result.bind_ok run
  obtain ⟨⟨target,syms⟩,selected,run⟩ := Result.bind_ok run
  cases run
  exact ⟨syms,by simp [lowerKeysNamed,chosen,selected,bind,Except.bind]⟩

theorem lowered (run : lowerKeysNamed p root = .ok (g,syms)) : lowerKeys p root = .ok g := by
  obtain ⟨inst,chosen,run⟩ := Result.bind_ok run
  simp [lowerKeys,chosen,run,bind,Except.bind,pure,Except.pure]

theorem positions {mode : Selector} (ok : Vive.Core.check program = .ok p) (run : mode.select p root = .ok (g,syms))
    (member : q ∈ g.procs) : Specialization.Recorded program p root q := by
  cases mode with
  | group => exact Specialization.reachableNamed ok run member
  | direct => exact Specialization.lowered ok (lowered run) member

theorem cause {mode : Selector} {pc : Nat} (ok : Vive.Core.check program = .ok p) (run : mode.select p root = .ok (g,syms))
    (member : q ∈ g.procs) (hit : q.code[pc]? = some .fault) : Nonempty (Specialization.Command program p root q.decl pc) := by
  cases mode with
  | group => exact Specialization.reachable_fault ok run member hit
  | direct =>
    obtain ⟨_,accepted⟩ := check_bodies ok
    obtain ⟨all,chosen,recheck,retained⟩ := Sites.keys (lowered run)
    exact Specialization.fresh accepted ⟨all,chosen,recheck⟩ retained member hit

end Export

end ViveProofs.Diagnostics.Debug
