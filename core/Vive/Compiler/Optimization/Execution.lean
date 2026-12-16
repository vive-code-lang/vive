-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Step
import Vive.Compiler.Optimization.Basis

/-! Lift the projected step relation to complete executions in both
directions. Source prefixes establish the live-word facts required at
erased reads, including inside recursive calls. -/

namespace Vive.Compiler.Optimization
open Core Reference Reference.Machine FrameOccupancy Correspondence.Frame
variable {source : Scope} {p q : Checked} {name : String} {a b : CheckedProc}
  {args : Slots} {policy : RunPolicy} {oracle : Provider.Oracle σ} {mem : Memory} {host : σ}

structure Evidence (source : Scope) (p q : Checked) (root : String) where
  workers : Projection source p q root
  basis : Basis source p root

theorem Projection.entry (cert : Projection source p q name)
    (left : p.findProc? name = some a) (right : q.findProc? name = some b) :
    Active source p cert.entries a.decl.args.length (frame a args) [] (frame b args) [] := by
  obtain ⟨_,_,l,r,⟨body⟩⟩ := cert.lookup (Worker.ordinary name) cert.rootMem
  cases Option.some.inj (left.symm.trans l)
  cases Option.some.inj (right.symm.trans r)
  have local_ : a.decl.nativeLeaf = none := by
    simpa only [left,Option.any_some,Option.isNone_iff_eq_none] using cert.local_
  exact .enter body local_ .nil

variable (cert : Evidence source p q name) (left : p.findProc? name = some a)
  (inputs : Composition.Inputs p.records a.decl args)
  (supply : Provider.Supplies p oracle (source.mode.grant p))

include cert left inputs supply

omit supply in
/-- Follow the actual stack of parked callers. Each specialized
frame received its constants at the recorded call site. -/
private theorem Evidence.parameters
    (saved : Provider.SavedPath p policy (source.mode.grant p) a (entrySlots a args) proc start ks)
    (pair : Saved source p cert.workers.entries n count seed permits ks ls) : Homes.Holds seed start := by
  induction saved generalizing count seed permits ls with
  | root => cases pair; simp [Homes.Holds]
  | push prior path site prepared _ _ ih =>
    cases pair with
    | cons body _ _ _ _ _ pass rest =>
      have held := WordFlow.onVisit (visited path) (cert.basis.arity left inputs prior) (ih rest)
      exact pass site held prepared

private theorem Evidence.atSite (prior : Provider.Prefix p policy oracle a args mem host f ks m t)
    (paired : Saved source p cert.workers.entries n f.proc.decl.args.length seed (exits p f.proc) ks ls) :
    Possible source p f.proc seed f.pc ∧ Holds (shapes source p f.proc f.pc seed) f.slots := by
  obtain ⟨start,saved,path⟩ := prior.current supply
  have count := cert.basis.arity left inputs saved
  obtain ⟨possible,facts⟩ := WordFlow.onVisitState (visited path) count (cert.parameters left inputs saved paired)
  refine ⟨possible,?_⟩
  constructor
  · exact cert.basis.atSite left inputs ⟨start,saved,path⟩
  · exact facts.words
  · exact Loans.onVisit (visited path) count
  · exact facts.cells
  · exact Intervals.onVisit (visited path) (cert.parameters left inputs saved paired)
  · exact facts.fields
  · exact WordGuards.valid path.toRaw count

theorem Evidence.holds (prior : Provider.Prefix p policy oracle a args mem host f ks m t) :
    Ready source p cert.workers.entries n f ks ls policy m := by
  intro seed paired
  refine ⟨(cert.atSite left inputs supply prior paired).1,?_⟩
  intro pc s n path
  exact (cert.atSite (f := ⟨f.proc,pc,s⟩) left inputs supply (path.follow prior) paired).2

private theorem Evidence.transferWaiting (prior : Provider.Prefix p policy oracle a args mem host f ks m t)
    (segment : Segment p policy f ks m h hs ahead) (pair : Active source p cert.workers.entries n h hs g ls)
    (ran : Provider.Execution p policy oracle f ks m t out final u) :
    ∃ other, Provider.Execution q policy oracle g ls ahead t other final u ∧ observed n out = observed n other := by
  induction ran generalizing h hs ahead g ls with
  | stop last =>
    cases segment with
    | cons first _ => cases (deterministic first last).1
    | nil =>
      obtain ⟨_,step,rel⟩ := forward cert.workers.lookup pair (cert.holds left inputs supply prior) last
      cases rel with | done same => exact ⟨_,.stop step,same⟩
  | next first _ ih =>
    cases segment with
    | cons lead path =>
      obtain ⟨eq,rfl⟩ := deterministic lead first
      cases eq
      exact ih (prior.next first) path pair
    | nil =>
      obtain ⟨_,step,rel⟩ := forward cert.workers.lookup pair (cert.holds left inputs supply prior) first
      cases rel with
      | later path pair =>
        obtain ⟨_,ran,eq⟩ := ih (prior.next first) path pair
        exact ⟨_,.next step ran,eq⟩

theorem Evidence.transfer (prior : Provider.Prefix p policy oracle a args mem host f ks m t)
    (pair : Active source p cert.workers.entries n f ks g ls)
    (ran : Provider.Execution p policy oracle f ks m t out final u) :
    ∃ other, Provider.Execution q policy oracle g ls m t other final u ∧ observed n out = observed n other :=
  cert.transferWaiting left inputs supply prior .nil pair ran

theorem Evidence.reflect (prior : Provider.Prefix p policy oracle a args mem host f ks m t)
    (pair : Active source p cert.workers.entries n f ks g ls)
    (ran : Provider.Execution q policy oracle g ls m t out final u) :
    ∃ other, Provider.Execution p policy oracle f ks m t other final u ∧ observed n other = observed n out := by
  induction ran generalizing f ks with
  | stop last =>
    obtain ⟨_,step,rel⟩ := backward cert.workers.lookup pair (cert.holds left inputs supply prior) last (Demand.follows (.stop last))
    cases rel with | done same => exact ⟨_,.stop step,same⟩
  | next first rest ih =>
    obtain ⟨_,step,rel⟩ := backward cert.workers.lookup pair (cert.holds left inputs supply prior) first (Demand.follows (.next first rest))
    cases rel with
    | later path pair =>
      obtain ⟨_,ran,eq⟩ := ih (path.follow (prior.next step)) pair
      exact ⟨_,.next step (path.prepend ran),eq⟩

/-- The optimized graph has the same visible ordinary returns, refusals
and unwound faults as the linked input, under a single provider relation.
This retains all argument positions and the complete final memory. -/
theorem Evidence.run (right : q.findProc? name = some b) :
    (∃ r, Provider.Execution p policy oracle (frame a args) [] mem host r final u ∧
      observed a.decl.args.length r = v) ↔
    (∃ r, Provider.Execution q policy oracle (frame b args) [] mem host r final u ∧
      observed a.decl.args.length r = v) := by
  have pair := cert.workers.entry (args := args) left right
  constructor
  · rintro ⟨r,ran,answer⟩
    obtain ⟨_,other,same⟩ := cert.transfer left inputs supply .begin pair ran
    exact ⟨_,other,same.symm.trans answer⟩
  · rintro ⟨r,ran,answer⟩
    obtain ⟨_,other,same⟩ := cert.reflect left inputs supply .begin pair ran
    exact ⟨_,other,same.trans answer⟩

end Vive.Compiler.Optimization
