-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision
import Vive.Core.Optimize.ReturnBoundsProof
import Vive.Core.FixedGroups.PreflightBounds
import Vive.Core.WindowReference
import Vive.Core.ConservedReference
import Vive.Core.StoredWordBounds

namespace Vive.Core.Optimizer.Elision
open Reference Vive.Analysis
variable {start : Slots}

/-- The address queried by the emitter belongs to the same instruction
    whose certificate survived validation. -/
theorem emitted_site (e : Evidence w) (found : (validate e claims).data[pc]? = some why)
    (used : (validate e claims).at pc body = true)
    (matching : sameAddress w.proc pc op = true) (emitted : Access.ofOp op = some a) :
    why.admits body = true ∧ w.proc.code[pc]?.bind Access.atInstr = some a ∧ e.supports pc a why = true := by
  have mode : why.admits body = true := by simpa [Table.at,found] using used
  have site : w.proc.code[pc]?.bind Access.atInstr = some a := by simpa [sameAddress,emitted] using matching
  have hit := accepted e claims found (by intro h; simp [h,BoundsAt.admits] at mode)
  exact ⟨mode,site,by simpa [Evidence.accepts,site] using hit⟩

private theorem option_hit {x : Option α} (hit : x.any f = true) : ∃ a, x = some a ∧ f a = true := by
  cases x <;> simp_all

/-- These checks use reference frame observations. The guarded range needs
    the caller's actual worker-entry gates, even on the full-store path. -/
theorem reference_bound (e : Evidence w) (found : (validate e claims).data[pc]? = some why)
    (used : (validate e claims).at pc body = true)
    (matching : sameAddress w.proc pc op = true) (emitted : Access.ofOp op = some a)
    (which : why = .returned ∨ why = .difference ∨ why = .range ∨ why = .guardedRange ∨ why = .preflight)
    (published : ReturnBounds.Issued e.graph e.summary.returned e.inputs)
    (kept : ReturnBounds.InputEvidence e.graph e.inputs)
    (gate : body ≠ .ordinary → w.ranges.guardsHold start)
    (shape : start.size = w.proc.decl.slots.length)
    (path : History e.graph policy w.proc start pc s)
    (index : readArg s a.index = .ok v) (length : readLength s a.owner = .ok n)
    (header : Range.extent s a.owner = n) : v.toNat + a.width ≤ n := by
  obtain ⟨mode,_,hit⟩ := emitted_site e found used matching emitted
  rcases which with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c,_,checked⟩ := option_hit hit
    exact c.in_bounds published kept path checked index length
  · have h := (Bool.and_eq_true_iff.mp hit).2
    cases idx : a.index with
    | lit k =>
      rw [idx] at index h
      cases index
      simpa [GapPlan.values,GapPlan.extent,length,Except.toOption] using
        e.gaps.gap_sound path (show e.gaps.proveGap pc (.extent a.owner) .zero (v.toNat + a.width) = true from h)
    | reg i =>
      rw [idx] at index h
      simpa [GapPlan.values,Range.seen index,GapPlan.extent,length,Except.toOption] using
        e.gaps.gap_sound path (show e.gaps.proveGap pc (.extent a.owner) (.word i) a.width = true from h)
  · obtain ⟨size,bound⟩ := Bool.and_eq_true_iff.mp hit
    have width := beq_iff_eq.mp size
    have h := w.ranges.reference_bound (by simp) path.toRaw bound index
    omega
  · obtain ⟨size,bound⟩ := Bool.and_eq_true_iff.mp hit
    have width := beq_iff_eq.mp size
    have hot : body ≠ .ordinary := by intro cold; simp [cold,BoundsAt.admits] at mode
    have h := w.ranges.reference_bound (fun _ => gate hot) path.toRaw bound index
    omega
  · cases idx : a.index with
    | lit k => simp [Evidence.supports,idx] at hit
    | reg i =>
      simp only [Evidence.supports,idx,Bool.and_eq_true] at hit
      obtain ⟨field,_,checked⟩ := List.any_eq_true.mp hit.2
      rw [idx] at index
      simpa [header] using field.reference_bound shape path checked index

/-- The unchecked load and the reference primitive write the same word,
    preserve memory and take the success edge. -/
theorem byte_load (e : Evidence w) (found : (validate e claims).data[pc]? = some why)
    (used : (validate e claims).at pc body = true)
    (matching : sameAddress w.proc pc (.byteLoad dst owner arg layout) = true)
    (which : why = .returned ∨ why = .difference ∨ why = .range ∨ why = .guardedRange ∨ why = .preflight)
    (published : ReturnBounds.Issued e.graph e.summary.returned e.inputs)
    (kept : ReturnBounds.InputEvidence e.graph e.inputs)
    (gate : body ≠ .ordinary → w.ranges.guardsHold start)
    (shape : start.size = w.proc.decl.slots.length)
    (path : History e.graph policy w.proc start pc s)
    (view : liveAt s owner = .ok (.byteView bytes)) (index : readArg s arg = .ok v) :
    runOp policy s mem (.byteLoad dst owner arg layout) =
      .ok ⟨true,s.set! dst (some (.word (bytes.wordAt mem v.toNat layout))),mem⟩ := by
  have length : readLength s owner = .ok bytes.length := by simp [readLength,view,bind,Except.bind,pure,Except.pure]
  have header : Range.extent s owner = bytes.length := by simp [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,view,Except.toOption]
  have fit : v.toNat + layout.bytes ≤ bytes.length :=
    reference_bound (a := ⟨.bytes,owner,arg,layout.bytes⟩) e found used matching rfl which published kept gate shape path index length header
  have read : readByteView s owner = .ok bytes := by simp [readByteView,view,bind,Except.bind,pure,Except.pure]
  simp [runOp,read,index,Nat.not_lt.mpr fit,bind,Except.bind,pure,Except.pure]

theorem probe_bound (e : Evidence w) (hit : e.supports pc a .window = true)
    (shape : start.size = w.proc.decl.slots.length) (path : History e.graph policy w.proc start pc s)
    (index : readArg s a.index = .ok v) (words : readWords s a.owner = .ok cells) :
    v.toNat + a.width ≤ cells.size := by
  obtain ⟨size,selected⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨window,_,checked⟩ := option_hit selected
  have width := beq_iff_eq.mp size
  have h := window.reference_read_in_bounds shape path.toRaw checked words index
  omega

theorem full_store (e : Evidence w) (hit : e.supports pc a .fullStore = true)
    (mode : BoundsAt.fullStore.admits body = true)
    (gates : ∀ plan, w.stores = some plan → body = .full → plan.config.guardsHold w.ranges.guards start)
    (path : History e.graph policy w.proc start pc s) (view : liveAt s a.owner = .ok (.owner epoch cells))
    (index : readArg s a.index = .ok v) (value : readArg s arg = .ok x) :
    runOp policy s mem (.store a.owner a.index arg) =
      .ok ⟨true,s.set! a.owner (some (.owner epoch (cells.set! v.toNat x))),mem⟩ := by
  have bodyFull : body = .full := by cases body <;> simp_all [BoundsAt.admits]
  obtain ⟨plan,source,checked⟩ := option_hit (Bool.and_eq_true_iff.mp hit).2
  exact plan.reference_store (gates plan source bodyFull) path.toRaw checked view index value

/-- The incoming extent gives a lower bound. The other half of the check
    is a fresh upper bound on the actual index in the current frame. -/
theorem incoming_bound (e : Evidence w) (hit : e.supports pc a .callWindow = true)
    (reach : Reachable e.graph policy root args initial w.proc pc s)
    (lower : ∀ n, (e.extents.rows.getD w.proc.decl.name []).lookup a.owner = some n → n ≤ length)
    (index : readArg s a.index = .ok v) : v.toNat + a.width ≤ length := by
  obtain ⟨n,min,check⟩ := option_hit (Bool.and_eq_true_iff.mp hit).2
  obtain ⟨cap,upper,fit⟩ := option_hit check
  exact Nat.le_trans (Nat.add_le_add_right (e.stored.upper_bound reach upper index) _)
    (Nat.le_trans (of_decide_eq_true fit) (lower n min))


private theorem simple_bound (p : CheckedProc) (graph : Bounds.Graph)
    (path : Visit (Bounds.Step graph) initial pc frame)
    (arg : ∃ v, a.index.eval frame = some v)
    (site : p.code[pc]?.bind Access.atInstr = some a)
    (hit : (accessBounds p graph)[pc]? = some true) :
    Bounds.InBounds frame a.owner a.index (a.width-1) := by
  obtain ⟨op,atPC,address⟩ := Option.bind_eq_some.mp site
  let sites := p.code.map Access.atInstr
  have loc : sites[pc]? = some (some a) := by simp [sites,atPC,address]
  let table := (Bounds.solve graph []).getD #[]
  let base := sites.mapIdx fun pc site => site.any fun a =>
    (table[pc]?).join.any (Bounds.proves · a.owner a.index (a.width-1))
  have fromBase (h : base[pc]? = some true) : Bounds.InBounds frame a.owner a.index (a.width-1) := by
    simp only [base,Array.getElem?_mapIdx,loc,Option.map_some,Option.any_some,Option.some.injEq] at h
    have test := Option.some.inj h
    change (table[pc]?).join.any (Bounds.proves · a.owner a.index (a.width-1)) = true at test
    obtain ⟨f,found,admit⟩ := option_hit test
    cases solved : Bounds.solve graph [] with
    | none => simp [table,solved] at found
    | some res =>
      simp only [table,solved,Option.getD_some] at found
      exact Bounds.inBounds_on_visit solved (fun _ h => by cases h) path found admit
  unfold accessBounds at hit
  dsimp only at hit
  split at hit
  · change (#[] : Array Bool)[pc]? = some true at hit
    simp at hit
  · split at hit
    · rename_i d _
      split at hit
      · rename_i cursors solved
        change (sites.mapIdx _)[pc]? = some true at hit
        rw [Array.getElem?_mapIdx,loc] at hit
        have either := Option.some.inj hit
        change (base[pc]! || (a.width == 1 && (cursors[pc]?).join.any (fun f => d.val.read f (.word a.index) (.size a.owner) == .strict))) = true at either
        simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at either
        rcases either with known | ⟨size,strict⟩
        · apply fromBase
          obtain ⟨inside,_⟩ := Array.getElem?_eq_some_iff.mp loc
          have b : pc < base.size := by simpa [base] using inside
          change base[pc]! = true at known
          simpa [b,getElem!_pos base pc b] using known
        · obtain ⟨f,found,admit⟩ := option_hit strict
          rw [size]
          exact Cursor.inBounds_on_visit solved (fun _ impossible => by simp at impossible)
            path found (beq_iff_eq.mp admit) arg
      · exact fromBase hit
    · exact fromBase hit

theorem simplified_bound (e : Evidence w) (hit : e.supports pc a .simplified = true)
    (site : w.proc.code[pc]?.bind Access.atInstr = some a)
    (path : Visit (Bounds.Step (effects w.proc e.inputs e.summary .extent)) initial pc frame)
    (arg : ∃ v, a.index.eval frame = some v) :
    Bounds.InBounds frame a.owner a.index (a.width-1) := by
  simp only [Evidence.supports,e.basic.origin,simple] at hit
  split at hit
  · apply simple_bound _ _ path arg site
    cases found : (accessBounds w.proc (effects w.proc e.inputs e.summary .extent))[pc]? <;> simp_all
  · simp at hit

end Vive.Core.Optimizer.Elision
