-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision
import Vive.Core.Optimize.Elision.Walk
import Vive.Core.Preservation
import Vive.Core.Optimize.ReturnBoundsProof
import Vive.Core.Optimize.Loops.IncomingProof
import Vive.Core.FixedGroups.PreflightBounds
import Vive.Core.CopyBytes.Access
import Vive.Core.WindowReference
import Vive.Core.ConservedReference
import Vive.Core.StoredWordBounds

namespace Vive.Core.Optimizer.Elision
open Reference Vive.Analysis
variable {start : Slots}

private theorem addresses_discovered (graph : Checked) (roots : List CallFrame.Formal) :
    ∃ order, CallFrame.discovery (addressBodies (CallFrame.bodies graph)) roots = .ok order := by
  apply CallFrame.discoverable _ _ (graph.procs.map fun p => addressCode p.code)
  intro name code hit
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨q,at_,rfl⟩ := CallFrame.body_of found
  exact List.mem_map.mpr ⟨q,List.mem_of_find?_eq_some at_,rfl⟩

/-- A grouped claim agrees with a single solve over any batch requesting the same formal. -/
theorem Frames.claim_eq (asked : CallFrame.formal k ∈ request ()) (other : CallFrame.formal k ∈ roots) :
    ((Frames.infer (CallFrame.bodies graph) inputs request).payload k.1).contains k =
      (CallFrame.inferFrom (addressBodies (CallFrame.bodies graph)) roots).contains k := by
  rw [Frames.payload_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [← Std.HashSet.mem_iff_contains]
  apply CallFrame.inferFrom_agrees (addresses_discovered graph _) (addresses_discovered graph _)
  · exact .root (List.mem_filter.mpr ⟨asked,by simp [CallFrame.formal]⟩)
  · exact .root other

/-- Each requested claim agrees with the one obtained by analyzing this worker alone. -/
theorem AddressPlan.claim_eq (site : p ∈ graph.procs) (indexed : p.code.any (fun ins => (Access.atInstr ins).isSome))
    (asked : CallFrame.formal k ∈ Frames.requests inputs p) :
    ((AddressPlan.indexed graph inputs).frames.payload k.1).contains k =
      ((Frames.prepare (CallFrame.bodies graph) inputs p).payload k.1).contains k := by
  simp only [AddressPlan.indexed,AddressPlan.prepare,Frames.prepare]
  rw [Frames.claim_eq (request := fun _ => Frames.requests inputs p) asked asked]
  apply Frames.claim_eq _ asked
  exact List.mem_flatMap.mpr ⟨p,site,by simpa only [indexed,if_true] using asked⟩

/-- Sharing the plan preserves the complete write list for either exit of
    a call in an indexed worker, including every aliased argument. -/
theorem AddressPlan.callWrites_eq (site : p ∈ graph.procs) (indexed : p.code.any (fun ins => (Access.atInstr ins).isSome))
    (call : (.step (.call name types args windows) success refusal : Instr) ∈ p.code.toList) :
    (AddressPlan.indexed graph inputs).frames.callWrites name args windows ok =
      (Frames.prepare (CallFrame.bodies graph) inputs p).callWrites name args windows ok := by
  rw [Frames.callWrites_eq _ types,Frames.callWrites_eq _ types]
  apply List.filter_congr
  intro slot member
  change slot ∈ inputs.writes name args at member
  have same (j) (pair : (slot,j) ∈ args.zipIdx) :
      ((AddressPlan.indexed graph inputs).frames.payload name).contains (name,j,ok) =
        ((Frames.prepare (CallFrame.bodies graph) inputs p).payload name).contains (name,j,ok) := by
    apply AddressPlan.claim_eq site indexed
    change (name,j) ∈ Frames.requests inputs p
    exact CallFrame.forwardsWith_iff.mpr ⟨_,_,_,_,_,_,call,pair,by simp [member]⟩
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp only [addressKept,addressOp,CallFrame.keeps,Analysis.Indexed.all,List.all_eq_true]
  apply forall_congr'
  rintro ⟨a,j⟩
  apply imp_congr_right
  intro pair
  by_cases hit : a = slot
  · subst a
    simp only [same _ pair]
  · simp [hit]

theorem Table.witness (t : Table w) (hit : t.at pc body = true) :
    ∃ e : Evidence w, ∃ a why, (w.proc.code[pc]?.bind Access.atInstr) = some a ∧
    t.data[pc]? = some why ∧ why.admits body = true ∧ e.supports pc a why = true := by
  unfold Table.at at hit
  cases row : t.data[pc]? with
  | none => simp [row] at hit
  | some why =>
    simp only [row,Option.any_some] at hit
    have known : why ≠ .unknown := by intro h; simp [h,BoundsAt.admits] at hit
    obtain ⟨e,checked⟩ := t.checked
    have accepts := checked pc why row known
    unfold Evidence.accepts at accepts
    cases source : w.proc.code[pc]?.bind Access.atInstr with
    | none => simp only [source,Option.any_none,Bool.false_eq_true] at accepts
    | some a => exact ⟨e,a,why,rfl,rfl,hit,by simpa only [source,Option.any_some] using accepts⟩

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

/-- The native index is in elements of this exact reference descriptor.
    In particular, octet slices and byte views have different headers. -/
inductive Storage (s : Slots) (owner : Nat) : StorageKind → Nat → Prop where
  | words (get : readWords s owner = .ok xs) : Storage s owner .words xs.size
  | bytes (get : liveAt s owner = .ok (.byteView v)) : Storage s owner .bytes v.length
  | octets (get : liveAt s owner = .ok (.slice xs first stop)) : Storage s owner .octets (stop-first)
  | host (get : liveAt s owner = .ok (.slice xs first stop)) : Storage s owner .host (stop-first)

theorem Storage.length (view : Storage s owner kind n) : readLength s owner = .ok n := by
  cases view with
  | words get => exact readLength_of_readWords get
  | bytes get | octets get | host get => simp [readLength,get,bind,Except.bind,pure,Except.pure]

theorem Storage.header (view : Storage s owner kind n) (has : kind.hasHeader) :
    Range.extent s owner = n := by
  cases view with
  | words get => exact Range.extent_words get
  | bytes get => simp [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,get,Except.toOption]
  | octets _ | host _ => contradiction

theorem Storage.extent (view : Storage s owner kind n) : Elision.extent s owner = n := by
  simp only [Elision.extent,Loops.Incoming.length,view.length,Except.toOption,Option.getD_some]
  split <;> try rfl
  all_goals
    rename_i hit
    cases view with
    | words get => simp only [readWords,liveAt,hit,bind,Except.bind] at get; contradiction
    | bytes get | octets get | host get => simp only [liveAt,hit] at get; cases get

theorem Storage.words? (view : Storage s owner kind n) (words : kind = .words) :
    ∃ xs, readWords s owner = .ok xs ∧ xs.size = n := by
  cases view with
  | words get => exact ⟨_,get,rfl⟩
  | bytes _ | octets _ | host _ => contradiction

theorem probe_bound (e : Evidence w) (hit : e.supports pc a .window = true)
    (shape : start.size = w.proc.decl.slots.length) (path : Analysis.Visit (RawStep w.proc policy) start pc s)
    (index : readArg s a.index = .ok v) (words : readWords s a.owner = .ok cells) :
    v.toNat + a.width ≤ cells.size := by
  obtain ⟨size,selected⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨window,_,checked⟩ := option_hit selected
  have width := beq_iff_eq.mp (Bool.and_eq_true_iff.mp size).2
  have h := window.reference_read_in_bounds shape path checked words index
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
    (rootLookup : e.graph.procs.find? (·.decl.name == e.extents.root) = some root)
    (input : ReturnBounds.InputEvidence e.graph e.inputs)
    (read : readLength s a.owner = .ok length)
    (index : readArg s a.index = .ok v) : v.toNat + a.width ≤ length := by
  obtain ⟨n,seen,check⟩ := option_hit (Bool.and_eq_true_iff.mp hit).2
  obtain ⟨cap,upper,fit⟩ := option_hit check
  obtain ⟨_,verified⟩ := e.extents.checked
  have name := beq_iff_eq.mp (List.find?_some (p := fun q : CheckedProc => q.decl.name == e.extents.root) rootLookup)
  rw [← name] at verified rootLookup
  have lower := Loops.Incoming.valid_at input rootLookup reach verified seen
  simp only [Loops.Incoming.length,read,Except.toOption,Option.getD_some] at lower
  exact Nat.le_trans (Nat.add_le_add_right (e.stored.upper_bound reach upper index) _)
    (Nat.le_trans (of_decide_eq_true fit) lower)

/-- Both producers discharge every entering and cyclic edge of the
    checked worker. Neither depends on an assumed SSA or loop simulation. -/
theorem simplified_bound (e : Evidence w) (which : why = .simplified ∨ why = .entry)
    (hit : e.supports pc a why = true) (site : w.proc.code[pc]?.bind Access.atInstr = some a)
    (input : ReturnBounds.InputEvidence e.graph e.inputs)
    (path : History e.graph policy w.proc start pc s) (shape : w.proc.decl.slots.length ≤ start.size)
    (index : readArg s a.index = .ok v) (size : extent s a.owner = n) :
    v.toNat + a.width ≤ n := by
  have kept : Frames.Valid e.graph e.basic.frames := by
    obtain ⟨_,issued⟩ := e.basic.origin
    rw [issued]; exact Frames.valid input
  obtain ⟨cert,fit⟩ : ∃ c : Certificate w.proc e.basic.frames {}, c.admits pc a := by
    rcases which with rfl | rfl
    · exact e.basic.sites.get.checked pc a hit site
    · exact e.entries.checked pc a hit site
  exact cert.access kept path shape fit index size


/-- Each copied worker runs under the dispatch predicate for that body. -/
def dispatched (w : CallBounds.Worker) (s : Slots) : Body → Prop
  | .ordinary => True
  | .guarded => w.ranges.guardsHold s
  | .full => ∃ full, w.stores = some full ∧ full.config.guardsHold w.ranges.guards s

theorem dispatched.ranges (gate : dispatched w s body) (hot : body ≠ .ordinary) :
    w.ranges.guardsHold s := by
  cases body with
  | ordinary => contradiction
  | guarded => exact gate
  | full =>
    obtain ⟨full,_,fit⟩ := gate
    exact full.input_guards fit

/-- Intraprocedural certificates need no information about the returned
    formals, including after provider calls and scheduler refusal. -/
private theorem scalar_bound {why : BoundsAt} (e : Evidence w) (mode : why.admits body) (hit : e.supports pc a why)
    (which : why = .difference ∨ why = .range ∨ why = .guardedRange ∨ why = .preflight ∨
      why = .window ∨ why = .fullStore)
    (gate : dispatched w start body) (shape : start.size = w.proc.decl.slots.length)
    (path : Analysis.Visit (RawStep w.proc policy) start pc s)
    (index : readArg s a.index = .ok v) (storage : Storage s a.owner a.kind n) :
    v.toNat + a.width ≤ n := by
  have length := storage.length
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl
  · have h := (Bool.and_eq_true_iff.mp hit).2
    cases idx : a.index with
    | lit k =>
      rw [idx] at index h
      cases index
      simpa [GapPlan.values,GapPlan.extent,length,Except.toOption] using
        e.gaps.gap_on_visit path (show e.gaps.proveGap pc (.extent a.owner) .zero (v.toNat + a.width) = true from h)
    | reg i =>
      rw [idx] at index h
      simpa [GapPlan.values,Range.seen index,GapPlan.extent,length,Except.toOption] using
        e.gaps.gap_on_visit path (show e.gaps.proveGap pc (.extent a.owner) (.word i) a.width = true from h)
  · obtain ⟨size,bound⟩ := Bool.and_eq_true_iff.mp hit
    have header := storage.header (Bool.and_eq_true_iff.mp size).1
    have width := beq_iff_eq.mp (Bool.and_eq_true_iff.mp size).2
    have h := w.ranges.reference_bound (by simp) path bound index
    omega
  · obtain ⟨size,bound⟩ := Bool.and_eq_true_iff.mp hit
    have header := storage.header (Bool.and_eq_true_iff.mp size).1
    have width := beq_iff_eq.mp (Bool.and_eq_true_iff.mp size).2
    have hot : body ≠ .ordinary := by intro cold; simp [cold,BoundsAt.admits] at mode
    have h := w.ranges.reference_bound (fun _ => gate.ranges hot) path bound index
    omega
  · cases idx : a.index with
    | lit k => simp [Evidence.supports,idx] at hit
    | reg i =>
      simp only [Evidence.supports,idx,Bool.and_eq_true] at hit
      obtain ⟨field,_,checked⟩ := List.any_eq_true.mp hit.2
      rw [idx] at index
      have header := storage.header (by rw [of_decide_eq_true hit.1]; rfl)
      simpa [header] using field.bound_on_visit shape path checked index

  ·
    have word := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).1
    obtain ⟨cells,view,rfl⟩ := storage.words? word
    exact probe_bound e hit shape path index view
  ·
    simp only [Evidence.supports,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
    obtain ⟨full,source,accepted⟩ := option_hit hit.2
    have ok : body = .full := by cases body <;> simp_all [BoundsAt.admits]
    rw [ok] at gate
    obtain ⟨_,stores,fit⟩ := gate
    cases Option.some.inj (source.symm.trans stores)
    have h := full.reference_bound fit path accepted index
    have measured := storage.header (by rw [hit.1.1.1]; rfl)
    have width := hit.1.1.2
    omega

/-- All producers use the logical width of the actual access. The incoming
    path is needed for the caller-derived minimum. The per-invocation trace
    connects guarded entries to this precise frame. -/
theorem reference_bound (e : Evidence w) (used : (validate e claims).at pc body = true)
    (matching : sameAddress w.proc pc op = true) (emitted : Access.ofOp op = some a)
    (published : ReturnBounds.Issued e.graph e.summary.returned e.inputs)
    (kept : ReturnBounds.InputEvidence e.graph e.inputs)
    (rootLookup : e.graph.procs.find? (·.decl.name == e.extents.root) = some root)
    (reach : Reachable e.graph policy root args initial w.proc pc s)
    (gate : dispatched w start body) (shape : start.size = w.proc.decl.slots.length)
    (path : History e.graph policy w.proc start pc s)
    (index : readArg s a.index = .ok v) (storage : Storage s a.owner a.kind n) :
    v.toNat + a.width ≤ n := by
  obtain ⟨why,found,_⟩ := option_hit used
  obtain ⟨mode,site,hit⟩ := emitted_site e found used matching emitted
  cases why with
  | unknown => cases body <;> contradiction
  | simplified => exact simplified_bound e (.inl rfl) hit site kept path (Nat.le_of_eq shape.symm) index storage.extent
  | entry => exact simplified_bound e (.inr rfl) hit site kept path (Nat.le_of_eq shape.symm) index storage.extent
  | returned =>
    obtain ⟨c,_,checked⟩ := option_hit hit
    exact c.in_bounds published kept path checked index storage.length
  | callWindow => exact incoming_bound e hit reach rootLookup kept storage.length index
  | window | fullStore | preflight | range | guardedRange | difference =>
    exact scalar_bound e mode hit (by simp) gate shape path.toRaw index storage

theorem provider_bound (e : Evidence w) (used : (validate e claims).at pc body = true)
    (matching : sameAddress w.proc pc op = true) (emitted : Access.ofOp op = some a)
    (published : ReturnBounds.Issued e.graph e.summary.returned e.inputs)
    (kept : InputPlan.Held e.graph e.inputs (ReturnBounds.Supply e.inputs e.summary.returned))
    (rootLookup : e.graph.procs.find? (·.decl.name == e.extents.root) = some root)
    (saved : Provider.Arrival e.graph policy (ReturnBounds.Supply e.inputs e.summary.returned) root initial w.proc start)
    (gate : dispatched w start body) (shape : start.size = w.proc.decl.slots.length)
    (path : Provider.History e.graph policy (ReturnBounds.Supply e.inputs e.summary.returned) w.proc start pc s)
    (index : readArg s a.index = .ok v) (storage : Storage s a.owner a.kind n) :
    v.toNat + a.width ≤ n := by
  obtain ⟨why,found,_⟩ := option_hit used
  obtain ⟨mode,site,hit⟩ := emitted_site e found used matching emitted
  have checked_ (t : Sites w.proc e.basic.frames) (use_ : t.pcs.contains pc) : v.toNat + a.width ≤ n := by
    obtain ⟨proof,fit⟩ := t.checked pc a use_ site
    have input : Frames.Supplied e.graph e.basic.frames (ReturnBounds.Supply e.inputs e.summary.returned) := by
      obtain ⟨_,issued⟩ := e.basic.origin
      rw [issued]; exact ⟨kept,Frames.authorized⟩
    exact proof.safe_at (proof.supplied input path (Nat.le_of_eq shape.symm)) fit index storage.extent
  cases why with
  | unknown => cases body <;> contradiction
  | simplified => exact checked_ e.basic.sites.get hit
  | entry => exact checked_ e.entries hit
  | returned =>
    obtain ⟨c,_,checked⟩ := option_hit hit
    exact c.with_provider published kept path checked index storage.length
  | callWindow =>
    obtain ⟨low,seen,check⟩ := option_hit (Bool.and_eq_true_iff.mp hit).2
    obtain ⟨cap,upper,fit⟩ := option_hit check
    obtain ⟨_,verified⟩ := e.extents.checked
    have name := List.find?_some rootLookup
    simp only [beq_iff_eq] at name
    rw [← name] at verified rootLookup
    have lower := Loops.Incoming.valid_provider kept rootLookup saved path verified seen
    simp only [Loops.Incoming.length,storage.length,Except.toOption,Option.getD_some] at lower
    exact Nat.le_trans (Nat.add_le_add_right (e.stored.upper_on_visit path.toRaw upper index) _)
      (Nat.le_trans (of_decide_eq_true fit) lower)
  | window | fullStore | preflight | range | guardedRange | difference =>
    exact scalar_bound e mode hit (by simp) gate shape path.toRaw index storage

/-- The unchecked load and the reference primitive write the same word,
    preserve memory and take the success edge. -/
theorem byte_load (e : Evidence w)
    (used : (validate e claims).at pc body = true)
    (matching : sameAddress w.proc pc (.byteLoad dst owner arg layout) = true)
    (published : ReturnBounds.Issued e.graph e.summary.returned e.inputs)
    (kept : ReturnBounds.InputEvidence e.graph e.inputs)
    (rootLookup : e.graph.procs.find? (·.decl.name == e.extents.root) = some root)
    (reach : Reachable e.graph policy root args initial w.proc pc s)
    (gate : dispatched w start body)
    (shape : start.size = w.proc.decl.slots.length)
    (path : History e.graph policy w.proc start pc s)
    (view : liveAt s owner = .ok (.byteView bytes)) (index : readArg s arg = .ok v) :
    runOp policy s mem (.byteLoad dst owner arg layout) =
      .ok ⟨true,s.set! dst (some (.word (bytes.wordAt mem v.toNat layout))),mem⟩ := by
  have fit : v.toNat + layout.bytes ≤ bytes.length :=
    reference_bound (a := ⟨.bytes,owner,arg,layout.bytes⟩) e used matching rfl published kept rootLookup reach gate shape path index (.bytes view)
  have read : readByteView s owner = .ok bytes := by simp [readByteView,view,bind,Except.bind,pure,Except.pure]
  exact EqualFields.run_field read index fit

end Vive.Core.Optimizer.Elision
