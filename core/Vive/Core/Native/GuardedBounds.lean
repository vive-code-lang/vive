-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.BoundsProof
import Vive.Core.Optimize.ElementCheckProof
import Vive.Core.Optimize.Elision.StreamCalls
import Vive.Core.Native.GuardedAccess
import Vive.Core.Optimize.Elision.Guarded
import Vive.Core.Optimize.Elision.Shared
import Vive.Core.Optimize.Elision.SpineProof
import Vive.Core.Optimize.Loops.Affine.PointProof

namespace Vive.Core.Native.GuardedAccess
open Optimizer Reference
variable {pc : Nat} {w : Optimizer.Procedure}

/-- A flag can skip the check only on its fitted path. -/
def omits (active : String → Bool) : AccessBounds → Bool
  | .proved => true
  | .checked => false
  | .preflight flag => active flag

theorem selected (skip : omits active (resolve w pc op body gate).1)
    (emitted : Access.ofOp op = some a) :
    w.proc.code[pc]?.bind Access.atInstr = some a ∧
    (w.inBounds pc body ∨ ∃ g, gate = some g ∧ g.pc = pc ∧ g.flag.all active) := by
  unfold resolve at skip
  cases match_ : Elision.sameAddress w.proc pc op
  · simp [match_,omits] at skip
  refine ⟨by simpa [Elision.sameAddress,emitted] using match_,?_⟩
  cases fit : w.inBounds pc body
  · right
    cases gate with
    | none => simp [match_,fit,AccessBounds.of,omits] at skip
    | some g =>
      by_cases same : g.pc = pc
      · refine ⟨g,rfl,same,?_⟩
        cases flag : g.flag <;> simp_all [Option.filter,AccessBounds.of,omits]
      · simp [match_,fit,same,Option.filter,AccessBounds.of,omits] at skip
  · exact Or.inl rfl

theorem version_bound (v : Version w.proc) {g : GuardedAccess w.proc w.elisions.descriptors}
    (chosen : version? v pc = some g)
    (skip : omits active (resolve w pc op body (version? v pc)).1) (emitted : Access.ofOp op = some a)
    (passed : Guard.passes start v.guard) (shape : w.proc.decl.slots.length ≤ start.size)
    (path : (v.guard.scope v.region).Path w.proc policy start pc s)
    (index : readArg s a.index = .ok i) (storage : Elision.Storage s a.owner a.kind n) :
    i.toNat + a.width ≤ n := by
  have used : v.unchecked pc := by unfold version? at chosen; split at chosen <;> first | assumption | contradiction
  exact v.unchecked_sound passed shape path used (selected skip emitted).1 index storage.extent

private theorem issued_descriptors (issued : w.elisions.Issued graph root inputs summaries) :
    Elision.Authorized graph w.elisions.descriptors.get := by
  obtain ⟨e,claims,checked,rfl,_⟩ := issued
  rw [checked]
  simp only [Elision.validate,Elision.descriptors,e.basic.bodies.property,Thunk.get]
  exact CallFrame.inferredFrom_closed _ _

open Elision.Stream (Event Step Segment frame)

/-- The actual worker selected after lowering authorizes these exact
    formal positions and exits. Provider outputs remain arbitrary. -/
theorem selected_step
    (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (worker : q ∈ (l.planWorkers reader_ kernels).workers)
    (c : Loops.Ordered.Approved q.proc r) (holds : c.supported q.elisions.descriptors)
    (event : Event l.graph policy_ supply q.proc pc s dst t) :
    Step (frame c.requires) q.proc policy_ pc s dst t :=
  event.project (issued_descriptors ((Bounds.prepared ran).selected worker)) holds

/-- A guarded ordered site receives the span together with its membership
    proof. This also binds moving cursors to the original word operand. -/
theorem stream_bound
    (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs profile opts separate imports abi = .ok l)
    (worker : q ∈ (l.planWorkers reader_ kernels).workers)
    (c : Loops.Ordered.Approved q.proc r) (holds : c.supported q.elisions.descriptors)
    (field : {s // s ∈ c.spans})
    (skip : omits active (resolve q.toProcedure field.val.pc op body (stream sites c holds field cursor_)[field.val.pc]?).1)
    (emitted : Access.ofOp op = some a)
    (shape : q.proc.decl.slots.length ≤ init.size) (start : Elision.Entered q.proc r.header (Loops.Ordered.members r) policy init)
    (passed : Elision.Stream.Guarded c.guards init)
    (control : readArg init (.reg c.trip.counter) = .ok x) (stop : readArg init c.trip.limit = .ok z)
    (base : readArg init field.val.base = .ok b)
    (counted : c.trip.count? x.toNat z.toNat = some count) (gate : c.fit.passes init z.toNat count)
    (path : Segment (Event l.graph policy supply q.proc) (Loops.Ordered.members r) r.header init j field.val.pc s)
    (index : readArg s a.index = .ok value) (storage : Elision.Storage s a.owner a.kind n) :
    j < count ∧ value = field.val.cursor b j ∧ value.toNat + a.width ≤ n := by
  have actual := c.access (Array.mem_toList_iff.mpr field.property) (Access.inStream _ (selected skip emitted).1)
    shape start passed control stop base counted gate (path.map (selected_step ran worker c holds)) index
  refine ⟨actual.1,UInt64.toNat_inj.mp ?_,by simpa only [storage.extent] using actual.2.2⟩
  exact Int.ofNat.inj (actual.2.1.trans (field.val.cursor_address b j).symm)


/-- For a typed slice the ordered byte/element preflight proves
    residency at the requested ordinal, including through arbitrary
    loop steps and returning calls. -/
theorem stream_borrow
    (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs profile opts separate imports abi = .ok l)
    (worker : q ∈ (l.planWorkers reader_ kernels).workers)
    (c : Loops.Ordered.Approved q.proc r) (holds : c.supported q.elisions.descriptors)
    (field : {s // s ∈ c.spans})
    (used : lends q.proc field.val.pc owner idx (stream sites c holds field cursor_)[field.val.pc]?)
    (shape : q.proc.decl.slots.length ≤ init.size) (start : Elision.Entered q.proc r.header (Loops.Ordered.members r) policy init)
    (passed : Elision.Stream.Guarded c.guards init)
    (control : readArg init (.reg c.trip.counter) = .ok x) (stop : readArg init c.trip.limit = .ok z)
    (base : readArg init field.val.base = .ok b)
    (counted : c.trip.count? x.toNat z.toNat = some count) (gate : c.fit.passes init z.toNat count)
    (path : Segment (Event l.graph policy supply q.proc) (Loops.Ordered.members r) r.header init j field.val.pc s)
    (view : liveAt s owner = .ok (.slice xs first last)) (top : last ≤ xs.size)
    (read : readArg s idx = .ok k) (raw : runOp policy s m (.borrowCell dst owner idx) = .ok out) :
    out.ok := by
  have site : Access.streamAt q.proc field.val.pc = some ⟨.host,owner,idx,1⟩ :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp used).2
  have found := c.access (Array.mem_toList_iff.mpr field.property) site shape start passed control stop base counted gate
    (path.map (selected_step ran worker c holds)) read
  have size := (Elision.Storage.host view).extent
  have fits : k.toNat + 1 ≤ Elision.extent s owner := found.2.2
  exact ElementCheck.borrow_of_in_bounds raw view read top (by omega)

theorem lap_sites (loop : CountedAccess.Loop p stored) {g : GuardedAccess p known} (hit : (lap loop)[pc]? = some g) :
    (∃ field ∈ loop.fields, field.pc = pc) ∨ (∃ rows, loop.rows = some rows ∧ pc ∈ rows.reads) := by
  have mem : pc ∈ lap (known := known) loop := by
    by_cases h : pc ∈ lap (known := known) loop
    · exact h
    rw [Std.HashMap.getElem?_eq_none h] at hit
    contradiction
  simp [lap,reads,Std.HashMap.mem_ofList,List.contains_iff_mem,List.mem_map,List.mem_flatMap] at mem
  exact mem

theorem lap_bound (loop : CountedAccess.Loop w.proc stored) {g : GuardedAccess w.proc w.elisions.descriptors}
    (hit : (lap loop)[pc]? = some g)
    (skip : omits check (resolve w pc op body (lap loop)[pc]?).1) (emitted : Access.ofOp op = some a)
    (spine : Loops.Spine.read? w.proc region = some loop.toSpine)
    (visit : Analysis.Visit (RawStep w.proc policy) start loop.head init)
    (shape : w.proc.decl.slots.length ≤ init.size) (stop : readArg init loop.limit = .ok n)
    (control : readArg init (.reg loop.index) = .ok i) (active : i.toNat < n.toNat)
    (fields : ∀ f ∈ loop.fields, f.need.Satisfied init (n.toNat-i.toNat))
    (rows : ∀ row, loop.rows = some row → ∀ need ∈ row.needs, need.passes n.toNat init)
    (laps : CountedAccess.Laps loop policy init j current) (test : loop.active current)
    (atPC : loop.body[k]? = some pc) (before : Loops.Runs w.proc policy pc (loop.body.take k) current s)
    (index : readArg s a.index = .ok x) (storage : Elision.Storage s a.owner a.kind size) :
    x.toNat + a.width ≤ size := by
  have site := (selected skip emitted).1
  obtain ⟨path,within⟩ := Loops.completed_spine visit laps test atPC before
  rcases lap_sites loop hit with ⟨f,member,rfl⟩|⟨r,picked,used⟩
  · have fit := fields f member
    rw [Loops.Spine.distinct spine atPC f.atPC] at before
    have code : w.proc.code[f.pc]?.bind Access.atInstr = some ⟨.bytes,f.view,f.index,f.layout.bytes⟩ := by
      cases f.source <;> rename_i loc <;> rw [loc] <;> rfl
    cases Option.some.inj (code.symm.trans site)
    have room := CountedAccess.Field.on_visit loop f path laps test before control stop active fit index
    have measure := storage.header rfl
    simpa only [measure] using room
  · exact IndexedRows.Plan.bound loop picked used site shape stop (rows r picked) (within r) index storage


open Loops.Affine (Approved)
open Loops.Affine.Point (Guarded Coordinates rowAt columnAxis Visited events At program)

/-- The renderer and verifier consume the same point, including the setup
    before the column and any number of nested reduction iterations. -/
theorem point_bound (plan : Approved w.proc) (u : Coordinates)
    (skip : omits active (resolve w pc op body (point plan)[pc]?).1) (emitted : Access.ofOp op = some a)
    (gate : Guarded plan.toRegion start rows cols) (member : stage ∈ plan.stages.toList)
    (shape : w.proc.decl.slots.length ≤ start.size) (i : rowAt stage u < rows) (j : (u (columnAxis stage)).toNat < cols)
    (past : Visited w.proc policy (events plan.toRegion) start s)
    (path : At w.proc policy stage u (program stage) s pc t)
    (index : readArg t a.index = .ok x) (storage : Elision.Storage t a.owner a.kind size) :
    x.toNat + a.width ≤ size := by
  rw [← storage.extent]
  exact Loops.Affine.Point.point_bound plan gate member shape i j past path (selected skip emitted).1 index

/-- Any accepted logical read also places the physical load used by the
    byte renderer entirely inside the descriptor. -/
theorem read_bound (w : Optimizer.Procedure) (layout : ByteLayout)
    (logical : offset + layout.bytes ≤ size) :
    let physical := w.readField pc layout
    offset + physical.offset + physical.layout.bytes ≤ size := by
  dsimp only [Optimizer.Procedure.readField]
  split
  · simpa only [BitDemand.Footprint.full, Nat.add_zero] using logical
  · have := w.bitDemand.read_within pc layout
    omega


/-- If the independent worker table does not cover a shared site, every
    omission uses the flag established on its latest external entry. -/
theorem shared_bound
    (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs profile opts separate imports abi = .ok l)
    (worker : q ∈ (l.planWorkers reader_ kernels).workers)
    (c : Loops.Ordered.Shared q.proc r) (holds : c.supported q.elisions.descriptors)
    (field : {s // s ∈ c.spans})
    (skip : omits active (resolve q.toProcedure field.val.pc op body
      (shared sites c holds field)[field.val.pc]?).1)
    (address : Access.ofOp op = some a) (shape : q.proc.decl.slots.length ≤ start.size)
    (path : c.Flag (Event l.graph policy supply q.proc) start field.val.pc s (active (spanFlag r.header)))
    (index : readArg s a.index = .ok i) (storage : Elision.Storage s a.owner a.kind size) :
    q.inBounds field.val.pc body = true ∨ i.toNat + a.width ≤ size := by
  obtain ⟨site,ordinary | ⟨flag,picked,_,on⟩⟩ := selected skip address
  · exact .inl ordinary
  right
  simp only [shared,Std.HashMap.getElem?_insert_self,Option.some.injEq] at picked
  subst flag
  change active (spanFlag r.header) = true at on
  rw [on] at path
  simpa [storage.extent] using c.safe (Array.mem_toList_iff.mpr field.property) shape (path.map (selected_step ran worker c.toApproved holds)) site index


private theorem flagged {flag : Option String} (origin : Origin p known pc flag cursor_) (some_ : flag.isSome) : cursor_ = none := by
  cases origin <;> first | contradiction | rfl

/-- A changed cursor always comes from an active guarded origin.
    A dormant flag can remove a check only through the worker's own table,
    and cannot replace the original operand. -/
theorem authorization (skip : omits active (resolve w pc op body gate).1) (emitted : Access.ofOp op = some a) :
    w.proc.code[pc]?.bind Access.atInstr = some a ∧
    (((resolve w pc op body none).1 = .proved ∧ (resolve w pc op body gate).2 = none) ∨
      ∃ g, gate = some g ∧ g.pc = pc ∧ g.flag.all active ∧
        Origin w.proc w.elisions.descriptors pc g.flag (resolve w pc op body gate).2) := by
  obtain ⟨site,used⟩ := selected skip emitted
  have same : Elision.sameAddress w.proc pc op := by simp [Elision.sameAddress,emitted,site]
  refine ⟨site,?_⟩
  by_cases hit : ∃ g, gate = some g ∧ g.pc = pc ∧ g.flag.all active
  · obtain ⟨g,rfl,rfl,enabled⟩ := hit
    right
    exact ⟨g,rfl,rfl,enabled,by simpa [resolve,same,Option.filter] using g.origin⟩
  · left
    have fit := used.resolve_right hit
    refine ⟨by simp [resolve,same,AccessBounds.of,fit],?_⟩
    cases gate with
    | none => simp [resolve,same]
    | some g =>
      by_cases pc_ : g.pc = pc
      · have marked : g.flag.isSome := by
          cases flag_ : g.flag
          · exact False.elim (hit ⟨g,rfl,pc_,by simp [flag_]⟩)
          · rfl
        simp [resolve,same,Option.filter,pc_,flagged g.origin marked]
      · simp [resolve,same,Option.filter,pc_]

end Vive.Core.Native.GuardedAccess
