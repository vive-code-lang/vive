-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Cells.Response
import Vive.Compiler.Correspondence.ObservedActions

/-! The input of the indexed operation is either its direct carrier
    at use, or the value captured after evaluating the enclosing
    expression, before the potentially editing subscript. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Cells
open Core Reference
open Frame.Order (Visit Event Phases Projected)
variable {x : Query} {l : Layout} {c : Command} {q : CheckedProc} {p : Frame.Order.Program}
  {initial slots : Slots} {seen : Nat → Visit}

def Layout.sample (l : Layout) (x : Query) := if x.snapshot then l.index.first else l.pc

theorem Layout.held (l : Layout) : l.phases.Marker l.index.first :=
  Phases.Marker.ready (xs:=l.phases) (x:=⟨l.first,l.index.first⟩) (List.mem_cons_self ..)

theorem Layout.ready (l : Layout) : l.phases.Marker l.pc :=
  Phases.Marker.ready (xs:=l.phases) (x:=⟨l.index.first,l.pc⟩) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem Layout.marked (x : Query) (l : Layout) : l.phases.Marker (l.sample x) := by
  unfold sample
  split
  · exact l.held
  · exact l.ready

def Layout.receiver (l : Layout) (x : Query) (seen : Nat → Visit) := liveAt (seen (l.sample x)).slots l.src

structure History (x : Query) (l : Layout) (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy)
    (initial slots : Slots) (events : List Event) (seen : Nat → Visit) : Prop where
  stages : l.phases.Samples p q policy initial slots events seen
  before : l.receiver x seen = liveAt slots l.src

theorem Prepared.history (ok : Prepared x p q l) (size : initial.size = q.decl.slots.length)
    (past : Projected p q policy initial l.pc slots events) :
    ∃ seen, History x l p q policy initial slots events seen := by
  obtain ⟨seen,record,stages⟩ := ok.order.samples past
  refine ⟨seen,stages,?_⟩
  unfold Layout.receiver Layout.sample
  split
  · rename_i saved
    have have_ := ok.fixed saved
    rw [size] at record
    have same := (record.at_ _ have_.point ⟨have_.le,Nat.le_refl _⟩).2.2
    change l.captured.point.value l.captured.stop slots = l.captured.point.value l.captured.start _ at same
    rw [have_.atLast,l.captured.atFirst] at same
    exact same.symm
  · have active : seen l.pc = ⟨slots,events⟩ := stages.current l.ready
    rw [active]

def Loaded (x : Query) (l : Layout) (c : Command) (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy)
    (pc : Nat) (slots : Slots) (m : Memory) (seen : Nat → Visit) :=
  ∃ root i, l.receiver x seen = .ok root ∧ readArg (seen l.pc).slots l.index.value = .ok i ∧
    Response c l p.graph q policy pc slots m root i

theorem History.loaded (time : History x l p q policy initial slots events seen)
    (code : Code x.kind p.graph q l pc c) (active : Views.Seen q policy pc slots)
    (backed : ObjectCodec.Current p.graph ⟨q,pc,slots⟩ m)
    (fits : FrameOccupancy.Composition.Matches p.graph.records args
      (FrameOccupancy.Composition.factsAt p.graph.records q.decl (states p.graph q) pc) slots) :
    Loaded x l c p q policy pc slots m seen := by
  have now : seen l.pc = ⟨slots,events⟩ := time.stages.current l.ready
  unfold Loaded
  rw [time.before,now]
  exact code.run active backed fits

/-- With a snapshot the parent value comes from an actual serial
    visit at the point between the enclosing lookup and the index
    evaluation. Its slot and the current input slot have equal reads. -/
theorem History.snapshot {entry root : Frame.Order.Serial.Entry σ}
    (time : History x l p entry.proc policy (entrySlots entry.proc entry.args) slots events seen)
    (earlier : x.snapshot)
    (active : Frame.Order.Serial.Activation p.graph policy oracle entry pc slots events mem host)
    (saved : Frame.Order.Serial.Stack p.graph policy oracle root entry ks) :
    let prior := seen l.index.first
    liveAt prior.slots l.src = liveAt slots l.src ∧ ∃ at_ before state rest,
      Provider.Prefix p.graph policy oracle root.proc root.args root.mem root.host ⟨entry.proc,at_,prior.slots⟩ ks before state ∧
      events = prior.events ++ rest ∧ Frame.Order.Effects p.graph policy oracle prior.events entry.mem entry.host before state ∧
      Frame.Order.Effects p.graph policy oracle rest before state mem host := by
  obtain ⟨prior,pref⟩ := time.stages.at_ _ l.held
  exact ⟨by simpa [Layout.receiver,Layout.sample,earlier] using time.before,active.earlier saved prior pref⟩

theorem Loaded.array (result : Loaded x l c p q policy pc slots m seen)
    (original : l.receiver x seen = .ok (.record fields)) (pos : readArg (seen l.pc).slots l.index.value = .ok i)
    (shape : c.method = .resident loan) :
    (∀ item, fields[i.toNat]? = some item → c.received l p.graph q policy pc slots m item) ∧
      (fields.length ≤ i.toNat → c.declined p.graph q policy pc slots m) := by
  obtain ⟨_,_,carrier,idx,got⟩ := result
  cases Except.ok.inj (carrier.symm.trans original)
  cases Except.ok.inj (idx.symm.trans pos)
  constructor
  · intro item hit
    apply got.read
    rw [shape]
    exact hit
  · intro high
    apply got.refusal
    rw [shape]
    rintro ⟨_,inside⟩
    have := (List.getElem?_eq_some_iff.mp inside).1
    omega

end Vive.Compiler.Correspondence.Framed.Indexed.Cells
