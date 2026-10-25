import Colang.Mobile

/-! A buffer in transit can outlive any number of intervening scheduler
    turns. Its backing stays intact until a receiver acquires or disposes it. -/
namespace Colang.Mobile

open Channel (Rights)
open Language (Typed)
open System (Row Word)

private def phase : Place → Nat
  | .held .tx => 0
  | .queued => 1
  | .held .rx => 2
  | .retired => 3

private structure Edge (g h : Store) : Prop where
  advances : phase g.place ≤ phase h.place
  enqueued : g.place = .held .tx → h.place = .queued → h.row = g.row
  inFlight : g.place = .queued →
    h.row = if h.place = .retired then g.row.kill else g.row

private theorem edge_refl (g : Store) : Edge g g :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun p => by simp [p]⟩

private theorem close_edge (g : Store) (s : Channel.Side) : Edge g (g.close s) := by
  cases p : g.place <;> (try rename_i j; cases j) <;> cases s <;>
    constructor <;> simp [Store.close, phase, p]

private theorem raw_edge (ok : (rules n).prim op t = some outs) (fit : Fits d t g)
    (ran : raw op x g e = some (.next b y h)) : Edge g h := by
  cases op with
  | send =>
    cases b with
    | false => exact (failed_send_keeps_owner ran).2 ▸ edge_refl g
    | true =>
      obtain ⟨held, rfl, _⟩ := send_moves_bank ran
      exact ⟨by simp [Store.send, phase, held], fun _ _ => rfl, by simp [held]⟩
  | recv =>
    cases b with
    | false =>
      cases active : g.ends.rx <;> cases e <;> cases p : g.place <;>
        (try rename_i j; cases j) <;> simp [raw, p, active] at ran
      all_goals obtain ⟨_, rfl⟩ := ran; exact edge_refl g
    | true =>
      obtain ⟨queued, rfl, _⟩ := recv_moves_bank ran
      exact ⟨by simp [Store.recv, phase, queued], by simp [queued], fun _ => rfl⟩
  | close s =>
    cases active : g.ends.has s <;> simp [raw, active] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact close_edge g s
  | read s i =>
    cases read : g.row.read? i <;> simp [raw, read] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact edge_refl g
  | write s i delta =>
    have own : t.owns.has s = true := by
      cases h : t.owns.has s <;> simp_all [rules]
    have held := (own_available fit own).2
    cases w : g.row.write? i (x + delta) <;> simp [raw, w] at ran
    obtain ⟨_, _, rfl⟩ := ran
    exact ⟨Nat.le_refl _, by simp [Store.replace, held], by simp [held]⟩

/-- Tracking a scheduler edge strengthens the effect observation at each turn.
    The original representation, territory split and runtime stay the same. -/
private def trackedModel (bank n : Nat) : Language.Model Rights Ctx Word Rights Store :=
  {model bank n with acts := fun d g h => Acts d g h ∧ Edge g h}

private theorem transit_laws (bank n : Nat) :
    Language.Laws (rules n) runtime (trackedModel bank n) where
  widen := fun {d s t x g} => (laws bank n).widen (d := d) (s := s) (t := t) (x := x) (g := g)
  refl := fun d g => ⟨(laws bank n).refl d g, edge_refl g⟩
  stable := fun {d t x g h} => (laws bank n).stable (d := d) (t := t) (x := x) (g := g) (h := h)
  descend := (laws bank n).descend
  left := by
    intro k d l r g h family change
    obtain ⟨parent, sibling⟩ := (laws bank n).left family change.1
    exact ⟨⟨parent, change.2⟩, sibling⟩
  right := by
    intro k d l r g h family change
    obtain ⟨parent, sibling⟩ := (laws bank n).right family change.1
    exact ⟨⟨parent, change.2⟩, sibling⟩
  primitive := by
    intro op t outs d x g e ok fit valid
    rcases (laws bank n).primitive (e := e) ok fit valid with wait |
      ⟨b, y, h, u, ran, arm, rep, good, acts⟩
    · exact .inl wait
    · exact .inr ⟨b, y, h, u, ran, arm, rep, good, acts, raw_edge ok fit ran⟩
  partition := (laws bank n).partition
  recombine := (laws bank n).recombine

private theorem track (typed : Typed (rules n) (model bank n) p d g outs m) :
    Typed (rules n) (trackedModel bank n) p d g outs m := by
  induction typed with
  | active found block rep => exact .active found block rep
  | returned rep => exact .returned rep
  | weaken _ bounds ih => exact .weaken ih bounds
  | calling found family frame _ resume ih => exact .calling found family frame ih resume
  | joining found family _ _ merge il ir => exact .joining found family il ir merge

private structure Segment (g h : Store) : Prop where
  advances : phase g.place ≤ phase h.place
  queued : g.place = .queued → h.place = .queued → h.row = g.row

private theorem segment_of_edge (edge : Edge g h) : Segment g h :=
  ⟨edge.advances, fun pg ph => by simpa [ph] using edge.inFlight pg⟩

private theorem phase_one {p : Place} (atOne : phase p = 1) : p = .queued := by
  cases p <;> (try rename_i s; cases s) <;> simp_all [phase]

private theorem Segment.trans (left : Segment g mid) (right : Segment mid h) : Segment g h := by
  refine ⟨Nat.le_trans left.advances right.advances, ?_⟩
  intro gq hq
  have low := left.advances
  have high := right.advances
  rw [gq] at low
  rw [hq] at high
  have mq := phase_one (Nat.le_antisymm high low)
  exact (right.queued mq hq).trans (left.queued gq mq)

private theorem run_segment (checked : Language.check (rules n) p = true)
    (typed : Typed (rules n) (model bank n) p d g outs m) (good : Valid bank n g)
    (ran : Language.run runtime (Language.erase p) m g turns = some (last, h)) : Segment g h := by
  induction turns generalizing g m with
  | nil => cases ran; exact segment_of_edge (edge_refl _)
  | cons u us ih =>
    obtain ⟨next, mid, started, cert, valid⟩ :=
      Language.prefixes (laws bank n) checked typed good [u]
    have one : Language.step runtime (Language.erase p) u m g = some (next, mid) := by
      cases hs : Language.step runtime (Language.erase p) u m g with
      | none => simp [Language.run, hs] at started
      | some pair => cases pair; simpa [Language.run, hs] using started
    have edge := (Language.step_acts (transit_laws bank n) checked (track typed) good one).2
    have tail := ih cert valid (by simpa [Language.run, one] using ran)
    exact (segment_of_edge edge).trans tail

/-- All control trees and finite turn sequences preserve the entire pending
    row. Custody phases only advance, so the queue cannot empty and then
    silently refill between these two observations. -/
theorem pending_contents (checked : Language.check (rules n) p = true)
    (typed : Typed (rules n) (model bank n) p d g outs m) (good : Valid bank n g)
    (ran : Language.run runtime (Language.erase p) m g turns = some (last, h))
    (start : g.place = .queued) (finish : h.place = .queued) : h.row = g.row :=
  (run_segment checked typed good ran).queued start finish

/-- Start just after enqueue and let arbitrarily many siblings or frames run.
    A turn starting from the still-pending slot can leave it queued, deliver
    that very row to the receiver, or release exactly that row. -/
theorem queue_exit (checked : Language.check (rules n) p = true)
    (typed : Typed (rules n) (model bank n) p d g outs m) (good : Valid bank n g)
    (start : g.place = .queued)
    (ran : Language.run runtime (Language.erase p) m g turns = some (mid, h))
    (pending : h.place = .queued)
    (last : Language.step runtime (Language.erase p) turn mid h = some (next, out)) :
    (out.place = .queued ∨ out.place = .held .rx ∨ out.place = .retired) ∧
      out.row = if out.place = .retired then g.row.kill else g.row := by
  have same := pending_contents checked typed good ran start pending
  obtain ⟨_, _, run, cert, valid⟩ := Language.prefixes (laws bank n) checked typed good turns
  rw [ran] at run
  cases run
  have edge := (Language.step_acts (transit_laws bank n) checked (track cert) valid last).2
  refine ⟨?_, by simpa only [same] using edge.inFlight pending⟩
  have forward := edge.advances
  cases hp : out.place <;> (try rename_i s; cases s) <;> simp_all [phase]

/-- At the sending turn the backing belongs to the sender. At the receiving
    turn the same bank belongs to the receiver. Equality includes its bank
    name, epoch, all cells, saved registers and release history. The schedule
    between the two turns may execute any checked code at any depth. -/
theorem transfer_contents (checked : Language.check (rules n) p = true)
    (typed : Typed (rules n) (model bank n) p d g outs m) (good : Valid bank n g)
    (sender : g.place = .held .tx)
    (sent : Language.step runtime (Language.erase p) sendTurn m g = some (inQ, q))
    (enqueued : q.place = .queued)
    (ran : Language.run runtime (Language.erase p) inQ q turns = some (mid, h))
    (pending : h.place = .queued)
    (recv : Language.step runtime (Language.erase p) recvTurn mid h = some (last, out))
    (receiver : out.place = .held .rx) : out.row = g.row := by
  have backing := (Language.step_acts (transit_laws bank n) checked (track typed) good sent).2.enqueued
    sender enqueued
  obtain ⟨_, _, one, cert, valid⟩ := Language.prefixes (laws bank n) checked typed good [sendTurn]
  simp only [Language.run, sent, Option.bind_some] at one
  cases one
  have exit := (queue_exit checked cert valid enqueued ran pending recv).2
  simpa [receiver, backing] using exit

end Colang.Mobile
