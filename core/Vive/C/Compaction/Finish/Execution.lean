-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Finish.Transfers
import Vive.C.Compaction.Worker.Budget

/-! Execute each labeled block in the parsed worker. The induction follows
the unread suffix and retains the original physical image through the
potentially overlapping transfers. -/
namespace Vive.C.Compaction.Finish
open Core.Compaction.Finish (Budget cost)
variable {w : Worker} {p : Plan} {s : State α} {c : Cursor α}

def Framed (p : Plan) (s t : State α) :=
  ∀ loc, loc ≠ p.cursor → loc ≠ p.output → loc ≠ p.element → t loc = s loc

def Done (w : Worker) (p : Plan) (pc : String) (s : State α) (out : Buffer α) (steps : Nat) :=
  ∃ t, Budget (fun n => w.exec n pc s) none (some (true,t)) steps ∧
    t p.output = some (.buffer out) ∧ Framed p s t

def Counted (w : Worker) (p : Plan) (pc : String) (s : State α) (out : Buffer α) (steps : Nat) :=
  ∃ t, (∀ lookup, w.Completes lookup pc s ⟨true,t,steps,[]⟩) ∧
    t p.output = some (.buffer out) ∧ Framed p s t

private theorem Counted.before (tail : Counted w p dst t out steps) (block : w.fetch pc = some (.transfer b))
    (move : b.apply s = some (dst,t)) (framed : Framed p s t) : Counted w p pc s out (steps+1) := by
  obtain ⟨u,done,result,same⟩ := tail
  exact ⟨u,fun lookup => (done lookup).transfer block move,result,fun i h k l => (same i h k l).trans (framed i h k l)⟩

private theorem Form.fetch (f : Form w p) : w.fetch label = p.blocks.lookup label := by
  rw [Scalar.Worker.fetch,f.body]

private theorem published (f : Form w p) : Counted w p "L4" (s.write p.output (.buffer out)) out 1 := by
  have ret : w.fetch "L4" = some (.ret true) := f.fetch
  exact ⟨_,fun _ => Worker.Completes.ret ret,State.here _,fun _ _ _ _ => rfl⟩

private theorem loop (f : Form w p) (k : Array α) (xs : List α)
    (h : c.Models cap ⟨k,holes,xs⟩) (live : s.cursor p.cursor = some c) :
    Counted w p "L1" s c.compacted (2*xs.length+3) := by
  induction xs generalizing k c s with
  | nil =>
    have done : c.read = c.storage.len := by simpa using h.len_eq.symm
    have eq := (h.finish (by simp)).trans (Cursor.compacted_adjacent (.inr done) h.order.1).symm
    rw [←eq]
    have stop := (published f).before (pc := "L3") f.fetch (p.stop live) (fun _ _ ne _ => State.away _ ne)
    exact stop.before f.fetch (p.empty live done) (fun _ _ _ _ => rfl)
  | cons x xs ih =>
    let t := p.carried s c x
    have at_ : t.cursor p.cursor = some (c.advance.keep x) := by simp [t,Plan.carried,State.cursor]
    obtain ⟨lt,cell,mid⟩ := h.next (Core.Compaction.next_cons k holes x xs)
    have stored : (Core.Compaction.mk k (holes+1) xs).keep x = some ⟨k.push x,holes,xs⟩ := by simp [Core.Compaction.keep]
    have next := ih (k.push x) (mid.keep stored).2 at_
    have room := h.room
    have ord := h.order
    have save := next.before (pc := "L2") f.fetch (p.save (s := s) (c := c) (x := x) (by omega))
      (fun _ ne _ _ => State.away _ ne)
    have take := save.before (pc := "L1") f.fetch (p.take live lt room cell)
      (by intro _ ne _ apart; simp [Plan.saved,ne,apart])
    rw [Cursor.compacted_advance lt ord.1 cell] at take
    simpa [Nat.mul_add] using take

theorem Form.counted (f : Form w p) (h : c.Models cap src) (live : s.cursor p.cursor = some c) :
    Counted w p w.entry s c.compacted (cost src) := by
  have branch := p.open_close live
  have rd := h.read_eq
  have len := h.len_eq
  rw [←Core.Compaction.pending_size] at len
  rw [f.entry]
  unfold cost
  split
  · have ok : c.kept = c.read ∨ c.read = c.storage.len := by omega
    rw [if_pos ok] at branch
    rw [Cursor.compacted_adjacent ok h.order.1]
    exact (published f).before f.fetch branch (fun _ _ ne _ => State.away _ ne)
  · have no : ¬ (c.kept = c.read ∨ c.read = c.storage.len) := by omega
    rw [if_neg no] at branch
    obtain ⟨k,n,xs,rfl⟩ := src.as_mk
    have tail := (loop f k xs h live).before (pc := "L0") f.fetch branch (fun _ _ _ _ => rfl)
    simpa using tail

theorem Form.physical (f : Form w p) (h : c.Models cap src) (live : s.cursor p.cursor = some c) :
    Done w p w.entry s c.compacted (cost src) := by
  obtain ⟨t,run,output,unchanged⟩ := f.counted h live
  exact ⟨t,(run _).exec,output,unchanged⟩

end Vive.C.Compaction.Finish
