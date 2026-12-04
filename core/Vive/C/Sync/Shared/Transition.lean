-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Shared.Safety

/-! A classified primitive step. Each constructor includes the exact physical post-state, reply and ordered memory events. At close the acquire load observes zero, the mutex is free and the resident descriptor is published before its containing allocation is destroyed. -/
namespace Vive.C.Sync.Shared

def blocking (wait : UInt64) := if wait = 0 then false else true

inductive Transition (h : Heap α) : Request α → Outcome α → Prop
  | nomem : Transition h (.create v none init) ⟨h,.refused,[.malloc none]⟩
  | failed (fresh : h k = none) (ne : k ≠ 0) : Transition h (.create v (some k) false)
      ⟨h,.refused,[.malloc (some k),.init k false,.free k]⟩
  | create (fresh : h k = none) (ne : k ≠ 0) : Transition h (.create v (some k) true)
      ⟨put h k (some ⟨1,none,v⟩),.id k,[.malloc (some k),.init k true,.start k 1,.put k v]⟩
  | retain (got : h k = some c) (fits : c.count.toNat+1 < 2^64) : Transition h (.retain k)
      ⟨put h k (some {c with count := c.count+1}),.ack,[.count k .relaxed c.count (some (c.count+1))]⟩
  | release (got : h k = some c) (pos : c.count ≠ 0) (other : c.count = 1 → c.owner = none) : Transition h (.release k)
      ⟨put h k (some {c with count := c.count-1}),.ack,[.count k .release c.count (some (c.count-1))]⟩
  | busy {obs : Option UInt64} (got : h k = some c) (shares : obs.getD c.count ≠ 0) :
      Transition h (.close k obs) ⟨h,.refused,[.count k .acquire (obs.getD c.count) none]⟩
  | close {obs : Option UInt64} (got : h k = some c) (read_ : obs.getD c.count = 0) (zero : c.count = 0)
      (idle : c.owner = none) : Transition h (.close k obs)
      ⟨put h k none,.value c.payload,[.count k .acquire (obs.getD c.count) none,.get k c.payload,.destroy k,.free k]⟩
  | error (got : h k = some c) (refs : c.count ≠ 0) : Transition h (.lock k tid w true)
      ⟨h,.refused,[.lock k tid (blocking w) (some false)]⟩
  | trylock (got : h k = some c) (refs : c.count ≠ 0) (held : c.owner ≠ none) :
      Transition h (.lock k tid 0 false) ⟨h,.refused,[.lock k tid false (some false)]⟩
  | waiting (got : h k = some c) (refs : c.count ≠ 0) (held : c.owner ≠ none) (block : w ≠ 0) :
      Transition h (.lock k tid w false) ⟨h,.waiting,[.lock k tid true none]⟩
  | took (got : h k = some c) (refs : c.count ≠ 0) (idle : c.owner = none) : Transition h (.lock k tid w false)
      ⟨put h k (some {c with owner := some tid}),.value c.payload,[.lock k tid (blocking w) (some true),.get k c.payload]⟩
  | unlocked (got : h k = some c) (owns : c.owner = some tid) : Transition h (.unlock k tid v)
      ⟨put h k (some {c with owner := none,payload := v}),.ack,[.put k v,.unlock k tid]⟩

variable {h : Heap α} {q : Request α} {out : Outcome α}

theorem Checked.step (lib : Checked text) (live : Live h) (ready : Ready h q) (ran : Shared.run text h q = some out) :
    Transition h q out := by
  rw [lib.run] at ran
  cases ready with
  | denied => cases ran; exact .nomem
  | @fresh k v init free pos =>
    cases ran
    cases init
    · exact .failed free pos
    · exact .create free pos
  | retain got fits =>
    simp [Code.eval,Request.op,Op.expected,got] at ran
    cases ran; exact .retain got fits
  | release got pos ok =>
    simp [Code.eval,Request.op,Op.expected,got] at ran
    cases ran; exact .release got pos ok
  | @close k c obs got current =>
    simp only [Code.eval,Request.op,Op.expected,got,Option.map,closed] at ran
    by_cases eq : obs.getD c.count = 0
    · rw [if_pos eq] at ran; cases ran; exact .close got eq (current eq) (live.safe _ _ got (current eq))
    · rw [if_neg eq] at ran; cases ran; exact .busy got eq
  | unlock got owns =>
    simp [Code.eval,Request.op,Op.expected,got,owns] at ran
    cases ran; exact .unlocked got owns
  | @lock k c tid w denied got refs =>
    simp only [Code.eval,Request.op,Op.expected,got,Option.map,acquired] at ran
    cases denied
    rotate_left
    · cases ran; exact .error got refs
    by_cases idle : c.owner = none
    · rw [if_pos idle] at ran; cases ran; exact .took got refs idle
    rw [if_neg idle] at ran
    by_cases wait : w = 0
    · subst w; cases ran; exact .trylock got refs idle
    · rw [if_neg wait] at ran; cases ran; exact .waiting got refs idle wait

theorem Transition.ready (s : Transition h q out) : Ready h q := by
  cases s
  case nomem => exact .denied
  case failed fresh pos => exact .fresh fresh pos
  case create fresh pos => exact .fresh fresh pos
  case retain got fits => exact .retain got fits
  case release got pos ok => exact .release got pos ok
  case busy got read_ => exact .close got (fun e => (read_ e).elim)
  case close got read_ zero idle => exact .close got (fun _ => zero)
  case unlocked got owns => exact .unlock got owns
  all_goals apply Ready.lock <;> assumption

theorem Transition.executes (s : Transition h q out) (lib : Checked text) : Shared.run text h q = some out := by
  rw [lib.run]
  cases s <;> first | rfl | simp_all [Code.eval,Request.op,Op.expected,updated,closed,acquired,released,blocking]

theorem Transition.live (d : Transition h q out) (l : Live h) : Live out.heap := by
  cases d <;> try exact l
  case create fresh ne => exact l.insert _ ne fun _ => rfl
  case close => exact l.erase _
  case took got pos _ =>
    apply l.insert _ (l.positive got)
    exact fun e => (pos e).elim
  case unlocked got _ => exact l.insert _ (l.positive got) fun _ => rfl
  case retain got fits =>
    apply l.insert _ (l.positive got)
    intro zero
    have bad := (Atomic.inc fits).symm.trans (congrArg UInt64.toNat zero)
    cases bad
  case release k c got pos other =>
    apply l.insert _ (l.positive got)
    intro zero
    apply other
    have eq := (Atomic.dec pos).symm.trans (congrArg UInt64.toNat zero)
    have nz : c.count.toNat ≠ 0 := fun e => pos (UInt64.toNat_inj.mp e)
    apply UInt64.toNat_inj.mp
    change c.count.toNat = 1
    change c.count.toNat-1 = 0 at eq
    omega

theorem Checked.defined (lib : Checked text) (live : Live h) (ready : Ready h q) :
    ∃ out, Shared.run text h q = some out ∧ Transition h q out ∧ Live out.heap := by
  obtain ⟨out,ran⟩ := lib.total ready
  have step := lib.step live ready ran
  exact ⟨out,ran,step,step.live live⟩

end Vive.C.Sync.Shared
