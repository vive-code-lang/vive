-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Lifetime

/-! The exact access performed by an atomic provider on its value field. A read-modify-write returns the previous word. Strong CAS returns the word actually observed and writes the desired value exactly when the comparison succeeds. Final releases free the allocation once. -/
namespace Vive.C.Sync.Atomic

def access (old : UInt64) : Request → Option Access
  | .load _ => some (.read old)
  | .store _ n => some (.write n)
  | .modify _ f arg => some (.rmw old (f.apply old arg))
  | .compare _ expected next => some (if old = expected then .rmw old next else .read old)
  | _ => none

theorem Checked.access (s : Checked text) {q : Request} {h : Heap} (key : q.id? = some k) (got : h k = some c)
    (action : access c.value q = some act) :
    Atomic.run text h q = some (post h k c .seqCst act act.read?) := by
  rw [s.run]
  cases q <;> simp only [Atomic.access,Request.id?] at * <;> try contradiction
  all_goals cases key; cases action
  case load | store | modify => simp [Code.eval,Request.op,Op.expected,got,Access.read?]
  case compare expected desired =>
    by_cases eq : c.value = expected <;> simp [Code.eval,Request.op,Op.expected,got,Atomic.compare,eq,Access.read?]

theorem Checked.exchange (s : Checked text) {h : Heap} (current : h k = some c) :
    ∃ out, Atomic.run text h (.compare k x y) = some out ∧
      out.reply = ⟨true,some c.value⟩ ∧
      (if c.value = x then out.heap = put h k (some {c with value := y}) ∧ out.events = [.access k .value .seqCst (.rmw c.value y)]
       else out.heap = h ∧ out.events = [.access k .value .seqCst (.read c.value)]) := by
  have step := s.access (q := .compare k x y) rfl current rfl
  refine ⟨_,step,?_⟩
  by_cases yes : c.value = x <;> simp [post,yes,Access.writes?,Access.read?]

theorem Checked.final_release (s : Checked text) {h : Heap} (got : h k = some c) :
    ∃ out, Atomic.run text h (.release k) = some out ∧
      (out.heap k = none ↔ c.refs = 1) ∧
      (if c.refs = 1 then out.events = [.access k .refs .acqRel (.rmw 1 0),.free k]
       else out.events = [.access k .refs .acqRel (.rmw c.refs (c.refs-1))]) := by
  obtain ⟨out,ran⟩ := s.total (.release got)
  refine ⟨out,ran,?_⟩
  simp only [s.run,Code.eval,Op.expected,Request.op,got] at ran
  cases ran
  by_cases last : c.refs = 1 <;> simp [decreased,last,put]

theorem Checked.seqCst (s : Checked text) (ran : Atomic.run text h q = some out)
    (read_ : Event.access k .value o act ∈ out.events) : o = .seqCst := by
  rw [s.run] at ran
  cases q <;> simp only [Code.eval,Request.op,Op.expected] at ran
  case create _ key => cases ran; cases key <;> simp [created] at read_
  all_goals obtain ⟨c,_,rfl⟩ := Option.map_eq_some'.mp ran
  case clone => simp [increased] at read_
  case release => simp only [decreased] at read_; split at read_ <;> simp at read_
  case load | store | modify => simp [post] at read_; exact read_.2.1
  case compare => simp only [Atomic.compare] at read_; split at read_ <;> simp [post] at read_ <;> exact read_.2.1

end Vive.C.Sync.Atomic
