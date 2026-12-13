-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Traversal.Stores.Journal

/-! A selected store writes the current logical index. Its immediate
    observation contains the requested byte at that physical address.
    The loop cursor stays inside the declared range. -/
namespace ViveProofs.Traversal.Stores
open Vive.Core Reference
open Vive.Compiler.Correspondence.Scheduling (operation worker)
open Scheduler (Activation World)

private def to (a : Activation) (pc : Nat) (s : Slots) : Activation :=
  {a with frame := {a.frame with pc,slots := s}}

def location (a : Activation) (q : CheckedProc) (pc : Nat) := a.frame.proc = q ∧ a.frame.pc = pc

inductive Point {q head} (loop : Loop q head) (v : ByteView) (b : UInt8) (limit : Nat) : Activation → Nat → Bool → Prop
  | check (here : location a q head) (args : Operands loop v b limit i a.frame.slots) : Point loop v b limit a i false
  | bind (here : location a q loop.body) (args : Operands loop v b limit i a.frame.slots) (room : i < limit)
      (copy : q.code[loop.body]? = some (.step (.set loop.binding.item (.reg loop.cursor)) loop.binding.atStore no)) :
      Point loop v b limit a i false
  | atStore (here : location a q loop.binding.atStore) (args : Operands loop v b limit i a.frame.slots)
      (room : i < limit) (held : Bound loop a.frame.slots i) : Point loop v b limit a i false
  | bump (here : location a q loop.bump) (args : Operands loop v b limit i a.frame.slots) (room : i < limit) :
      Point loop v b limit a (i+1) false
  | back (here : location a q loop.latch) (args : Operands loop v b limit i a.frame.slots) : Point loop v b limit a i false
  | finish (here : location a q loop.finish) (args : Operands loop v b limit i a.frame.slots) (last : i = limit) :
      Point loop v b limit a i true

variable {loop : Loop q head} {a : Activation} {w : World}

theorem Point.inside (h : Point loop v b n a i done_) : i ≤ n := by
  cases h with
  | check _ args | bind _ args _ _ | atStore _ args _ _ | back _ args | finish _ args _ => exact args.inside
  | bump _ _ room => exact room

theorem Point.exhausted (h : Point loop v b n a i true) : location a q loop.finish ∧ i = n := by
  cases h with | finish here _ eq => exact ⟨here,eq⟩

private inductive Plain : Op → Prop where
  | check : Plain (.cmp .lt x y)
  | set : Plain (.set dst x)
  | save : Plain (.byteStore dst arg byte .u8)
  | add : Plain (.bin .add dst x y)

private theorem taken (kind : Plain op) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ran : runOp policy a.frame.slots w.memory op = .ok out) :
    Scheduler.active p cfg policy a w = .ok (.active (to a (if out.ok then y else n) out.slots),{w with memory := out.mem}) := by
  cases kind <;> simp [Scheduler.active,Interleaving.hit site,Scheduler.advanceFrame,Scheduler.allocation?,Machine.advance,
    site,ran,to,bind,Except.bind,pure,Except.pure]

private theorem jump (site : a.frame.proc.code[a.frame.pc]? = some (.jump dest)) :
    Scheduler.active p cfg policy a w = .ok (.active (to a dest a.frame.slots),w) := by
  simp [Scheduler.active,Interleaving.hit site,Scheduler.advanceFrame,Scheduler.allocation?,Machine.advance,site,to,
    bind,Except.bind,pure,Except.pure]

private theorem found (here : location a q pc) (hit : q.code[pc]? = some op) :
    a.frame.proc.code[a.frame.pc]? = some op := by rwa [here.1,here.2]

theorem Point.step (seen : Point loop v b limit a i false) (valid : Interleaving.valid w.memory v) :
    ∃ next after j finish, Scheduler.active p cfg policy a w = .ok (.active next,after) ∧
      Point loop v b limit next j finish ∧ i ≤ j ∧
      (sample (operation a) (some (worker next)) after.memory).toList = expected v b i j := by
  cases seen with
  | check here args =>
    have site := found here loop.guard
    have move := taken (p := p) (cfg := cfg) (w := w) (policy := policy) .check site args.check
    by_cases room : i < limit
    · refine ⟨to a loop.body a.frame.slots,w,i,false,by simpa [room] using move,
        ?_,by omega,by simp [operation,site,sample]⟩
      rcases loop.binding.step with ⟨same,pc⟩ | ⟨_,copy⟩
      · exact .atStore ⟨here.1,pc.symm⟩ args room (by simpa [Bound,to,same] using args.index)
      · exact .bind ⟨here.1,rfl⟩ args room copy
    · have eq : i = limit := Nat.le_antisymm args.inside (by omega)
      refine ⟨to a loop.finish a.frame.slots,w,i,true,by simpa [room] using move,
        .finish ⟨here.1,rfl⟩ args eq,by omega,?_⟩
      simp [operation,site,sample]
  | bind here args room copy =>
    have site := found here copy
    obtain ⟨deliveredArgs,held⟩ := args.received
    refine ⟨to a loop.binding.atStore (delivered loop a.frame.slots i),w,i,false,taken .set site args.copy,
      .atStore ⟨here.1,rfl⟩ deliveredArgs room held,by omega,?_⟩
    simp [operation,site,sample]
  | atStore here args room held =>
    have site := found here loop.store
    refine ⟨to a loop.bump a.frame.slots,{w with memory := Library.Bytes.write w.memory v i b},i+1,false,
      taken .save site (args.store room held),.bump ⟨here.1,rfl⟩ args room,by omega,?_⟩
    have same : worker (to a loop.bump a.frame.slots) = worker a := rfl
    simp only [operation,site,same,args.emits valid room held,expected_succ]
    rfl
  | @bump k here args room =>
    have site := found here loop.next
    refine ⟨to a loop.latch (incremented loop a.frame.slots k),w,k+1,false,taken .add site args.inc,
      .back ⟨here.1,rfl⟩ (args.follows room),by omega,?_⟩
    simp [operation,site,sample]
  | back here args =>
    have site := found here loop.back
    refine ⟨to a head a.frame.slots,w,i,false,jump site,.check ⟨here.1,rfl⟩ args,by omega,?_⟩
    simp [operation,site,sample]

end ViveProofs.Traversal.Stores
