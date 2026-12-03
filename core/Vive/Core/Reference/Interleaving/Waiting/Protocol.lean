-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Turns

/-! A reliable FIFO waits when the other end is open and the buffer
    prevents a transfer. Acquiring a publication waits on a reads-from
    choice. The Reference transaction always receives a network event. -/
namespace Vive.Core.Reference.Interleaving.Waiting
open Scheduler (Activation Task)
open Authority (Store Ready Plan runtime event resolve action)

inductive Cause where
  | send | receive | publication
  deriving DecidableEq

private def channel : Channel.Op → Option Cause
  | .send true _ => some .send
  | .recv true _ => some .receive
  | _ => none

def cause : Vive.Std.Operation → Option Cause
  | .channel op => channel op
  | .sendWord true _ => some .send
  | .recvWord true _ => some .receive
  | .publication .poll => some .publication
  | _ => none

def possible (io : Bool) (q : Channel.Queue) : Option Cause → Prop
  | some .send => io ∧ q.ends.tx ∧ q.ends.rx ∧ q.pending ≠ []
  | some .receive => io ∧ q.ends.tx ∧ q.ends.rx ∧ q.pending = []
  | some .publication => True
  | none => False

variable {a : Language.Runtime X A C E G} {b : Language.Runtime Y B K F W}

private theorem leftWait (wait : (Link.runtime a b).prim (.inl op) x g e = some .wait) :
    a.prim op x.1 g.1 e.1 = some .wait := by
  obtain ⟨eff,raw,same⟩ := Option.map_eq_some'.mp wait
  cases eff <;> first | exact raw | contradiction

private theorem rightWait (wait : (Link.runtime a b).prim (.inr op) x g e = some .wait) :
    b.prim op x.2 g.2 e.2 = some .wait := by
  obtain ⟨eff,raw,same⟩ := Option.map_eq_some'.mp wait
  cases eff <;> first | exact raw | contradiction

private theorem localWait (wait : (Frame.runtime a).prim op x g e = some .wait) :
    ∃ y, x = some y ∧ a.prim op y g e = some .wait := by
  obtain ⟨y,local_,out⟩ := Option.bind_eq_some.mp wait
  obtain ⟨eff,raw,same⟩ := Option.map_eq_some'.mp out
  cases eff <;> first | exact ⟨y,local_,raw⟩ | contradiction

private theorem queueWait (wait : Channel.raw 1 op x q io = some .wait) : possible io q (channel op) := by
  cases op <;> simp only [Channel.raw] at wait
  case' send blocking _ => cases blocking
  case' recv blocking _ => cases blocking
  all_goals repeat' first | contradiction | split at wait
  all_goals try cases wait
  all_goals simp_all [possible,channel]

private theorem channelWait (wait : runtime.prim (.inl (.channel op)) x g (event cfg) = some .wait) :
    possible cfg.channelIO g.1.2 (channel op) := by
  have raw := leftWait wait
  change (Link.runtime System.runtime (Channel.runtime 1)).prim (.inr op) x.1 g.1 (event cfg).1 = some .wait at raw
  exact queueWait (rightWait raw)

theorem publication_wait (wait : runtime.prim (.inr (.inl op)) x g (event cfg) = some .wait) :
    (Frame.runtime (AtomicLibrary.runtime Standard.ticket)).prim op x.2.1 g.2.1 1 = some .wait :=
  leftWait (rightWait wait)

private theorem publicationWait (wait : runtime.prim (.inr (.inl op)) x g (event cfg) = some .wait) : op = .poll := by
  obtain ⟨_,_,raw⟩ := localWait (leftWait (rightWait wait))
  cases op <;> first | rfl | (simp only [AtomicLibrary.runtime] at raw; split at raw <;> cases raw)

private theorem txnReady (wait : runtime.prim (.inr (.inr op)) x g (event cfg) = some .wait) : False := by
  obtain ⟨local_,_,raw⟩ := localWait (rightWait (rightWait wait))
  cases op <;> cases local_ <;> try cases raw
  simp only [ProtocolLibrary.runtime,ProtocolLibrary.effect,event] at raw
  obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some.mp raw
  cases done

theorem wait_requires (input : resolve slots op = .ok cmd) (wait : runtime.prim cmd x g (event cfg) = some .wait) :
    possible cfg.channelIO g.1.2 (cause op) := by
  cases op with
  | channel => cases input; exact channelWait wait
  | sendWord blocking i =>
    obtain ⟨v,_,cmd⟩ := Result.bind_ok input
    cases cmd
    have held := channelWait wait
    cases blocking <;> exact held
  | recvWord blocking i =>
    cases input
    have held := channelWait wait
    cases blocking <;> exact held
  | publication =>
    cases input
    have poll := publicationWait wait
    cases poll
    trivial
  | transaction => cases input; exact (txnReady wait).elim

def nonblocking (q : CheckedProc) : Bool :=
  q.code.all fun
    | .step (.protocol op) .. => (cause op).isNone
    | _ => true

variable {p : Checked} {plan : Plan p} {id : Nat}

private theorem active {act : Activation} (quiet : nonblocking act.frame.proc) : ¬ blocks g (action cfg act) := by
  intro wait
  obtain ⟨op,_,_,_,seen,input,stopped⟩ := action_wait wait
  have held := wait_requires input stopped
  obtain ⟨i,eq⟩ := Array.getElem?_eq_some_iff.mp seen
  have free := Array.all_eq_true.mp quiet _ i
  rw [eq] at free
  change (cause op).isNone = true at free
  cases kind : cause op <;> simp_all [possible]

/-- A syntactic certificate for programs whose internal protocols always
    take an ordinary edge. It holds at every selected tick of every prefix. -/
theorem never (all : p.procs.all nonblocking) (ready : Ready plan id g d q t) : ¬ blocked cfg g t tick := by
  induction ready generalizing tick with
  | active stack point => exact active (List.all_eq_true.mp all _ point.member)
  | done | fault => intro bad; contradiction
  | joining member stack family join left right il ir =>
    intro wait
    unfold blocked at wait
    rw [Authority.selected.eq_def] at wait
    dsimp only at wait
    split at wait <;> try contradiction
    split at wait <;> try split at wait
    all_goals first | exact il wait | exact ir wait

end Vive.Core.Reference.Interleaving.Waiting
