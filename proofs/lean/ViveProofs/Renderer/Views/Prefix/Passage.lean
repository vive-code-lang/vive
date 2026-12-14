-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Prefix.Cells
import Vive.C.Views.Worker.Passage
import ViveProofs.Renderer.Views.Lanes.Rows

/-! Keep the physical transitions and their label count together.
    The same leading transitions execute on a short scalar tail. -/
namespace ViveProofs.Renderer.Views.Prefix
open Vive C.Views C.Views.Prefix
open Program (Next Passage)
open Paint (slot)
open C.Views.Lanes (word number)
open Workers (WordVal)
variable {w : Worker} {p : Plan} {a : Shape w p} {s t : Slots} {d : Descriptor} {hi i z : UInt64} {m out : Heap}

abbrev simple (b : Block) := b matches .jump _ | .branch .. | .assign .. | .byte .. | .ret _

def NextOf (w : Worker) (ks : List Program.Saved) : Status → Next
  | .running f => .go w f ks
  | .returned ok c heap => Program.leave ok c heap ks
  | .undefined => .undefined

inductive Trace (w : Worker) : Nat → Frame → Status → Prop where
  | done : Trace w 0 f (.running f)
  | more (hit : w.fetch f.label = some b) (quiet : simple b) (ran : step w f = .running next)
      (rest : Trace w n next r) : Trace w (n+1) f r
  | finish (hit : w.fetch f.label = some b) (quiet : simple b) (ran : step w f = r)
      (terminal : ∀ k, r ≠ .running k) : Trace w 1 f r

theorem Trace.then_ (t : Trace w j x (.running y)) (u : Trace w k y r) : Trace w (k+j) x r := by
  generalize eq : Status.running y = result at t
  induction t with
  | done => cases eq; exact u
  | more hit kind ran tail ih => exact .more hit kind ran (ih eq)
  | finish hit kind ran bad => exact (bad _ eq.symm).elim

private theorem ordinary (hit : w.fetch f.label = some b) (kind : simple b) :
    Program.ClosedAt find w f.label ∧ Program.advance find w f ks = NextOf w ks (step w f) := by
  constructor
  · intro site bad
    rw [bad] at hit
    cases Option.some.inj hit
    contradiction
  · simp only [Program.advance,Program.ordinary,hit]
    cases b <;> first | contradiction | cases step w f <;> rfl

theorem Trace.pass (h : Trace w n f r) : Passage find Packed.portable n (.go w f ks) (NextOf w ks r) := by
  induction h with
  | done => exact .done
  | more hit simple_ ran tail ih =>
    obtain ⟨closed,go⟩ := ordinary (find:=find) (ks:=ks) hit simple_
    exact .step closed (by rw [go,ran]; exact ih)
  | finish hit simple_ ran _ =>
    obtain ⟨closed,go⟩ := ordinary (find:=find) (ks:=ks) hit simple_
    exact .step closed (by rw [go,ran]; exact .done)

theorem Trace.tail (h : Trace w n f r) (space : n ≤ k) (exact_ : ∀ g, r = .running g → n = k) :
    C.Views.Prefix.tail w f k = (n,r) := by
  induction h generalizing k with
  | done => rw [← exact_ _ rfl]; rfl
  | more hit plain ran rest ih =>
    cases k with
    | zero => omega
    | succ k =>
      have sub := ih (k:=k) (by omega) (fun g yes => Nat.succ.inj (exact_ g yes))
      simp only [C.Views.Prefix.tail,ran,sub]
  | finish hit plain ran terminal =>
    cases k with
    | zero => omega
    | succ k =>
      rw [C.Views.Prefix.tail,ran]
      split
      · exact (terminal _ rfl).elim
      · rfl

theorem run (found : w.fetch l = some b) (ok : simple b) (go : b.eval w.vars s m = some (.running f)) :
    Trace w 1 ⟨l,s,m⟩ (.running f) :=
  .more found ok (by simp [step,found,go]) .done

theorem jump (found : w.fetch l = some (.jump next)) :
    Trace w 1 ⟨l,s,m⟩ (.running ⟨next,s,m⟩) := run found rfl rfl

theorem returned (found : w.fetch l = some (.ret ok)) :
    Trace w 1 ⟨l,s,m⟩ (.returned ok s m) :=
  .finish found rfl (by simp [step,found,Block.eval]) (by intros; simp)

variable (h : At a s d hi i z)
include h

theorem At.header :
    Trace w 1 ⟨p.fallback,s,m⟩ (.running ⟨if i < hi then a.go else a.stop,s,m⟩) :=
  run a.head rfl (by simp [Block.eval,Plan.below,test_lt h.index h.limit])

theorem At.load (lt : i < hi) (b : UInt8) (read : d.load? m i = some b)
    (allowed : a.check = none ∨ i < d.len) :
    Trace w 3 ⟨p.fallback,s,m⟩ (.running ⟨a.take.success,sampled a s b,m⟩) := by
  have header := h.header (m:=m)
  rw [if_pos lt] at header
  let fetch := header.then_ (jump a.enter)
  apply fetch.then_ (k:=1)
  apply run a.load rfl
  have enabled_ : enabled (lookup w.vars s) a.check = some true := by
    rcases a.guarded with no | ⟨yes,_,_⟩
    · simp [no,enabled]
    · have ok : i < d.len := by simpa [yes] using allowed
      simp [yes,enabled,Plan.within,test_lt h.index (sizeField h.input),ok]
  obtain ⟨⟨view,idx⟩,sample_⟩ := a.takes
  simp [Block.eval,C.Views.access,enabled_,view,idx,integer h.index,sample_,h.input,read,
    put_octet a.pos.2.2.2.1 h.temp b,sampled,slot]

theorem At.store (arg : p.start = .carry → value (lookup w.vars s) (p.masked a.tmp) = some z)
    (wrote : d.store? m i z.toUInt8 = some out) :
    Trace w 3 ⟨a.finish,s,m⟩ (.running ⟨p.fallback,slot s a.fields.cursor (i+1),out⟩) := by
  obtain ⟨⟨view,idx⟩,store⟩ := a.puts
  have put : Trace w 1 ⟨a.finish,s,m⟩ (.running ⟨a.put.success,s,out⟩) :=
    run a.store rfl (by
      rcases store with store | ⟨carry,store⟩
      · simp [Block.eval,C.Views.access,enabled,view,idx,integer h.index,store,h.output,integer h.seed,wrote]
      · simp [Block.eval,C.Views.access,enabled,view,idx,integer h.index,store,h.output,arg carry,wrote])
  have bump : value (lookup w.vars s) p.inc = some (i+1) := Lanes.unitSum (r:=p.window) (.inl rfl) h.index
  have adv : Trace w 1 ⟨a.put.success,s,out⟩ (.running ⟨a.back,slot s a.fields.cursor (i+1),out⟩) :=
    run a.inc rfl (by simp [Block.eval,bump,Paint.storeSlot a.pos.2.1 (Paint.bound h.cursor)])
  exact (put.then_ adv).then_ (jump a.next)

end ViveProofs.Renderer.Views.Prefix
