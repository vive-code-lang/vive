import Colang.Frame
import Colang.LinkProgram
import Colang.AtomicLibrary
import Colang.ProtocolLibrary
import Colang.Elaborate

/-! A single program can split an allocation bank and channel ends, retain an
external obligation in a sibling, and publish a cell to a nested reader. Each
package must prove its effects on the actual shared store. -/
namespace Colang.Standard

open Language

abbrev Ctx := LinkProgram.Ctx × Option AtomicLibrary.Ty × Option ProtocolLibrary.Ty
abbrev Op := Sum LinkProgram.Op (Sum AtomicLibrary.Op ProtocolLibrary.Op)
abbrev Cut := LinkProgram.Cut × Frame.Cut Unit × Frame.Cut Unit
abbrev Local := LinkProgram.Local × Option AtomicLibrary.Local × Option ProtocolLibrary.Local
abbrev Event := LinkProgram.Event × Nat × ProtocolLibrary.Event
abbrev Shared (bits : Nat) := LinkProgram.Shared × Publish.Raw bits × ProtocolLibrary.Global
abbrev Territory := (List Nat × Channel.Rights) × Option Unit × Option Bool

def rules : Rules Ctx Op Cut := Link.rules LinkProgram.rules
  (Link.rules (Frame.rules AtomicLibrary.rules) (Frame.rules ProtocolLibrary.rules))

def runtime (cap : Nat) (ticket : Publish.Ticket bits) : Runtime Local Op Cut Event (Shared bits) :=
  Link.runtime (LinkProgram.runtime cap) (Link.runtime (Frame.runtime (AtomicLibrary.runtime ticket))
    (Frame.runtime ProtocolLibrary.runtime))

def model (cap : Nat) (ticket : Publish.Ticket bits) (id : Nat) :
    Model Territory Ctx Local Cut (Shared bits) :=
  Link.model (LinkProgram.model cap) (Link.model (Frame.model (AtomicLibrary.model ticket))
    (Frame.model (ProtocolLibrary.model id)))

theorem laws (cap : Nat) (ticket : Publish.Ticket bits) (id : Nat) :
    Laws rules (runtime cap ticket) (model cap ticket id) :=
  Link.laws (LinkProgram.laws cap) (Link.laws (Frame.laws (AtomicLibrary.laws ticket))
    (Frame.laws (ProtocolLibrary.laws id)))

private def fresh : ProtocolLibrary.Ty := .live .fresh
private def ty (s : System.Ctx) (c : Channel.Rights) (a : Option AtomicLibrary.Ty)
    (p : Option ProtocolLibrary.Ty) : Ctx := ((s,c),a,p)
private abbrev Statement := Instr Op Cut
private abbrev SourceProc := Elaborate.SourceProc Ctx Op Cut
private def proc (entry done_ : Ctx) (body : List Statement) : SourceProc :=
  ⟨entry, (done_,done_), body⟩
private def base (op : LinkProgram.Op) (yes no : Nat) : Statement := .prim (.inl op) yes no
private def sys (op : System.Op) (yes no : Nat) := base (.system op) yes no
private def ch (op : Channel.Op) (yes no : Nat) := base (.channel op) yes no
private def atom (op : AtomicLibrary.Op) (yes no : Nat) : Statement := .prim (.inr (.inl op)) yes no
private def txn (op : ProtocolLibrary.Op) (yes no : Nat) : Statement := .prim (.inr (.inr op)) yes no

private def mainEntry := ty [.vacant,.vacant,.vacant] .both (some .root) (some fresh)
private def mainExit := ty [.word,.word,.vacant] {} (some .observed) (some .settled)

private def main (value : UInt64) : SourceProc := proc mainEntry mainExit [
  sys (.set 0 (.lit value)) 1 1, sys (.set 1 (.lit 0)) 2 2,
  .fork ((1,.sender),.left,.right) 1 2 3 4, .ret true, .ret false]

private def sender : SourceProc := proc (ty [.word] .sender (some .root) none)
    (ty [.word] {} (some .observed) none) [
  .fork ((1,.sender),.inner (),.left) 3 4 1 4, base (.sendWord true 0) 2 4,
  ch (.close .tx) 3 3, .ret true, ch (.close .tx) 5 5, .ret false]

/-- Receiving the command gates the external action. An unusable heap buffer
takes the abort path. A lost acknowledgement queries the original attempt. -/
private def receiver : SourceProc := proc (ty [.word,.vacant] .receiver none (some fresh))
    (ty [.word,.vacant] {} none (some .settled)) [
  base (.recvWord true 0) 1 8, sys (.allocate 1 (.lit 1)) 2 8,
  sys (.store 1 (.lit 0) (.reg 0)) 3 4, sys (.release 1) 5 5, sys (.release 1) 8 8,
  ch (.close .rx) 6 6, txn .poll 14 11, txn (.invoke .reconcile) 9 11,
  ch (.close .rx) 11 11, txn (.finish .applied) 10 10, .ret true,
  txn (.invoke .abandon) 12 12, txn (.finish .unapplied) 13 13, .ret false,
  txn (.invoke .submit) 9 7]

private def writer : SourceProc :=
  let t := ty [.word] .sender (some .writer) none
  proc t t [atom (.publish 29) 1 2, .ret true, .ret false]
private def reader : SourceProc := proc (ty [] {} (some .reader) none)
    (ty [] {} (some .observed) none) [atom .poll 1 0, atom .read 2 2, .ret true]

def source (v : UInt64) : Elaborate.Source Ctx Op Cut := [main v,sender,receiver,writer,reader]

def ticket : Publish.Ticket 3 := ⟨0, by decide⟩
def initial (n id : Nat) : Local := ((System.initial n,{owned := .both}),some {},some (some id))
def shared : Shared 3 := (((),{}),Publish.Raw.empty 3,{})
def territory (n : Nat) : Territory := ((List.range n,.both),some (),some true)

private abbrev start := initial 3
private abbrev area := territory 3

/-- Observable obligations of either exit of a closed service. -/
structure Closed (ticket : Publish.Ticket bits) (id : Nat) (x : Local) (g : Shared bits) : Prop where
  released : (x.1.1.flatMap System.Row.terminalIds).Perm (System.born x.1.1)
  once : (x.1.1.flatMap System.Row.terminalIds).Nodup
  ends : g.1.2.ends = {}
  drained : g.1.2.pending = []
  read : ∃ a, x.2.1 = some a ∧ AtomicLibrary.Granted ticket a g.2.1 ∧
    g.2.1.plainRead a.cursor ticket.slot = .ok a.value
  settled : ProtocolLibrary.Settled id g.2.2

theorem closed_return {id : Nat} {t : Ctx} (rep : (model cap tk id).rep (territory n) t x g)
    (world : (model cap tk id).world g) (noOwner : System.Kind.owner ∉ t.1.1)
    (noEnds : t.1.2 = {}) (observed : t.2.1 = some .observed)
    (settled : t.2.2 = some .settled) : Closed tk id x g := by
  obtain ⟨receipts,once⟩ := System.receipts_on_return rep.1.1 noOwner
  have channel := rep.1.2
  have tx := channel.link .tx rfl
  have rx := channel.link .rx rfl
  rw [noEnds] at tx rx
  have ends : g.1.2.ends = {} := by
    cases he : g.1.2.ends with
    | mk a b => simp [he,Channel.Rights.has] at tx rx; simp [tx,rx]
  have pub : Frame.Rep (AtomicLibrary.model tk) g.2.1 (some ()) (some .observed) x.2.1 :=
    observed ▸ rep.2.1
  have ext : Frame.Rep (ProtocolLibrary.model id) g.2.2 (some true) (some .settled) x.2.2 :=
    settled ▸ rep.2.2
  refine ⟨receipts,once,ends,world.1.2.drained (by rw [ends]),?_,?_⟩
  · generalize hx : x.2.1 = localAtom at pub ⊢
    cases pub with | held h => exact ⟨_,rfl,h⟩
  · generalize hx : x.2.2 = localTxn at ext
    cases ext with | held h => exact h.2.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem source_accepted (v : UInt64) : ∃ p, Elaborate.infer rules (source v) = .ok p := by
  exact ⟨_,rfl⟩

/-- Elaboration keeps the exact source instructions, including failure blocks.
The cell read, FIFO history, heap custody and remote receipt share one trace. -/
theorem checked_service (v : UInt64) (id : Nat) (turns : List (Turn Event)) :
    ∃ state g, run (runtime 1 ticket) ((source v).map Elaborate.SourceProc.blocks)
        (.active 0 0 (start id)) shared turns = some (state,g) ∧
      Channel.Valid .word 1 g.1.2 ∧ Publish.Valid g.2.1 ∧ ProtocolLibrary.World id g.2.2 ∧
      ∀ b x, state.result? = some (b,x) →
        (model 1 ticket id).rep area mainExit x g := by
  obtain ⟨p, built⟩ := source_accepted v
  have sig := congrArg (fun (fs : List (Ctx × Ctx × Ctx)) => fs[0]?)
    (Elaborate.infer_signatures _ _ built)
  change (p.map _)[0]? = some (mainEntry,(mainExit,mainExit)) at sig
  rw [List.getElem?_map] at sig
  cases top : p[0]? with
  | none => simp [top] at sig
  | some dec =>
    have fields : (dec.entry,dec.exits) = (mainEntry,(mainExit,mainExit)) := by simpa [top] using sig
    obtain ⟨entry,exits⟩ := Prod.mk.inj fields
    have init : (model 1 ticket id).rep area mainEntry (start id) shared := by
      exact ⟨⟨System.initial_rep 3, ⟨rfl, fun _ h => h, fun _ _ => rfl, by simp [start,initial]⟩⟩,
        Frame.Rep.held True.intro, Frame.Rep.held ⟨rfl,rfl,rfl,rfl⟩⟩
    have valid : (model 1 ticket id).world shared :=
      ⟨⟨True.intro,Channel.initial_valid _ _⟩,Publish.empty_valid _,⟨by decide,Or.inl rfl⟩⟩
    obtain ⟨m,g,ran,_,good,ends⟩ := checked_run (laws 1 ticket id) (Elaborate.infer_checked _ _ built)
      top (entry ▸ init) valid turns
    rw [Elaborate.infer_erases _ _ built] at ran
    exact ⟨m,g,ran,good.1.2,good.2.1,good.2.2,fun b x ended => by
      have h := ends b x ended
      rw [exits] at h
      cases b <;> exact h⟩

private def turn (path : List Bool) (cancel ack : Bool) : Turn Event :=
  ⟨path,true,(true,true),1,⟨some ⟨true,ack⟩,cancel⟩⟩

/-- First let the receiver block on the empty FIFO. Publish and acquire under
the nested fork, then run the receiver after a word is enqueued. -/
private def schedule (cancel ack : Bool) : List (Turn Event) :=
  let tick := fun path => turn path cancel ack
  List.replicate 3 (tick []) ++ [tick [false],tick [true]] ++
    List.replicate 2 (tick [true,true]) ++ List.replicate 3 (tick [true,false]) ++
    List.replicate 5 (tick [true]) ++ List.replicate 18 (tick [false]) ++ [tick [],tick []]

structure Observation where
  ok : Bool
  received : UInt64
  publication : Nat
  released : List (Nat × Nat)
  delivered : List Protocol.Value
  applied : Nat
  settlement : List Resource.Receipt
  deriving DecidableEq, Repr

private def observe (cancel ack : Bool) : Option Observation := do
  let (state,g) ← run (runtime 1 ticket) ((source 713).map Elaborate.SourceProc.blocks)
    (.active 0 0 (start 17)) shared (schedule cancel ack)
  let (ok,x) ← state.result?
  let a ← x.2.1
  return ⟨ok, ← System.getWord? x.1.1 1, a.value, x.1.1.flatMap System.Row.terminalIds,
    g.1.2.received, g.2.2.applied, g.2.2.receipts⟩

set_option maxRecDepth 8000 in
theorem recovered_receipt : observe false false =
    some ⟨true,713,29,[(2,0)],[.word 713],1,[⟨17,.finish⟩]⟩ := rfl

set_option maxRecDepth 8000 in
theorem cancelled_receipt : observe true false =
    some ⟨false,713,29,[(2,0)],[.word 713],0,[⟨17,.abort⟩]⟩ := rfl

end Colang.Standard
