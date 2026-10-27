import Vive.Frame
import Vive.LinkProgram
import Vive.AtomicLibrary
import Vive.ProtocolLibrary

/-! Link the system, channel, publication and protocol libraries into the
    standard machine and describe what a closed service must return. -/
namespace Vive.Standard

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

def ticket : Publish.Ticket 3 := ⟨0, by decide⟩
def initial (n id : Nat) : Local := ((System.initial n,{owned := .both}),some {},some (some id))
def shared : Shared 3 := (((),{}),Publish.Raw.empty 3,{})
def territory (n : Nat) : Territory := ((List.range n,.both),some (),some true)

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

end Vive.Standard
