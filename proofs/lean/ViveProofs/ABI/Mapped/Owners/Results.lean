-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Execution
import ViveProofs.ABI.Mapped.Host

/-! Observe the public results and allocation counters. A complete
reply contains the same ordered release identities and no remaining
owned words. The packet itself uses the ordinary tuple publication. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

open Vive.C.Scalar (TupleResult Store Destinations)
open ViveProofs.HostEntry (Initial Reported)
open ViveProofs.ABI.Tuple (Packet)

structure Counts where
  attempts : Nat
  created : Nat
  released : Array Nat
  held : Nat
  deriving DecidableEq, Repr

def observed (r : RunReport) : Counts :=
  ⟨r.allocationsAttempted,r.ownersCreated,r.ownersReleased,r.elementsHeld⟩

def counted (l : Ledger) : Counts := ⟨l.attempts,l.created,l.released,l.held⟩

def account (r : RunReport) (l : Ledger) : RunReport :=
  {r with allocationsAttempted := l.attempts,ownersCreated := l.created,ownersReleased := l.released,elementsHeld := l.held}

theorem reported (init : Initial g d xs args start_) (inOrder : Vive.Compiler.Rendered.Host.InOrder d n k)
    (done : b = true → Tuple.Complete n k slots) (preserve : final.regions = start_.regions)
    (paired : Paired l final) :
    ∃ r, Reported g d (.returned b slots) final r (Host.regions xs) ∧ r.fault = none ∧
      observed r = counted l ∧ Host.packet r = Tuple.answer n k b slots := by
  obtain ⟨raw,rep,clean,words⟩ := Host.reported_packet init inOrder done
  have ok : raw.fault = none := congrArg RunReport.fault clean
  exact ⟨account raw l,⟨rep.status,paired.attempts,paired.owners,paired.released,paired.held,
    by rw [preserve]; exact rep.external⟩,ok,rfl,words⟩

abbrev Result_ := TupleResult × Ledger

inductive Corresponds (xs : List HostInput) (style : Bool) (k : Nat) (dst : Destinations) (caller : Store) :
    Result (RunReport × Array ByteArray) → Result_ → Prop where
  | running : Corresponds xs style k dst caller (.error "value execution exhausted its instruction fuel") (.running active,book)
  | returned (ordinary : r.fault = none) (stats : observed r = counted book) (closed : Closed book)
      (words : Tuple.Reply style k dst caller result (Host.packet r)) :
      Corresponds xs style k dst caller (.ok (r,Host.regions xs)) (result,book)

def Reply (style : Bool) (k : Nat) (dst : Destinations) (caller : Store) (result : Result_)
    (pk : Option Packet) (stats : Counts) :=
  Tuple.Reply style k dst caller result.1 pk ∧ counted result.2 = stats ∧ Closed result.2

theorem Corresponds.replies (h : Corresponds xs style k dst caller src result) :
    (∃ r bs, src = .ok (r,bs) ∧ Host.packet r = pk ∧ observed r = stats) ↔ Reply style k dst caller result pk stats := by
  cases h with
  | running =>
    constructor
    · rintro ⟨_,_,bad,_⟩; cases bad
    · rintro ⟨sent,_⟩; obtain ⟨_,_,bad⟩ := sent.status; cases bad
  | returned _ counts free sent =>
    constructor
    · rintro ⟨_,_,same,rfl,rfl⟩
      cases same
      exact ⟨sent,counts.symm,free⟩
    · rintro ⟨words,match_,_⟩
      exact ⟨_,_,rfl,sent.unique words,counts.trans match_⟩

theorem publishes {wrap : Wrapper} (plain : wrap.errors = none) (form : Form wrap ctx) (rep : Holds schema space mem (results ctx.proc ok) cells slots)
    (objects : ¬wrap.byValue → Tuple.Writable (wrap.destinations heap) caller wrap.count)
    (apart : ¬wrap.byValue → Tuple.Distinct (wrap.destinations heap) wrap.count) :
    (ok = true → Tuple.Complete wrap.arity wrap.count slots) ∧
    Tuple.Reply wrap.byValue wrap.count (wrap.destinations heap) caller (wrap.observe heap caller (.returned ok cells))
      (Tuple.answer wrap.arity wrap.count ok slots) := by
  have complete : ok = true → Tuple.Complete wrap.arity wrap.count slots := by
    intro eq
    subst ok
    exact (Bodies.collected form rep).1
  have done : Bodies.Status schema ctx.proc space mem (.ok (.returned ok slots,mem)) (.returned ok cells) := ⟨_,rfl,rep⟩
  have published := Bodies.publish form done objects apart
  rw [Bodies.plain plain] at published
  exact ⟨complete,published.packet_iff.mpr ⟨_,_,rfl,complete,rfl⟩⟩

end ViveProofs.ABI.Mapped.Owners
