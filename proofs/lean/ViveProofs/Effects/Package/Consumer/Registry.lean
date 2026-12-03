-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Nominal.Transfer

/-! A provider's qualified reference relies on the selected supplier
    at its exact package origin. Other lexical module names in the
    consumer can refer to different definitions. -/
namespace ViveProofs.Effects.Package.Consumer
open Vive.Surface Vive.Surface.Package
open Inference.Package.Nominal (Needs Used Snapshot)
open Catalog (TypeKeys)

inductive Supplier (s : Scope) (owner : Interface) : Interface → Prop where
  | same : Supplier s owner owner
  | archive (copy : Snapshot s owner restored) : Supplier s owner restored

theorem Supplier.address (p : Supplier s m rep) : rep.package = m.package ∧ rep.name = m.name := by
  cases p with
  | same => exact ⟨rfl,rfl⟩
  | archive take => exact ⟨take.package,take.name⟩

def Spelled (q : String) (m : Interface) := '/' ∉ q.toList ∨ q = m.origin

def Supplies (s t : Scope) (m : Interface) :=
  ∀ q owner, Used m q → s.binding? m q = .ok owner → Spelled q owner ∧ ∃ v, t.modules[owner.origin]? = some v ∧ Supplier s owner v

theorem lexical {q : String} (good : Coherent t) (simple : '/' ∉ q.toList) : t.modules[q]? = none := by
  cases named : t.modules[q]? with
  | none => rfl
  | some v =>
    rw [good.origin _ _ named] at simple
    simp [Interface.origin] at simple

def Acquired (s : Scope) := ∀ m, Known s m → TypeKeys m

structure Ready (s t : Scope) (src recv : Interface) : Prop where
  producer : Coherent s
  receiver : Coherent t
  keys : Acquired s
  capture : Snapshot s src recv
  known : Known s src
  providers : Supplies s t src

structure Bound (s t : Scope) (q : String) (recv owner actual : Interface) : Prop where
  supplier : Supplier s owner actual
  types : TypeKeys owner
  selected : t.binding? recv q = .ok actual
  key : (s.modules[q]?).isSome = (t.modules[q]?).isSome

theorem Ready.bind (h : Ready s t src recv) (used : Used src q) (slot : s.binding? src q = .ok owner) :
    ∃ next, Bound s t q recv owner next := by
  obtain ⟨spell,v,hit,source_⟩ := h.providers q owner used slot
  have known_ := ((binding_iff h.producer).mp slot).known h.producer
  have sure := h.capture.rebind used slot h.receiver spell
  rw [hit] at sure
  have final_ : t.binding? recv q = .ok v := by
    cases ans : t.binding? recv q with
    | error e => simp [ans,Except.toOption] at sure
    | ok w => rw [ans] at sure; cases Option.some.inj sure; rfl
  refine ⟨v,source_,h.keys _ known_,final_,?_⟩
  rcases spell with clean | rfl
  · rw [lexical h.producer clean,lexical h.receiver clean]
  · rw [show s.modules[owner.origin]? = some owner from known_,hit]
    rfl

end ViveProofs.Effects.Package.Consumer
