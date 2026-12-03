-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Trace

/-!
# Reaching a lexical action

A prefix follows a current invocation. When a call has replied, its
complete public tree and resulting states belong to the prefix.
To inspect a call still in progress, descend to its retained body.
Each such descent leaves a caller awaiting that invocation.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
open Core Reference Marked

structure Focus (σ : Type) where
  name : String
  args : Slots
  prior : List Exchange
  mem : Memory
  host : σ

def Focus.start (name : String) (args : Slots) (mem : Memory) (host : σ) : Focus σ := ⟨name,args,[],mem,host⟩

def Focus.next (f : Focus σ) (p : Program) := p.Next f.name f.args f.prior

def Focus.received (f : Focus σ) (r : Exchange) (m : Memory) (h : σ) :=
  {f with prior := f.prior ++ [r], mem := m, host := h}

inductive Event (σ : Type) where
  | enter (target : String) (args : Slots)
  | reply (r : Exchange) (body : Tree σ) (mem : Memory) (host : σ)

inductive Move (p : Program) (supply : Supply σ) (a : Focus σ) : Event σ → Focus σ → Prop where
  | enter (request : a.next p (.request (.procedure target) xs)) (retained : (p.definition target).isSome) :
      Move p supply a (.enter target xs) (.start target xs a.mem a.host)
  | call (request : a.next p (.request (.procedure target) xs))
      (child : ProducesTree p supply target xs a.mem a.host bit result mem state tree) :
      Move p supply a (.reply (answer target xs bit result) tree mem state) (a.received (answer target xs bit result) mem state)
  | item (request : a.next p (.request (.item i) #[x,y])) (step : Exchange.replace i x y = some r) :
      Move p supply a (.reply r .external a.mem a.host) (a.received r a.mem a.host)
  | release (request : a.next p (.request .release #[some v])) :
      Move p supply a (.reply (.release (some v)) .external (Reference.release v a.mem) a.host)
        (a.received (.release (some v)) (Reference.release v a.mem) a.host)
  | text (request : a.next p (.request .textEq #[x,y])) (compared : equalText a.mem x y = some bit) :
      Move p supply a (.reply (.textEq x y bit) .external a.mem a.host) (a.received (.textEq x y bit) a.mem a.host)

inductive Walk (move : α → β → α → Prop) : α → List β → α → Prop where
  | here : Walk move a [] a
  | cons (first : move a label b) (more : Walk move b labels c) : Walk move a (label :: labels) c

def Reach (p : Program) (supply : Supply σ) (a : Focus σ) (events : List (Event σ)) (b : Focus σ) (point : Observation) :=
  Walk (Move p supply) a events b ∧ b.next p point

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
