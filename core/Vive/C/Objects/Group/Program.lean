-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Group.Bindings

namespace Vive.C.Objects.Group
open Machine (Code Slots Frame Status Bases extents)
open Scalar (Invocation)
abbrev Resolver := String → Option Code

structure Saved where
  code : Code
  slots : Slots
  bindings : List Route
  site : Invocation

inductive Next where
  | go (c : Code) (f : Frame) (stack : List Saved)
  | returned (ok : Bool) (slots : Slots) (heap : Memory)
  | undefined

def Next.visible : Next → Status
  | .go _ f _ => .running f
  | .returned flag s m => .returned flag s m
  | .undefined => .undefined

def enter (resolve : Resolver) (self : Code) (s : Slots) (m : Memory) (ks : List Saved)
    (site : Invocation) : Option Next := do
  let next ← resolve site.symbol
  let ps ← routes self.worker.vars next.worker.params site
  let supplied ← gather s ps
  return .go next (Machine.initial next supplied m) (⟨self,s,ps,site⟩ :: ks)

def leave (ok : Bool) (s : Slots) (m : Memory) : List Saved → Next
  | [] => .returned ok s m
  | k :: rest => .go k.code ⟨k.site.exit ok,restore k.slots s k.bindings,m⟩ rest

def update (w : Code) (ks : List Saved) : Status → Next
  | .undefined => .undefined
  | .running f => .go w f ks
  | .returned ok slots m => leave ok slots m ks

/-- Execute one C block, including an actual worker call or return.
    A suspended function saves its local cells. Byte storage is
    passed directly through the entire current stack. -/
def step (resolve : Resolver) (base : Bases) (w : Code) (f : Frame) (ks : List Saved) :=
  match lookup w f.label with
  | none => Next.undefined
  | some (.call site) => (enter resolve w f.slots f.heap ks site).getD .undefined
  | some (.local_ b) => ((b.eval w.worker.vars f.slots base f.heap).map (Next.go w · ks)).getD .undefined
  | some (.atom b) => update w ks ((b.eval w.worker.vars f.slots f.heap base).getD .undefined)

def walk (resolve : Resolver) (base : Bases) : Nat → Next → Next
  | n+1,.go w f ks => walk resolve base n (step resolve base w f ks)
  | _,v => v

def start (u : TranslationUnit) (name : String) (args : Slots) (m : Memory) :=
  match Machine.parse u name with
  | none => Next.undefined
  | some w => .go w (Machine.initial w args m) []

def state (u : TranslationUnit) (name : String) (base : Bases) (fuel : Nat) (s : Slots) (m : Memory) :=
  walk (Machine.parse u) base fuel (start u name s m)

def run (u : TranslationUnit) (name : String) (base : Bases) (fuel : Nat) (s : Slots) (heap : Memory) :=
  (state u name base fuel s heap).visible

end Vive.C.Objects.Group
