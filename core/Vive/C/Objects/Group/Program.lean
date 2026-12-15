-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Group.Bindings
import Vive.C.Objects.Machine.Index

namespace Vive.C.Objects.Group
open Machine (Code Slots Frame Status Bases extents)
abbrev Resolver := String → Option Code

structure Saved (W : Type := Code) where
  code : W
  slots : Slots
  bindings : List Route
  site : Invocation
  handles : Bool

inductive Next (W : Type := Code) where
  | go (c : W) (f : Frame) (stack : List (Saved W))
  | returned (ok : Bool) (slots : Slots) (heap : Memory)
  | fault (slots : Slots) (heap : Memory)
  | undefined

def Next.visible : Next W → Status
  | .go _ f _ => .running f
  | .returned flag s m => .returned flag s m
  | .fault s m => .fault s m
  | .undefined => .undefined

def invoke (code : W → Code) (resolve : String → Option W) (self : W) (s : Slots) (m : Memory) (ks : List (Saved W))
    (site : Invocation) (handles := false) : Option (Next W) := do
  if ← site.rejected (Machine.lookup (code self).worker.vars s) then
    return .go self ⟨site.refusal,s,m⟩ ks
  let next ← resolve site.symbol
  let ps ← routes (code self).worker.vars (code next).worker.params site
  let supplied ← gather (code self).worker.vars s ps
  return .go next (Machine.initial (code next) (Machine.inherit supplied) m) (⟨self,s,ps,site,handles⟩ :: ks)

abbrev enter := invoke (id : Code → Code)

def leave (ok : Bool) (s : Slots) (m : Memory) : List (Saved W) → Next W
  | [] => .returned ok s m
  | k :: rest => .go k.code ⟨k.site.exit ok,restore k.slots s k.bindings,m⟩ rest

/-- Follow a negative status through the actual suspended callers.
    An ordinary boolean test takes the successful edge on -1. Each
    parsed signed handler has inert cleanup and returns -1 again. -/
def unwind (s : Slots) (m : Memory) : List (Saved W) → Next W
  | [] => .fault s m
  | k :: rest =>
    if k.handles then unwind (restore k.slots s k.bindings) m rest
    else leave true s m (k :: rest)

def update (w : W) (ks : List (Saved W)) : Status → Next W
  | .undefined => .undefined
  | .running f => .go w f ks
  | .fault slots m => unwind slots m ks
  | .returned ok slots m => leave ok slots m ks

/-- Read a range of named members or write a complete struct. The
    values follow declaration order without assigned byte offsets. -/
def product (op : Mapped.Body.ProductMove) (s : Slots) : Option Slots :=
  if op.pack then do
    let fields ← op.fields.mapM fun i => s[i]?.join
    return s.set! op.object (some (.array fields))
  else do
    let .array fields ← s[op.object]?.join | none
    guard (op.first + op.fields.length ≤ fields.length)
    return (op.fields.zip (fields.drop op.first)).foldl (fun acc (i,v) => acc.set! i (some v)) s

/-- Execute one C block, including an actual worker call or return.
    A suspended function saves its local cells. Byte storage is
    passed directly through the entire current stack. -/
def perform (code : W → Code) (resolve : String → Option W) (base : Bases)
    (w : W) (f : Frame) (ks : List (Saved W)) : Option Statement → Next W
  | none => .undefined
  | some .fault => unwind f.slots f.heap ks
  | some (.call site handles) => (invoke code resolve w f.slots f.heap ks site handles).getD .undefined
  | some (.local_ b) => ((b.eval (code w).worker.vars f.slots (ks.map Saved.slots) base f.heap).map (Next.go w · ks)).getD .undefined
  | some (.product move label) => match product move f.slots with
    | none => .undefined
    | some slots => .go w ⟨label,slots,f.heap⟩ ks
  | some (.atom b) => update w ks ((b.eval (code w).worker.vars f.slots f.heap base).getD .undefined)

def step (resolve : Resolver) (base : Bases) (w : Code) (f : Frame) (ks : List Saved) :=
  perform id resolve base w f ks (lookup w f.label)

def advance (step_ : W → Frame → List (Saved W) → Next W) : Nat → Next W → Next W
  | n+1,.go w f ks => advance step_ n (step_ w f ks)
  | _,v => v

abbrev walk (resolve : Resolver) (base : Bases) := advance (step resolve base)

def begin_ (code : W → Code) (resolve : String → Option W) (name : String) (args : Slots) (m : Memory) :=
  match resolve name with
  | none => Next.undefined
  | some w => .go w (Machine.initial (code w) args m) []

abbrev start := begin_ (id : Code → Code)

def state (u : TranslationUnit) (name : String) (base : Bases) (fuel : Nat) (s : Slots) (m : Memory) :=
  let resolve := (Machine.Index.prepare u).resolve
  walk resolve base fuel (start resolve name s m)

theorem state_eq (u : TranslationUnit) (name : String) (base : Bases) (fuel : Nat) (s : Slots) (m : Memory) :
    state u name base fuel s m = walk (Machine.parse u) base fuel (start (Machine.parse u) name s m) := by
  simp [state,Machine.Index.exact]

def run (u : TranslationUnit) (name : String) (base : Bases) (fuel : Nat) (s : Slots) (heap : Memory) :=
  (state u name base fuel s heap).visible

end Vive.C.Objects.Group
