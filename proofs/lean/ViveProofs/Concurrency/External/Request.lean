-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Full.Visit
import Vive.Core.Reference.Interleaving.Runnable.Plan

/-! # A request at the selected foreign call

    The ordinary hosted scheduler can be inspected with a driver that
    records the request and suspends. The request is the declaration,
    prepared values and memory that the real driver receives. The
    continuation updates only the selected worker before restoring
    its surrounding joins. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Vive.Compiler.Correspondence.Scheduling (Branch)
open FrameOccupancy.Composition (Inputs)
open Hosted (focus)

abbrev Stock := Task × World
abbrev Answer := Option Effect
abbrev Continue := Answer → Stock

structure Request where
  declaration : Proc
  values : Slots
  memory : Memory

def listen : Driver (Option Request) := fun d vals m _ => .ok (none,some ⟨d,vals,m⟩)

def inspect (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (i : Nat) (w : World) (t : Task)
    (admit : Activation → Bool := fun _ => true) :=
  Hosted.step listen p cfg policy i (w,none) t admit

def Request.reply (r : Request) (driver : Driver σ) (host : σ) := driver r.declaration r.values r.memory host

def Request.valid (r : Request) (p : Checked) (response : Answer) :=
  ∀ out, response = some out → Provider.Contract (Provider.stored p.records) r.declaration r.values r.memory out

def Request.typed (r : Request) (p : Checked) (names : List String) :=
  ∃ q, Hosted.Registered p names q ∧ q.decl.nativeLeaf.isSome ∧ r.declaration = q.decl ∧ Inputs p.records q.decl r.values

def applied (k : Continue) (r : Answer × σ) :=
  let (task,store) := k r.1
  (task,store,r.2)

def resume (a : Activation) (w : World) (args : List Nat) (parents : List (Nat × ByteView)) (y n : Nat) : Continue
  | none => (.active a,w)
  | some out => (.active {a with frame := Provider.resume a.frame args parents y n out},{w with memory := out.mem})

/-- Exact issuance at a successful preflight and a resolved native
    target. A path is the list of left/right decisions at nested joins. -/
inductive Issued (p : Checked) (w : World) : Task → List Bool → Request → Continue → Prop where
  | here (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
      (prepared : prepareCall a.frame.slots xs ws = .ok (some (values,parents)))
      (resolved : Machine.findProc p name = .ok child) (native : child.decl.nativeLeaf = some leaf) :
      Issued p w (.active a) [] ⟨child.decl,values,w.memory⟩ (resume a w xs parents y n)
  | nested (b : Branch) (issued : Issued p w t path req k) :
      Issued p w (b.place t) ((b.side == .right)::path) req (b.nest ∘ k)

theorem Issued.suspended (h : Issued p w t path r k) : k none = (t,w) := by
  induction h with
  | here => rfl
  | nested b _ ih => exact congrArg b.nest ih

theorem Issued.memory (h : Issued p w t path r k) : r.memory = w.memory := by
  induction h <;> first | rfl | assumption

theorem Issued.location (h : Issued p w t path r k) :
    ∃ a original, focus path t = some a ∧ Issued p w (.active a) [] r original := by
  induction h with
  | here site ready found native => exact ⟨_,_,rfl,.here site ready found native⟩
  | nested b _ ih =>
    obtain ⟨a,orig,eq,issued⟩ := ih
    refine ⟨a,orig,?_,issued⟩
    obtain ⟨_,_,_,side,_⟩ := b
    cases side <;> exact eq

theorem Issued.typed (h : Issued p w t path r k)
    (known : ∀ a, focus path t = some a → Hosted.Site src p names a.frame) : r.typed p names := by
  induction h with
  | here site prepared resolved native =>
    obtain ⟨registered,inputs⟩ := (known _ rfl).call site resolved prepared
    exact ⟨_,registered,by rw [native]; rfl,rfl,inputs⟩
  | nested b _ ih =>
    apply ih
    intro a eq
    apply known
    obtain ⟨_,_,_,side,_⟩ := b
    cases side <;> exact eq

def Internal (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (tick : Nat) (admit : Activation → Bool)
    (t : Task) (w : World) (u : Task) (v : World) :=
  ∀ {σ : Type} (driver : Driver σ) host, Hosted.step driver p cfg policy tick (w,host) t admit = .ok (u,v,host)

def Uses (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (tick : Nat) (admit : Activation → Bool)
    (t : Task) (w : World) (r : Request) (k : Continue) :=
  ∀ {σ : Type} (driver : Driver σ) host, Hosted.step driver p cfg policy tick (w,host) t admit = (r.reply driver host).map (applied k)

inductive Interaction (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (tick : Nat) (admit : Activation → Bool)
    (t : Task) (w : World) : Task → World → Option Request → Prop where
  | local_ (run : Internal p cfg policy tick admit t w u z) : Interaction p cfg policy tick admit t w u z none
  | call (query : Issued p w t path r k) (use_ : Uses p cfg policy tick admit t w r k) :
      Interaction p cfg policy tick admit t w t w (some r)

end ViveProofs.Concurrency.External
