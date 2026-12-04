-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Transfer.Visit
import Vive.Core.Reference.Provider.ReplayComplete

/-! A single synchronous call with a deterministic provider
    reply. From its entered, prepared frame, check both
    continuations and derive existence and uniqueness of
    the actual invocation’s return. -/
namespace Vive.Core.Reference.Library.Transfer

open Adapter (Env World Template Reader Binding)
open Provider (Oracle Execution)
variable {W V I : Type} {e : World I W V} {oracle : Oracle σ}

def Replied (oracle : Oracle σ) (name : String) (args : Slots) (m : Memory) (h : σ)
    (ret : Reference.Effect) (k : σ) := ∀ out after, oracle (.external name) args m h out after ↔ out = ret ∧ after = k

theorem Visit.replied (c : Visit e p q pt name args 0) (cells : Template W V)
    (response : Replied oracle name ((e x).slots args) ((e x).memory 0) h ⟨b,(e x).slots cells,(e x).memory 0⟩ k) :
    Execution p (e x).policy oracle (pt.at q (e x)) [] ((e x).memory 0) h stop mem last ↔
      Execution p (e x).policy oracle ((c.next b cells).at q (e x)) [] ((e x).memory 0) k stop mem last := by
  have has := (Binding.whole e c.call.pre.out c.call.positions).prepare x
  have first := c.call.pre.runs (oracle := oracle) (h := h) (stop := stop) (mem := mem) (k := last) x
  apply first.trans
  rw [Execution.invoked (f := Adapter.site e q c.call.pc c.call.pre.out x) c.call.here has c.call.found]
  have ret := (e x).restore_slots c.call.pre.out cells c.call.positions (fun _ _ => rfl)
  simp only [Provider.Invocation,c.call.native,Binding.whole,c.call.args,c.memory_]
  unfold Replied at response
  simp only [response]
  have slots : ((e x).slots (c.next b cells).slots) = _ := ret
  constructor
  · rintro ⟨_,_,_,⟨_,⟨rfl,rfl⟩,rfl,rfl⟩,rest⟩
    rw [Point.at,slots]
    exact rest
  · intro rest
    rw [Point.at,slots] at rest
    exact ⟨_,_,_,⟨_,⟨rfl,rfl⟩,rfl,rfl⟩,rest⟩

structure Exchange (e : World I W V) (p : Checked) (q : CheckedProc) (name : String) (inputs args : Template W V)
    (reply : Bool → Template W V) (ret : Bool → Bool) (values : Bool → Template W V) where
  vacant : VacantLocals q q.decl.locals.length
  visit : Visit e p q (Point.first q inputs) name args 0
  finish : ∀ b, Finish e p q (visit.next b (reply b)) (ret b) (values b)

def exchange? [DecidableEq W] [DecidableEq V] (r : Reader e p) (q : CheckedProc) (name : String)
    (inputs args : Template W V) (reply : Bool → Template W V) (ret : Bool → Bool) (values : Bool → Template W V) :
    Option (Exchange e p q name inputs args reply ret values) := do
  guard (q.decl.args.length == inputs.size)
  if h : VacantLocals q q.decl.locals.length then
    let go ← visit? r q (Point.first q inputs) name args
    let yes ← finish? r q (go.next true (reply true)) (ret true) (values true)
    let no ← finish? r q (go.next false (reply false)) (ret false) (values false)
    return ⟨h,go,fun | true => yes | false => no⟩
  none

def Unique (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (q : CheckedProc) (args : Slots)
    (m : Memory) (h : σ) (tag : Bool) (out : Slots) (k : σ) :=
  ∃ slots, Prefix out slots ∧ ∀ stop mem last,
    Execution p policy oracle (Machine.frame q args) [] m h stop mem last ↔ stop = .returned tag slots ∧ mem = m ∧ last = k

theorem Exchange.unique (s : Exchange e p q name inputs args resp tag out)
    (response : Replied oracle name ((e x).slots args) ((e x).memory 0) h ⟨b,(e x).slots (resp b),(e x).memory 0⟩ k) :
    Unique p (e x).policy oracle q ((e x).slots inputs) ((e x).memory 0) h (tag b) ((e x).slots (out b)) k := by
  have eq : (Point.first q inputs).at q (e x) = Machine.frame q ((e x).slots inputs) := by
    simp [Point.first,Point.at,(e x).enter _ s.vacant,Machine.frame]
  obtain ⟨slots,run_,seen⟩ := (s.finish b).runs x
  exact ⟨slots,seen,fun _ _ _ => eq ▸ (s.visit.replied _ response).trans (Execution.ordinary_iff run_)⟩

def Replays (d : Provider.Driver σ) (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args : Slots)
    (m : Memory) (h : σ) (tag : Bool) (out : Slots) (k : σ) :=
  ∃ vals, Prefix out vals ∧ ∃ fuel, ∀ n, fuel ≤ n →
    (d.run p policy n (Machine.frame q args) [] m h).map Subtype.val = .ok (.returned tag vals,m,k)

theorem Unique.replays {d : Provider.Driver σ} (h : Unique p policy d.oracle q args m init tag out k) (same : d.coherent) :
    Replays d p policy q args m init tag out k := by
  obtain ⟨slots,see,iff_⟩ := h
  have ran := (iff_ (.returned tag slots) m k).mpr ⟨rfl,rfl,rfl⟩
  obtain ⟨limit,step⟩ := ran.replay same
  exact ⟨slots,see,limit,fun n fit => by rw [step n fit]; rfl⟩

end Vive.Core.Reference.Library.Transfer
