-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Runtime.Machine
import Vive.Core.Reference.Interleaving.Segments.Script
import Vive.Core.Reference.Interleaving.Execution

/-! A typed interaction updates the allocation ledger or the host.
    Every accepted transition has one duration for all admitted inputs. -/
namespace Vive.C.Sync.Trace
open Core.Reference Interleaving
open Runtime (Installed driver)
open Segments (Clock span Head Options)
open Scheduler (World Task)

structure State where
  mem : Memory
  host : Runtime.State

inductive Stream (serves : σ → α → σ → Prop) : σ → List α → σ → Prop
  | nil : Stream serves a [] a
  | cons (event : serves a msg mid) (tail : Stream serves mid xs last) : Stream serves a (msg::xs) last

theorem Stream.append (a : Stream serves s xs t) (b : Stream serves t ys u) :
    Stream serves s (xs++ys) u := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

structure Protocol (I W V Cmd Msg : Type) where
  policy : I → Core.RunPolicy
  env : I → Memory → Library.Adapter.Env W V
  interpret : I → Cmd → Msg
  serve : {text : String} → Installed text → Runtime.Choices → I → State → Msg → State → Prop

variable (op : Protocol I W V Cmd Msg) {p : Core.Checked}
variable {lib : Installed text} {e : Runtime.Choices} {x : I} {options : Options} {admit : Nat → Scheduler.Activation → Bool}

def At (x : I) (u : Head p W V) (t : Task) (w : World) (s : State) :=
  u.at (op.env x s.mem) t ∧ w.memory = s.mem

def Precise (u : Head p W V) (cmd : Cmd) (dest : Head p W V) (n : Nat) :=
  ∀ (x : I) {text : String} (lib : Installed text) (e : Runtime.Choices) (options : Options)
    (admit : Nat → Scheduler.Activation → Bool) (clk : Clock) (i : Nat) {s last t w},
    At op x u t w s → op.serve lib e x s (op.interpret x cmd) last →
    ∃ next v, Hosted.run (driver lib e) p options (op.policy x) t (w,s.host) (span clk i n) admit = .ok (next,v,last.host) ∧
      At op x dest next v last

abbrev Edge (u : Head p W V) (cmd : Cmd) := {dest : Head p W V // ∃ n, Precise op u cmd dest n}

variable {op} (read : (u : Head p W V) → (cmd : Cmd) → Option (Edge op u cmd))

@[inline] def post (u : Head p W V) (cmd : Cmd) := (read u cmd).map Subtype.val

private theorem replay (plan : List.foldlM (post read) u xs = some dest)
    (supply : Stream (op.serve lib e x) s (xs.map (op.interpret x)) last)
    (known : At op x u task w s) (clk : Clock) (i : Nat) :
    ∃ n next v, Hosted.run (driver lib e) p options (op.policy x) task (w,s.host) (span clk i n) admit = .ok (next,v,last.host) ∧
      At op x dest next v last := by
  induction xs generalizing u s task w i with
  | nil => cases plan; cases supply; exact ⟨0,_,_,rfl,known⟩
  | cons a xs ih =>
    obtain ⟨_,first,tail⟩ := Option.bind_eq_some.mp plan
    obtain ⟨z,_,rfl⟩ := Option.map_eq_some'.mp first
    obtain ⟨len,step⟩ := z.property
    cases supply with
    | cons permit more =>
      obtain ⟨_,_,semantic,after_⟩ := step x lib e options admit clk i known permit
      obtain ⟨n,k,v,ran,end_⟩ := ih tail more after_ (i+len)
      exact ⟨len+n,k,v,Segments.adjoining semantic ran,end_⟩

def Fresh (q : Segments.ProcRef p) := q.body.decl.capabilities.entry.used = false ∧ VacantLocals q.body q.body.decl.locals.length
instance : Decidable (Fresh q) := by unfold Fresh; infer_instance

theorem begin_ {env : Library.Adapter.World I W V} (ok : Fresh q)
    (a : Segments.Segment env (Segments.Cursor.first q input)) (x : I) (banks : Array System.Row) :
    Segments.Ready a.head (env x) a.length (Execution.start q.body ((env x).slots input) banks) := by
  rw [Execution.start,Entry.ungranted _ ok.1]
  exact a.sound x _ (Segments.Cursor.begins (args := input) ok.2 (env x))

theorem runs (plan : List.foldlM (post read) u xs = some dest)
    (supply : Stream (op.serve lib e x) s (xs.map (op.interpret x)) last)
    (first : Segments.Delay p (op.policy x) s.mem (u.at (op.env x s.mem)) k task)
    (mem : w.memory = s.mem) (clk : Clock) :
    ∃ n next v, Hosted.run (driver lib e) p options (op.policy x) task (w,s.host) (span clk 0 n) admit = .ok (next,v,last.host) ∧
      At op x dest next v last := by
  obtain ⟨_,_,path,stay,owned⟩ := Segments.Delay.until (d := driver lib e) (cfg := options) (admit := admit) (h := s.host)
    first mem clk 0
  obtain ⟨n,t,v,ran,done_⟩ := replay read (options := options) (admit := admit) plan supply ⟨owned,stay⟩ clk (0+k)
  exact ⟨k+n,t,v,Segments.adjoining path ran,done_⟩
end Vive.C.Sync.Trace
