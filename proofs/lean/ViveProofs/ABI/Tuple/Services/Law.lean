-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Services.Publication

/-! Both directions of whole-call correspondence, including
    arbitrary changes to the provider state on a refusing return. -/
namespace ViveProofs.ABI.Tuple.Services
open Vive.Core Reference Native.ScalarC.Hosted
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Service responses)
open Vive.Compiler.ValueABI (entryArgs Words)
open Vive.Compiler.ValueABI.Rendered.Services (Call)
open Renderer.Hosted (Original Linked)
variable {w : Words} {svc : Service σ} {start : σ} {dst : Destinations} {caller : Store}

abbrev Driver σ := Nat → TupleResult × σ
abbrev Returns (f : Driver σ) (flag : Bool) (fields : Option (List Int)) (store : Store) (last : σ) :=
  ∃ fuel, f fuel = (.returned flag fields store,last)

abbrev Source (src : Checked) (root : String) (n k : Nat) (policy : RunPolicy) (svc : Service σ)
    (w : Words) (m : Memory) (start : σ) :=
  Original src root policy (responses svc) (entryArgs n (n+k) w) m start

structure Agreement (source : Renderer.Optimization.Observation → Memory → σ → Prop)
    (n k : Nat) (style : Bool) (m : Memory) (dst : Destinations) (caller : Store) (f : Driver σ) : Prop where
  source_to_c : ∀ {obs endMem last}, source obs endMem last →
    endMem = m ∧ ∃ b fields store, Returns f b fields store last ∧ Receipt style dst caller n k (.returned b fields store) obs
  c_to_source : ∀ {b fields store last}, Returns f b fields store last →
    ∃ obs, source obs m last ∧ Receipt style dst caller n k (.returned b fields store) obs

abbrev Law (src : Checked) (root : String) (n k : Nat) (style : Bool) (policy : RunPolicy)
    (svc : Service σ) (w : Words) (m : Memory) (start : σ) :=
  Agreement (Source src root n k policy svc w m start) n k style m

variable (c : Call src tgt root n k style action)

abbrev run (svc : Service σ) (w : Words) (dst : Destinations) (caller : Store) (start : σ) : Driver σ :=
  fun fuel => Public c.product.unit svc (args w n) dst caller fuel start

abbrev Replays (svc : Service σ) (w : Words) (dst : Destinations) (caller : Store) (start : σ) (f : Driver σ) :=
  ∀ {ok fields store last}, Returns f ok fields store last ↔
    ∃ b s, Linked c.product.unit (adapter c).target (storage c w) (responses svc) start b s last ∧
      (adapter c).finish dst caller (.returned b s) = .returned ok fields store

theorem plays (ranges : DestinationsOK (adapter c) dst) : Replays c svc w dst caller start (run c svc w dst caller start) :=
  finishes c.last c.public_.parsed (found c) c.called (allowed c ranges)

variable (host : Supplies (catalog src) (responses svc)) (objects : Objects (adapter c) dst caller)
  (ranges : DestinationsOK (adapter c) dst)
include host objects ranges

theorem law (real : Replays c svc w dst caller start f) : Law src root n k style policy svc w m start dst caller f := by
  constructor
  · intro obs endMem last source
    obtain ⟨same,b,dest,hit,pub_⟩ := Renderer.Hosted.source_to_c c.certified (inputs c w) (initial c w) host source
    have sent := published c objects ranges pub_
    obtain ⟨out,fields,store,done⟩ := Profiles.observed sent
    exact ⟨same,out,fields,store,real.mpr ⟨b,dest,hit,done⟩,done ▸ sent⟩
  · intro b fields store last done
    obtain ⟨flag,work,prog,eq⟩ := real.mp done
    obtain ⟨obs,exec_,pub_⟩ := Renderer.Hosted.c_to_source c.certified (inputs c w) (initial c w) host prog policy m
    exact ⟨obs,exec_,eq ▸ published c objects ranges pub_⟩

theorem correspondence : Law src root n k style policy svc w m start dst caller (run c svc w dst caller start) :=
  law c host objects ranges (plays c ranges)

end ViveProofs.ABI.Tuple.Services
