-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Plan
import Vive.C.Sync.Native.Batches

/-! Execute the validated prefix and suffix of the private C caller. A single replay budget bounds the pure blocks between interactions and the number of operations in either parent segment. Every larger budget gives the same endpoint. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Program Return concrete Term)
open Atomic (Heap)
open Scheduled (Note)
variable {p : Program} {x : Keys} {h k : Heap}

def bound (p : Program) := max (cost p) 5

theorem room (fit : bound p ≤ n) : Holds p n := Nat.le_trans (Nat.le_max_left ..) fit
theorem small (fit : bound p ≤ n) : 5 ≤ n := Nat.le_trans (Nat.le_max_right ..) fit

def answer (v : Option UInt64) (notes : List Note) (h : Heap) : Run (Return UInt64 Descriptor) := ⟨result v,notes,h⟩

def begin_ (p : Program) (n : Nat) (text symbol : String) (keys : Choices) (h : Heap) :=
  (open_ p concrete n symbol).bind (drain p n text keys · h n)

theorem run_eq : run p n text sym choices launch_ ss h = (begin_ p n text sym choices h).bind (go p n text · launch_ ss) := by
  unfold run begin_
  cases open_ p concrete n sym <;> rfl

variable (lib : Atomic.Checked text) (fit : bound p ≤ n)
include lib fit

theorem resume_path {at_ : Cursor Term Nat} (check : after p at_ rs = some (result_ ret))
    (posted : Batch h [] (notes x rs) k) (limit : rs.length ≤ 5) :
    resume p n text h (Bind.cursor x.env.map at_) = some (answer ret (notes x rs) k) := by
  obtain ⟨a,start_,finish_⟩ := Option.bind_eq_some.mp check
  have step_ := Bind.seek (preserves x.env) start_ (room fit)
  have got := drained (room fit) lib finish_ rfl posted (Nat.le_trans limit (small fit))
  rw [finalCell x] at got
  simp [resume,step_,got,endAt,answer]

variable (pl : Plan p sym cfg seed)

theorem Plan.begin_ (path : posts p pl.start_ rs = some last) (stop : pending last = false)
    (seq : Batch h keys (notes x rs) k) (limit : rs.length ≤ 5) :
    Native.begin_ p n text sym keys h = some ⟨Bind.head x.env.map last,notes x rs,k⟩ := by
  have enter_ := began pl.entry x (room fit)
  simp only [Native.begin_,enter_]
  exact drained (room fit) lib path stop seq (Nat.le_trans limit (small fit))

include pl

theorem Plan.failed (x : Keys) (allow : Bool) :
    run p n text sym (allocations x false allow) go_ ss h = some (answer none (notes x Recipe.denial) h) := by
  have at_ := pl.begin_ lib fit pl.no rfl (refusal (x := x) (keep := allow) h) (by decide)
  rw [run_eq,at_]
  rfl

theorem Plan.undone (fresh_ : h x.token = none) :
    run p n text sym (allocations x true false) go_ ss h = some (answer none (notes x (Recipe.undo seed)) h) := by
  have at_ := pl.begin_ lib fit pl.undo rfl (Native.undo fresh_) (by change 3 ≤ 5; decide)
  rw [run_eq,at_]
  rfl

theorem Plan.opening (fresh_ : Fresh h x) :
    Native.begin_ p n text sym (allocations x true true) h =
      some ⟨.fork (Bind.branch x.env.map pl.fork),notes x (Recipe.opening seed),initial x cfg h seed⟩ :=
  pl.begin_ lib fit pl.opened rfl (Native.opened fresh_.different) (by change 4 ≤ 5; decide)

theorem Plan.declined (fresh_ : Fresh h x) :
    run p n text sym (allocations x true true) false ss h =
      some (answer (some 0) (notes x (Recipe.opening seed) ++ notes x Recipe.closing) h) := by
  have last := resume_path lib fit pl.refused (decline (seed := seed) (c := cfg) fresh_) (by decide)
  simp [run_eq,pl.opening lib fit fresh_,go,together,Bind.decline,last,Run.prepend,answer]

end Vive.C.Sync.Native
