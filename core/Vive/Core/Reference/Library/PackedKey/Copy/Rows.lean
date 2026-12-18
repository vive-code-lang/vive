-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Frames

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter

def raw (s : Slots) (x : Input) (k : Key) (lim h : UInt64) : Slots :=
  (savedSlots 54 s).set! 0 none |>.set! 1 (some (ContentKey.view x.src)) |>.set! 2 (word x.index)
    |>.set! 3 (word x.start) |>.set! 4 (word x.count) |>.set! 5 (some (.reference x.src.data.owner))
    |>.set! 9 (some k.data.owner) |>.set! 10 (word x.dest.size) |>.set! 12 (word lim)
    |>.set! 14 (word h) |>.set! 52 none |>.set! 53 (word 0)
def counts (s : Slots) (x : Input) (k : Key) (rd g t : UInt64) :=
  (raw s x k x.srcEnd.toUInt64 x.head.toUInt64).set! 19 (word rd) |>.set! 20 (word g) |>.set! 22 (word t)
def indices (s : Slots) (x : Input) (k : Key) (a b amt : UInt64) :=
  (counts s x k x.read.toUInt64 x.groups.toUInt64 x.tail.toUInt64).set! 27 (word a)
    |>.set! 28 (word b) |>.set! 30 (word amt)
def stable (s : Slots) (x : Input) (k : Key) :=
  indices s x k (x.cell 0).toUInt64 (x.slot 0).toUInt64 (Endian.bits x.amount).toUInt64
def runAt (x : Input) (s : Slots) (b : Bool) (carry pos : UInt64) : Flow.Site Slots Memory :=
  if b then ⟨44,(s.set! 32 (word carry)).set! 35 (word pos),x.mem⟩ else ⟨61,s.set! 46 (word pos),x.mem⟩

variable (c : Cursor) (s : Slots)
def saved := (values c).withSaved s

theorem number (f : F) : (saved c s).value (num f)=word (eval c f) :=
  congrArg word (Formula.asNumber_eq (env c) f)
theorem renderBase (k u v) : (saved c s).slots (base k u v)=raw s c.x (c.store k) (eval c u) (eval c v) := by
  simp only [base,Env.put,Env.privateSlots,number];rfl
theorem renderPlan (k u v w) :
    (saved c s).slots (packed k u v w)=counts s c.x (c.store k) (eval c u) (eval c v) (eval c w) := by
  simp only [packed,Env.put,renderBase,number];rfl
theorem renderReady (k u v w) :
    (saved c s).slots (ready k u v w)=indices s c.x (c.store k) (eval c u) (eval c v) (eval c w) := by
  simp only [ready,Env.put,renderPlan,number];rfl
theorem renderFixed (k) : (saved c s).slots (fixed k)=stable s c.x (c.store k) := renderReady c s ..
theorem renderLoop (b f u v) :
    (loop b f u v).eval (saved c s)=runAt c.x ((saved c s).slots f) b (eval c u) (eval c v) := by
  cases b <;>simp only [loop,Bool.false_eq_true,↓reduceIte,Flow.Site.eval,Env.put,number] <;>rfl

theorem renderRow (k) (keep : (c.store k).size=c.x.dest.size) :
    (values c).slots (row k)=c.x.args (c.store k) := by
  change #[some (Value.record [_,.word c.x.dest.size]),_,_,_,_]=_
  rw [←keep];rfl
end Vive.Core.Reference.Library.PackedKey.Copy
