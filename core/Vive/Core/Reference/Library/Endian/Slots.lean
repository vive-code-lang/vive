-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Phase
import Vive.Core.Reference.Library.Adapter.Structure

/-! Valid widths and loop counters are constants within their
    path. Only the view, decoded prefix and remaining digits
    need symbolic values. The memory index counts completed stores. -/
namespace Vive.Core.Reference.Library.Endian

open Adapter
inductive Mark where
  | input | len | rem (k : Nat) | digit (k : Nat) | acc (k : Nat) | part (k : Nat) | octet (k : Nat)
  | low (n i : Nat) | raised (n i : Nat)
  deriving DecidableEq
abbrev Key := Number Mark
abbrev Part := Payload Mark (Option Nat)
abbrev Frame := Structured Mark (Option Nat)
abbrev Slot := Symbol Mark Part
def key : Route → Key | .short w | .run w _ => .lit (size w).toUInt64 | _ => .ref .input
def accumulator (k : Nat) : Key := if k=0 then .lit 0 else .ref (.acc k)
def ordered (s : Format) (f : Octets) (n : Nat) := fun i => f (index s n i)
def values (s : Format) (r : Request) : Env Mark (Option Nat) where
  scalar
    | .input => r.width | .len => r.view.length.toUInt64
    | .rem k => remaining r.value k | .digit k => (byte r.value k).toUInt64
    | .acc k => assembled s r.data k | .part k => assembled s r.data k <<< 8 | .octet k => (r.data k).toUInt64
    | .low n i => assembled .little (ordered s r.data n) i
    | .raised n i => (ordered s r.data n i).toUInt64 <<< (bits i).toUInt64
  object | none => .byteView r.view | some i => .octet (byte r.value i)
  memory i := put s r.view r.x r.n r.mem i
  policy := r.policy
abbrev env (s : Format) (t : Route) := fun x : Input t => (values s x.val).structured

theorem widthArg (s : Format) (t : Route) (x : Input t) : (env s t x).number (key t) = x.val.width := by
  cases t
  · rfl
  · rfl
  all_goals
    simp only [key,Env.number]
    rw [(path x).1]; exact UInt64.ofNat_toNat
theorem accArg (s : Format) (t : Route) (x : Input t) (i : Nat) :
    (env s t x).number (accumulator i) = assembled s x.val.data i := by cases i <;> rfl

def args_ (q : Operation) (t : Route) (a b : Slot) : Frame :=
  form q (.object (.atom none)) (.word (key t)) (.word (.ref (.rem 0))) a b
def lit (n : UInt64) : Slot := .word (.lit n)
def begin (q : Operation) (t : Route) := args_ q t .vacant .vacant
def result (q : Operation) (t : Route) : Slot := if q = .read then .word (.ref (.acc (width t))) else .word (key t)
def answer (q : Operation) (t : Route) := match status q t with
  | .invalid => begin q t
  | .short => args_ q t (lit 1) (lit 0)
  | .wide => args_ q t (lit 1) (lit 1)
  | .ready => args_ q t (lit 0) (result q t)
def stores (q : Operation) (t : Route) := if status q t = .ready ∧ q=.write then width t else 0
def pattern (q : Operation) (t : Route) : Pattern Mark Part :=
  ⟨begin q t,status q t != .invalid,answer q t,stores q t⟩

private theorem given (s : Format) (t : Route) (x : Input t) :
    (env s t x).scalar (.rem 0) = x.val.value := initial ..
private theorem render (q : Operation) (s : Format) (t : Route) (x : Input t) (a b) :
    let e := env s t x
    e.slots (args_ q t a b) = frame q x.val (e.value a) (e.value b) := by
  dsimp only
  have width_ : (env s t x).value (.word (key t)) = word x.val.width := congrArg word (widthArg s t x)
  have val_ : (env s t x).value (.word (.ref (.rem 0))) = word x.val.value := congrArg word (given s t x)
  unfold frame args_ form
  split <;> simp only [Env.slots,List.map_toArray,List.map_cons,List.map_nil,width_,val_] <;> rfl

private theorem payload (q : Operation) (s : Format) (t : Route) (x : Input t) (h : status q t=.ready) :
    (env s t x).value (result q t) = word (returned s q x.val) := by
  unfold result returned
  split
  · rw [complete x h]; rfl
  · exact congrArg word (widthArg s t x)
private theorem out (q : Operation) (s : Format) (t : Route) (x : Input t) :
    (env s t x).slots (answer q t) = output s q x.val := by
  unfold output answer
  rw [selected x q]
  cases h : status q t <;> simp only [begin,render]
  all_goals first | rfl | rw [payload q s t x h]; rfl

private theorem memory (q : Operation) (s : Format) (t : Route) (x : Input t) :
    (env s t x).memory (stores q t) = final s q x.val := by
  unfold stores final; rw [selected x q]
  split
  · rename_i yes; rw [complete x yes.1]; rfl
  · rfl
theorem describes (q : Operation) (s : Format) (t : Route) (x : Input t) :
    (pattern q t).eval (env s t x) = spec s q x.val := by
  unfold Pattern.eval pattern spec
  simp only [selected x q,out,begin,render,memory]; rfl

end Vive.Core.Reference.Library.Endian
