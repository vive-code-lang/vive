-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Incoming.Signature

namespace Vive.Core.Native.ObjectC.Incoming
open Reference Reference.Interleaving
open Machine (Kind Scope)
open C.Objects (View)
open C.Objects.Public (Arguments Binding Admitted)
open C.Objects.Incoming (Header writes extent)
open C.Objects.Machine (Bases)
variable {i : Nat} {args : Arguments}

def pair (d : View) : Binding := .input ⟨d.region,d.start⟩ d.length

/-- Logical values supplied by the caller in its physical storage.
    A nonempty slice offers a normalized packed value at each index.
    The empty caller slice may carry a null pointer. Pairwise address
    separation is derived from the wrapper's own preflight. -/
inductive Payload (as : Machine.Requirements) (base : Bases) (m : Memory) : Kind → Value → Binding → Prop where
  | number (c : ObjectCodec.Carrier v bits) (norm : Machine.Normal k bits) :
      Payload as base m (.number k) v (.number bits)
  | view (h : Machine.Live as base m d stride) : Payload as base m (.view stride) (.byteView (logical d)) (pair d)
  | slice (h : Machine.Live ⟨[],[],[]⟩ base m d t.layout.size) (form : Machine.Segment t (capture m d) xs) :
      Payload as base m (.incoming t false) (.slice xs.array xs.start xs.stop) (pair d)
  | empty {xs : Subarray Value} (zero : d.length = 0) (nil : xs.size = 0) :
      Payload as base m (.incoming t false) (.slice xs.array xs.start xs.stop) (pair d)

/-- Host pointers address external storage only. -/
def physical (a : Nat → Nat → Prop) : Addresses
  | .stored r,i => a r i
  | .immutable _,_ => False

abbrev protected_ (w : Header) (args : Arguments) := other (physical (writes w.parameters args))

private theorem visible {ps : List C.Objects.Public.Shape} (hit : ps[i]? = some (.span edit ty width align))
    (loc : args[i]! = pair d) : Covers (physical (extent ps args i)) (logical d) width := by
  intro r k ⟨rfl,lo,hi⟩
  simp only [physical,logical,ByteView.extent_eq,extent,C.Objects.Public.amount,C.Objects.Public.param,
    hit,Option.getD_some,C.Objects.Public.Shape.stride,
    loc,pair,Binding.count,Binding.pointer,C.Objects.Public.Pointer.covers] at lo hi ⊢
  exact ⟨trivial,lo,hi⟩

private theorem writer {w : Header} (hit : w.parameters[i]? = some (.span true ty width align))
    (loc : args[i]! = pair d) : Covers (other (protected_ w args)) (logical d) width := by
  intro r k h other_
  obtain rfl := h.1
  exact other_ ⟨i,ty,width,align,hit,visible hit loc _ _ h⟩

private theorem reader {w : Header} (hit : w.parameters[i]? = some (.span false ty width align))
    (loc : args[i]! = pair d) (ok : Admitted w.parameters args base) :
    Covers (protected_ w args) (logical d) width := by
  intro r k h
  obtain rfl := h.1
  exact C.Objects.Incoming.protected_ ok hit (visible hit loc _ _ h)

theorem Payload.admitted {w : Header} (send : Payload as base m k val arg)
    (decl : Parameter rs reg ty k flag shape) (at_ : w.parameters[i]? = some shape)
    (loc : args[i]! = arg) (ok : Admitted w.parameters args base) :
    ∃ v, arg.value = some v ∧ Machine.Holds as base m k val v ∧ Access (protected_ w args) base m val (some v) k := by
  cases send with
  | number c norm => exact ⟨_,rfl,.number c norm,trivial⟩
  | view h =>
    cases decl with
    | writer _ =>
      refine ⟨_,rfl,.view h,?_⟩
      intro _ e
      cases e
      exact writer at_ loc
  | slice live form =>
    cases decl with
    | reader s =>
      have phy := Physical.range ⟨⟨s.aligned,live,reader at_ loc ok⟩,form⟩
      exact ⟨_,rfl,.incoming phy.basic,_,rfl,phy⟩
  | @empty t d xs z len =>
    have phy := Physical.blank (p := protected_ w args) (base := base) (m := m) (t := t) z len
    exact ⟨_,rfl,.incoming phy.basic,_,rfl,phy⟩

structure Supplied (ctx : Scope) (s : Slots) (args : Arguments) (base : Bases) (m : Memory) : Prop where
  arity : args.size = s.size
  payload : ∀ i v, s[i]? = some (some v) → Payload ctx.alignments base m (ctx.kind i) v args[i]!

theorem Supplied.enter (h : Supplied ctx s args base m) (sig : signature rs reg ctx q w)
    (arity : s.size = q.args.length) (preflight : Admitted w.parameters args base) :
    Machine.InitialCells s.size ctx base m s (C.Objects.Public.worker args) ∧
      Ready ctx (protected_ w args) base m s (C.Objects.Public.worker args) := by
  have payload (i : Nat) (v : Value) (hit : s[i]? = some (some v)) :
      ∃ d, (C.Objects.Public.worker args)[i]? = some (some d) ∧ Machine.Holds ctx.alignments base m (ctx.kind i) v d ∧
        Access (protected_ w args) base m v (some d) (ctx.kind i) := by
    have bound := (Array.getElem?_eq_some_iff.mp hit).1
    have left : i < args.size := by rwa [h.arity]
    have right : i < w.parameters.length := by rwa [←sig.1,←arity]
    have decl := (sig.2.2 i (List.mem_range.mpr (arity ▸ bound))).2
    have seen : w.parameters[i]? = some (C.Objects.Public.param w.parameters i) := by simp [C.Objects.Public.param,right]
    obtain ⟨d,here,match_,ok⟩ := (h.payload i v hit).admitted decl seen rfl preflight
    exact ⟨d,by simpa [C.Objects.Public.worker,left,getElem!_pos] using here,match_,ok⟩
  constructor
  · refine ⟨rfl,by simp [C.Objects.Public.worker,h.arity],Nat.le_refl _,?_⟩
    intro i v _ hit
    obtain ⟨d,seen,held,_⟩ := payload i v hit
    exact ⟨d,seen,held⟩
  · intro i v hit
    obtain ⟨_,got,_,ok⟩ := payload i v hit
    rw [got]
    exact ok

end Vive.Core.Native.ObjectC.Incoming
