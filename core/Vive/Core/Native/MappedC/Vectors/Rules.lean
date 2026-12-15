-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Premises
import Vive.Core.Native.MappedC.Bodies.Context

/-! A vector holds a live allocation whose capacity persists across
calls. The facts at a successor are justified by the values
read and the writes performed at the parsed label. -/
namespace Vive.Core.Native.MappedC.Vectors

open Analysis.Premises (matches?)
open Bodies (Context Row hasWord emit erase)
abbrev Action := Vive.C.Mapped.Vectors.Operation

def gives (w : Context) (pc dst y : Nat) (ty : Logical) :=
  w.valid dst ty ∧ w.next y (emit (w.row pc) dst ty)

instance : Decidable (gives w pc d y ty) := by unfold gives; infer_instance

def closes (w : Context) (pc src y : Nat) :=
  (src,.vector) ∈ w.row pc ∧ w.next y (erase (w.row pc) src)

def pushes (w : Context) (pc src elem y : Nat) :=
  (src,.vector) ∈ w.row pc ∧ (elem,.word) ∈ w.row pc ∧ w.valid src .vector ∧
    w.next y (emit (erase (w.row pc) elem) src .vector)

def takes (w : Context) (pc src elem y : Nat) :=
  (src,.vector) ∈ w.row pc ∧ w.valid src .vector ∧ w.valid elem .word ∧
    w.next y (emit (emit (w.row pc) src .vector) elem .word)

instance : Decidable (closes w pc d y) := by unfold closes; infer_instance
instance : Decidable (pushes w pc i d y) := by unfold pushes; infer_instance
instance : Decidable (takes w pc i d y) := by unfold takes; infer_instance

def within (dst : Nat) (r : Vive.C.Mapped.Vectors.Range) : Op :=
  match r.dest with
  | none => .extendWithin dst r.first r.stop
  | some d => .copyWithin dst r.first r.stop d

def available (r : Row) (p : Vive.C.Mapped.Vectors.Range) :=
  hasWord r p.first ∧ hasWord r p.stop ∧ hasWord r (p.dest.getD (.lit 0))

instance : Decidable (available r p) := by unfold available; infer_instance

inductive Rule (w : Context) (pc : Nat) : Instr → Action → Prop where
  | init (arg : hasWord (w.row pc) x) (dest : gives w pc d y .vector) (fail : w.next n (w.row pc)) :
      Rule w pc (.step (.init d x) y n) (.init d x (C.label y) (C.label n))
  | swap (live : (d,.vector) ∈ w.row pc) (idx : hasWord (w.row pc) x) (other : hasWord (w.row pc) j)
      (dest : gives w pc d y .vector) (fail : w.next n (w.row pc)) :
      Rule w pc (.step (.swap d x j) y n) (.exchange d x (.cell j) (C.label y) (C.label n))
  | exchange (idx : hasWord (w.row pc) x) (item : (j,.word) ∈ w.row pc) (dest : takes w pc d j y)
      (fail : w.next n (w.row pc)) :
      Rule w pc (.step (.exchange d x j) y n) (.exchange d x (.slot j) (C.label y) (C.label n))
  | within (live : (d,.vector) ∈ w.row pc) (args : available (w.row pc) interval)
      (dest : gives w pc d y .vector) (fail : w.next n (w.row pc)) :
      Rule w pc (.step (Vectors.within d interval) y n) (.within d interval (C.label y) (C.label n))
  | shrink (live : (d,.vector) ∈ w.row pc) (arg : hasWord (w.row pc) x)
      (dest : gives w pc d y .vector) (fail : w.next n (w.row pc)) :
      Rule w pc (.step (.shrinkTo d x) y n) (.shrink d x (C.label y) (C.label n))
  | reserve (live : (d,.vector) ∈ w.row pc) (arg : hasWord (w.row pc) x)
      (dest : gives w pc d y .vector) (fail : w.next n (w.row pc)) :
      Rule w pc (.step (.reserve d x) y n) (.reserve d x (C.label y) (C.label n))
  | capacity (src : (i,.vector) ∈ w.row pc) (dest : gives w pc d y .word) :
      Rule w pc (.step (.capacity d i) y n) (.capacity d i (C.label y))
  | push (args : pushes w pc i d y) (fail : w.next n (w.row pc)) :
      Rule w pc (.step (.put i d) y n) (.put i d (C.label y) (some (C.label n)))
  | pop (args : takes w pc i d y) (fail : w.next n (w.row pc)) :
      Rule w pc (.step (.take i d) y n) (.take i d (C.label y) (some (C.label n)))
  | release (ok : closes w pc i y) (fail : w.next n (w.row pc)) :
      Rule w pc (.step (.releaseEmpty i) y n) (.releaseEmpty i (C.label y) (some (C.label n)))
  | drop (ok : closes w pc i y) :
      Rule w pc (.step (.drop i) y n) (.drop i symbol (C.label y))

def inspect (w : Context) (pc : Nat) (i : Instr) (op : Action) : Option (PLift (Rule w pc i op)) :=
  match i with
  | .step (.init ..) .. => matches? op Rule.init
  | .step (.swap ..) .. => matches? op Rule.swap
  | .step (.exchange ..) .. => matches? op Rule.exchange
  | .step (.copyWithin _ f s t) .. => matches? op (Rule.within (interval := ⟨f,s,some t⟩))
  | .step (.extendWithin _ f s) .. => matches? op (Rule.within (interval := ⟨f,s,none⟩))
  | .step (.shrinkTo ..) .. => matches? op Rule.shrink
  | .step (.reserve ..) .. => matches? op Rule.reserve
  | .step (.capacity ..) .. => matches? op Rule.capacity
  | .step (.put ..) .. => matches? op Rule.push
  | .step (.take ..) .. => matches? op Rule.pop
  | .step (.releaseEmpty ..) .. => matches? op Rule.release
  | .step (.drop ..) .. =>
    let symbol := match op with | .drop _ target _ => target | _ => ""
    matches? op (Rule.drop (symbol := symbol))
  | _ => none

end Vive.Core.Native.MappedC.Vectors
