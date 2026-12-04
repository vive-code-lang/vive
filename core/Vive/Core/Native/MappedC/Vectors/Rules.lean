-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Context

/-! A vector holds a live allocation whose capacity persists across
calls. The facts at a successor are justified by the values
read and the writes performed at the parsed label. -/
namespace Vive.Core.Native.MappedC.Vectors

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

private def section? (w : Context) (pc d y n : Nat) (span : Vive.C.Mapped.Vectors.Range) (op : Action) :
    Option (PLift (Rule w pc (.step (within d span) y n) op)) :=
  if h : op = .within d span (C.label y) (C.label n) ∧ (d,.vector) ∈ w.row pc ∧
      available (w.row pc) span ∧ gives w pc d y .vector ∧ w.next n (w.row pc) then
    some ⟨h.1.symm ▸ .within h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩ else none

def inspect (w : Context) (pc : Nat) (i : Instr) (op : Action) : Option (PLift (Rule w pc i op)) :=
  match i with
  | .step (.init d x) y n =>
    if h : op = .init d x (C.label y) (C.label n) ∧ hasWord (w.row pc) x ∧
        gives w pc d y .vector ∧ w.next n (w.row pc) then
      some ⟨h.1.symm ▸ .init h.2.1 h.2.2.1 h.2.2.2⟩ else none
  | .step (.swap d x j) y n =>
    if h : op = .exchange d x (.cell j) (C.label y) (C.label n) ∧ (d,.vector) ∈ w.row pc ∧
        hasWord (w.row pc) x ∧ hasWord (w.row pc) j ∧ gives w pc d y .vector ∧ w.next n (w.row pc) then
      some ⟨h.1.symm ▸ .swap h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩ else none
  | .step (.exchange d x j) y n =>
    if h : op = .exchange d x (.slot j) (C.label y) (C.label n) ∧ hasWord (w.row pc) x ∧
        (j,.word) ∈ w.row pc ∧ takes w pc d j y ∧ w.next n (w.row pc) then
      some ⟨h.1.symm ▸ .exchange h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩ else none
  | .step (.copyWithin d f s t) y n => section? w pc d y n ⟨f,s,some t⟩ op
  | .step (.extendWithin d f s) y n => section? w pc d y n ⟨f,s,none⟩ op
  | .step (.shrinkTo d x) y n =>
    if h : op = .shrink d x (C.label y) (C.label n) ∧ (d,.vector) ∈ w.row pc ∧
        hasWord (w.row pc) x ∧ gives w pc d y .vector ∧ w.next n (w.row pc) then
      some ⟨h.1.symm ▸ .shrink h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩ else none
  | .step (.reserve d x) y n =>
    if h : op = .reserve d x (C.label y) (C.label n) ∧ (d,.vector) ∈ w.row pc ∧
        hasWord (w.row pc) x ∧ gives w pc d y .vector ∧ w.next n (w.row pc) then
      some ⟨h.1.symm ▸ .reserve h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩ else none
  | .step (.capacity d src) y _ =>
    if h : op = .capacity d src (C.label y) ∧ (src,.vector) ∈ w.row pc ∧ gives w pc d y .word then
      some ⟨h.1.symm ▸ .capacity h.2.1 h.2.2⟩ else none
  | .step (.put src elem) y n =>
    if h : op = .put src elem (C.label y) (some (C.label n)) ∧ pushes w pc src elem y ∧ w.next n (w.row pc) then
      some ⟨h.1.symm ▸ .push h.2.1 h.2.2⟩ else none
  | .step (.take src elem) y n =>
    if h : op = .take src elem (C.label y) (some (C.label n)) ∧ takes w pc src elem y ∧ w.next n (w.row pc) then
      some ⟨h.1.symm ▸ .pop h.2.1 h.2.2⟩ else none
  | .step (.releaseEmpty src) y n =>
    if h : op = .releaseEmpty src (C.label y) (some (C.label n)) ∧ closes w pc src y ∧ w.next n (w.row pc) then
      some ⟨h.1.symm ▸ .release h.2.1 h.2.2⟩ else none
  | .step (.drop d) y _ =>
    let symbol := match op with | .drop _ target _ => target | _ => ""
    if h : op = .drop d symbol (C.label y) ∧ closes w pc d y then
      some ⟨h.1.symm ▸ .drop h.2⟩ else none
  | _ => none

end Vive.Core.Native.MappedC.Vectors
