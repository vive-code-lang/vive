-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Owners.Hints
import Vive.Core.Native.MappedC.Bodies.Local

/-! Rules for a private owner. Constant offsets are checked against
the issued capacity. Replacing a load with a word operand requires
the exact owner, offset and value of its preceding store. -/
namespace Vive.Core.Native.MappedC.Owners

open Bodies
open Vive.C.Mapped.Body (Block)
open Vive.C.Mapped.Owners (Setup)

def allocates (w : Context) (t : Table) (pc : Nat) (d : Nat) (allocMode : Setup) (size : UInt64) (y n : Nat) :=
  d < w.proc.decl.slots.length ∧ size.toNat ≤ Vive.C.Mapped.Owners.limit ∧ allocMode.valid size.toNat ∧
    w.next y (emit (w.row pc) d (.owner (.new allocMode size.toNat))) ∧ more t pc y size.toNat ∧ last t y = none ∧
    w.next n (w.row pc) ∧ flow t pc n
instance : Decidable (allocates w t pc d allocMode size y n) := by unfold allocates; infer_instance

def stores (w : Context) (t : Table) (pc : Nat) (p : Contents) (d : Nat) (i : UInt64) (x : Arg) (y : Nat) :=
  (d,.owner p) ∈ w.row pc ∧ hasWord (w.row pc) x ∧ x ≠ .reg d ∧ i.toNat < p.count ∧
    w.next y (emit (w.row pc) d (.owner (p.store i.toNat))) ∧ same t pc y ∧
    (last t y = none ∨ last t y = some ⟨d,i,x⟩)
instance : Decidable (stores w t pc p d i x y) := by unfold stores; infer_instance

def loads (w : Context) (t : Table) (pc : Nat) (p : Contents) (dst d : Nat) (i : UInt64) (y : Nat) :=
  (d,.owner p) ∈ w.row pc ∧ i.toNat < p.count ∧ p.knows i.toNat ∧ w.valid dst .word ∧
    w.next y (emit (w.row pc) dst .word) ∧ flow t pc y
instance : Decidable (loads w t pc p dst d i y) := by unfold loads; infer_instance

def checks (w : Context) (t : Table) (pc : Nat) (p : Contents) (dst d : Nat) (i : Arg) (y n : Nat) :=
  (d,.owner p) ∈ w.row pc ∧ hasWord (w.row pc) i ∧ p.complete ∧ w.valid dst .word ∧
    w.next y (emit (w.row pc) dst .word) ∧ flow t pc y ∧ w.next n (w.row pc) ∧ flow t pc n
instance : Decidable (checks w t pc p dst d i y n) := by unfold checks; infer_instance

def transfers (w : Context) (t : Table) (pc : Nat) (p : Contents) (src dst y : Nat) :=
  (src,.owner p) ∈ w.row pc ∧ dst < w.proc.decl.slots.length ∧
    w.next y (emit (erase (w.row pc) src) dst (.owner p)) ∧ flow t pc y
instance : Decidable (transfers w t pc p src dst y) := by unfold transfers; infer_instance

def releases (w : Context) (t : Table) (pc : Nat) (p : Contents) (d y : Nat) :=
  (d,.owner p) ∈ w.row pc ∧ w.next y (erase (w.row pc) d) ∧ more t y pc p.count ∧ last t y = none
instance : Decidable (releases w t pc p d y) := by unfold releases; infer_instance

inductive Read (t : Table) (pc dst src : Nat) (i : UInt64) (y : Nat) : Block → Prop
  | direct : Read t pc dst src i y (.owner (.load dst src (.lit i) (C.label y) no))
  | cached (found : last t pc = some ⟨src,i,x⟩) : Read t pc dst src i y (.assign dst (.value x) (C.label y))

inductive Rule (schema : Schema) (w : Context) (t : Table) (pc : Nat) : Instr → Block → Prop
  | done (has : results w.proc ok ⊆ w.row pc) (closed : clear t pc) : Rule schema w t pc (.ret ok) (.ret ok)
  | ordinary (takes : Local schema w pc (w.row pc) i b) (next : passage t pc i) : Rule schema w t pc i b
  | allocate (h : allocates w t pc d allocMode size y n) :
      Rule schema w t pc (.step (.alloc d (.lit size)) y n) (.owner (.allocate allocMode d (.lit size) (C.label y) (C.label n)))
  | store (h : stores w t pc p d i x y) :
      Rule schema w t pc (.step (.store d (.lit i) x) y n) (.owner (.store d (.lit i) x (C.label y) no))
  | load (h : loads w t pc p dst d i y) (read : Read t pc dst d i y b) :
      Rule schema w t pc (.step (.load dst d (.lit i)) y n) b
  | checked (h : checks w t pc p dst d i y n) :
      Rule schema w t pc (.step (.load dst d i) y n) (.owner (.load dst d i (C.label y) (some (C.label n))))
  | move (h : transfers w t pc p src dst y) :
      Rule schema w t pc (.step (.move src dst) y n) (.assign dst (.value (.reg src)) (C.label y))
  | drop (h : releases w t pc p d y) : Rule schema w t pc (.step (.drop d) y n) (.owner (.drop d (C.label y)))

end Vive.Core.Native.MappedC.Owners
