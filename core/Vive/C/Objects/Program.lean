-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Object
import Vive.C.Scalar.Values

namespace Vive.C.Objects
open Core (IntRep Ty)

/-- A comparison on the representation of an initialized C scalar.
    The flag check examines its byte through an unsigned char pointer.
    Integer bounds compare the sign- or zero-extended value in __int128. -/
inductive Test where
  | flag
  | minimum (rep : IntRep) (bound : Int)
  | maximum (rep : IntRep) (bound : Int)
  deriving Repr, DecidableEq

def Test.accepts (raw : UInt64) : Test → Bool
  | .flag => raw ≤ 1
  | .minimum r lo => lo ≤ (Scalar.CType.fixed r).convert raw.toNat
  | .maximum r hi => (Scalar.CType.fixed r).convert raw.toNat ≤ hi

structure Atom where
  ty : Ty
  width : Nat
  tests : List Test
  deriving Repr, Inhabited

/-- The scalar memory accesses of a C block. A fixed loop advances by a
    byte stride. Each successive member in a group has an explicit byte
    displacement and the corresponding C field ordinal. -/
inductive Body where
  | scalar (atom : Atom)
  | loop (count stride : Nat) (element : Body)
  | fields (members : List (Body × Nat))
  deriving Repr, Inhabited

structure Access where
  atom : Atom
  offset : Nat
  deriving Repr

def Access.covers (a : Access) (i : Nat) := a.offset ≤ i ∧ i < a.offset + a.atom.width

def Body.children : Body → List (Body × Nat)
  | .scalar _ => []
  | .loop n stride elem => (List.range n).map (fun i => (elem,i*stride))
  | .fields fs => fs

theorem Body.small (h : (child,k) ∈ Body.children parent) : sizeOf child < sizeOf parent := by
  cases parent with
  | scalar => cases h
  | loop n stride elem =>
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    cases (Prod.mk.inj eq).1
    simp; omega
  | fields fs =>
    have := List.sizeOf_lt_of_mem (show (child,k) ∈ fs from h)
    simp at this ⊢; omega

/-- Execute loop iterations and member blocks in source order. -/
def Body.accesses (body : Body) (base : Nat) : List Access :=
  match body with
  | .scalar atom => [⟨atom,base⟩]
  | parent => parent.children.attach.flatMap fun p => p.val.1.accesses (base + p.val.2)
termination_by sizeOf body
decreasing_by exact Body.small (k := p.val.2) p.property

def load (bytes : ByteArray) (base width : Nat) : UInt64 :=
  (List.range width).foldl (fun bits k => bits ||| (bytes[base+k]!.toUInt64 <<< (8*k).toUInt64)) 0

def Access.valid (bytes : ByteArray) (a : Access) :=
  a.atom.tests.all (Test.accepts (load bytes a.offset a.atom.width))

def Body.valid (body : Body) (bytes : ByteArray) (base : Nat) :=
  (body.accesses base).all (Access.valid bytes)

/-- A nonoverlapping memcpy with separate source and destination
    allocations. Reads use the source bytes at the time of the call. -/
def memcpy (src dst : ByteArray) (from_ to_ width : Nat) : ByteArray :=
  ⟨dst.data.mapIdx fun i prev =>
    if to_ ≤ i ∧ i < to_ + width then src[from_ + (i - to_)]! else prev⟩

def transfers (actions : List Access) (src dst : ByteArray) (from_ to_ : Nat) : ByteArray :=
  actions.foldl (fun bytes a => memcpy src bytes (from_+a.offset) (to_+a.offset) a.atom.width) dst

def Body.copy (body : Body) (src dst : ByteArray) (from_ to_ : Nat) : ByteArray :=
  transfers (body.accesses 0) src dst from_ to_

def Body.many : Body → Bool
  | .scalar _ => false
  | _ => true

private theorem attached (xs : List α) (f : α → List β) :
    xs.attach.flatMap (fun p => f p.val) = xs.flatMap f := by
  rw [← List.flatMap_map Subtype.val f]
  simp

theorem Body.expand {b : Body} (agg : b.many) :
    b.accesses base = b.children.flatMap fun p => p.1.accesses (base+p.2) := by
  cases b with
  | scalar => contradiction
  | loop | fields => rw [Body.accesses.eq_def]; exact attached _ (fun (p : Body × Nat) => p.1.accesses (base+p.2))

end Vive.C.Objects
