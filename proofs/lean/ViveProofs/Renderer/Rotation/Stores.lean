-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Intermediate

/-! Physical stores of the selected words may be narrowed or reused
    later in the same sequence. Only the two stores made before the
    first shift result is reread must have addresses distinct from it. -/
namespace ViveProofs.Renderer.Rotation
open Vive.C.Scalar
open Words.Width (kept rep)
open Vive.Core.MaskedRotate (Run)
open Vive.C.Scalar.Rotation (state)
open Unsigned (U)
variable {s : Store} {addr : Address}

structure Dest where
  place : Place
  low : Bool

namespace Dest
variable {p q : Dest} {a : UInt64}

def save (p : Dest) (addr : Address) (s : Store) (u : UInt64) := Words.Width.save s addr p.place p.low u
def ready (p : Dest) (addr : Address) (s : Store) := Writable s addr p.place (rep p.low)
def seen (p : Dest) (addr : Address) (s : Store) (a : UInt64) :=
  s (addr p.place) = some ⟨.fixed (rep p.low),some (kept p.low a),true⟩

theorem fresh (p : Dest) (addr : Address) (s : Store) (a : UInt64) : p.seen addr (p.save addr s a) a := by
  simp [seen,save,Words.Width.save,written,put]

theorem seen.after (h : seen p addr s a) (distinct : addr p.place ≠ addr q.place) :
    seen p addr (q.save addr s b) a := by simpa [seen,save,Words.Width.save,written,put,distinct,Ne.symm distinct] using h

theorem seen.read (h : seen p addr s a) :
    U ((state s vars).lookup addr) (.load (.outer p.place)) (Intermediate.width p.low) (kept p.low a) := by
  unfold seen at h
  unfold U Unsigned.Val Eval
  simp [Expr.eval,State.lookup,state,h,Intermediate.rep]

theorem assign (h : U ((state s vars).lookup addr) rhs t a.toNat) (ok : ready p addr s) :
    (Action.assign (.outer p.place) rhs).exec addr k (state s vars) = k (state (p.save addr s a) vars) :=
  Words.Width.assign ⟨_,a.toNat,h,Words.Width.convert _ _⟩ ok

theorem store (ok : ready p addr s) (a : UInt64) :
    (state s vars).write addr (.outer p.place) a.toNat = some (state (p.save addr s a) vars) := by
  obtain ⟨_,ok⟩ := ok
  simp [State.write,State.lookup,state,ok,Words.Width.convert,save,Words.Width.save,written,guard]

end Dest

structure Dests where
  first : Dest
  complement : Dest
  second : Dest
  join : Dest
  output : Dest

def Dests.all (ps : Dests) := [ps.first,ps.complement,ps.second,ps.join,ps.output]
def Dests.ready (ps : Dests) (addr : Address) (s : Store) := ∀ p ∈ ps.all, p.ready addr s

theorem Dests.ready.after (h : ready ps addr s) (p : Dest) (i : p ∈ ps.all) : ready ps addr (p.save addr s a) :=
  fun _ j => Words.Width.still_writable (h p i) (h _ j)

def Dests.apart (ps : Dests) (addr : Address) :=
  addr ps.first.place ≠ addr ps.complement.place ∧ addr ps.first.place ≠ addr ps.second.place

def Dests.prior (ps : Dests) (addr : Address) (s : Store) (v : Values) :=
  let s := ps.first.save addr s v.first
  let s := ps.complement.save addr s v.count
  let s := ps.second.save addr s v.second
  ps.join.save addr s (Intermediate.combine ps.first.low ps.second.low v.first v.second)

def Dests.final (ps : Dests) (addr : Address) (s : Store) (v : Values) :=
  ps.output.save addr (ps.prior addr s v) v.result

end ViveProofs.Renderer.Rotation
