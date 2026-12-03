-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Locals.Place
import Vive.C.Objects.Copy

namespace Vive.C.Objects.Locals
open Machine (Datum Slots)

/-- One scalar or aggregate operand, assigned to a member of a
    separate object under construction. -/
structure Piece where
  slot : Nat
  offset : Nat
  width : Nat
  numeric : Option Storage
  deriving DecidableEq, Repr

def Piece.data (p : Piece) (c : Slots) : Option ByteArray := do
  match p.numeric, ← c[p.slot]?.join with
  | some _,.number raw => some (encode p.width raw)
  | none,.inline data => some data
  | _,_ => none

def Piece.install (p : Piece) (c : Slots) (value : ByteArray) := do
  let data ← p.data c
  guard (p.width ≤ data.size && p.offset+p.width ≤ value.size)
  return memcpy data value 0 p.offset p.width

def assemble (c : Slots) : List Piece → ByteArray → Option ByteArray
  | [],dst => some dst
  | p::rest,dst => (p.install c dst).bind (assemble c rest)

def blank (width : Nat) := buffer width (fun _ => 0)

def Piece.apart (p q : Piece) := p.offset+p.width ≤ q.offset ∨ q.offset+q.width ≤ p.offset
instance : Decidable (Piece.apart p q) := by unfold Piece.apart; infer_instance

def ready (c : Slots) (width : Nat) (ps : List Piece) :=
  ∀ p ∈ ps, p.offset+p.width ≤ width ∧ ∃ data, p.data c = some data ∧ p.width ≤ data.size

def inscribed (c : Slots) (ps : List Piece) (v : ByteArray) :=
  ∀ p ∈ ps, ∀ data, p.data c = some data → ∀ j < p.width, v.data[p.offset+j]? = data.data[j]?

def gap (i : Nat) (p : Piece) := ¬(p.offset ≤ i ∧ i < p.offset+p.width)

theorem aside (hit : assemble c ps v = some next) (clear : ∀ p ∈ ps, gap i p) : next.data[i]? = v.data[i]? := by
  induction ps generalizing v with
  | nil => cases hit; rfl
  | cons p ps ih =>
    obtain ⟨mid,one,more⟩ := Option.bind_eq_some.mp hit
    rw [ih more (fun q x => clear q (.tail p x))]
    obtain ⟨data,_,guard_⟩ := Option.bind_eq_some.mp one
    obtain ⟨_,_,copied⟩ := Option.bind_eq_some.mp guard_
    cases copied
    exact memcpy_out (clear p (.head _))

theorem assembled {v : ByteArray} {ps : List Piece} (bound : ready c v.size ps) (separate : ps.Pairwise Piece.apart) :
    ∃ dst, assemble c ps v = some dst ∧ dst.size = v.size ∧ inscribed c ps dst := by
  induction ps generalizing v with
  | nil => exact ⟨v,rfl,rfl,by intro p hit; cases hit⟩
  | cons p ps ih =>
    obtain ⟨fit,bytes,read,source⟩ := bound p (.head _)
    let mid := memcpy bytes v 0 p.offset p.width
    have good : p.install c v = some mid := by simp [Piece.install,mid,read,fit,source,guard]
    have same : mid.size = v.size := memcpy_size
    obtain ⟨unique,together⟩ := List.pairwise_cons.mp separate
    obtain ⟨out,next,size,saved⟩ := ih (v := mid) (same.symm ▸ fun q mem => bound q (.tail _ mem)) together
    refine ⟨out,by rw [assemble,good,Option.some_bind,next],size.trans same,?_⟩
    intro q mem data present j small
    rcases List.mem_cons.mp mem with eq | mem
    · subst q
      cases read.symm.trans present
      have clear : ∀ v ∈ ps, gap (p.offset+j) v := by
        intro r h; have apart := unique r h; unfold Piece.apart at apart; unfold gap; omega
      rw [aside next clear,show mid = memcpy bytes v 0 p.offset p.width from rfl,memcpy_in small (by omega) (by omega)]
      rw [Nat.zero_add]
    · exact saved q mem data present j small

end Vive.C.Objects.Locals
