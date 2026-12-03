-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Transfer
import ViveProofs.Optimization.BitDemand.Projection
import Vive.Core.Reference.Machine

/-! Selected byte payloads in a raw Core transition. The original operation checks its logical extent and chooses the continuation before publishing the selected payload. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference
open Vive.Core.BitDemand (Footprint)
open Vive.Core.BitDemand.Flow (Reads Need fits)
open Renderer.ByteAccess (payload)
abbrev Choice := ByteLayout → Footprint
abbrev whole : Reads := fun _ _ => Footprint.full

def adjust (s : Slots) (k : Nat) (f : Footprint) :=
  match s[k]?.join with
  | some (.word x) => s.set! k (some (.word (project f x)))
  | _ => s

def loadSite : Op → Option (Nat × ByteLayout)
  | .byteLoad dst _ _ l | .octetLoad dst _ _ l => some (dst,l)
  | _ => none

def publish (pick : Choice) (op : Op) (out : Effect) :=
  if out.ok then
    match loadSite op with
    | some (dst,l) => {out with slots := adjust out.slots dst (pick l)}
    | none => out
  else out

def operation (pick : Choice) (policy : RunPolicy) (s : Slots) (m : Memory) (op : Op) :=
  (runOp policy s m op).map (publish pick op)

private theorem occupied {s : Slots} {i : Nat} (get : s[i]?.join = some v) : s[i]? = some (some v) := by
  cases h : s[i]? <;> simp [h] at get
  rw [get]

theorem adjusted (supplied : fits l (d k) f) : Aligned d s (adjust s k f) := by
  unfold adjust
  split
  · rename_i x got
    have live := occupied got
    have inside := (Array.getElem?_eq_some_iff.mp live).1
    refine ⟨by simp,fun j => ?_⟩
    by_cases same : k = j
    · subst j
      rw [got]
      have yes : CellBits (d k) (some (.word x)) (some (.word (project f x))) :=
        .some (.word (projected (window supplied) x))
      simpa [inside] using yes
    · simpa [same] using (CellBits.same (m := d j) (a := s[j]?.join))
  · exact .same

@[simp] theorem adjust_set (s : Slots) (k : Nat) (f : Footprint) (x : UInt64) :
    adjust (s.set! k (some (.word x))) k f = s.set! k (some (.word (project f x))) := by
  by_cases h : k < s.size
  · simp [adjust,h]
  · have outside : s.size ≤ k := by omega
    simp [adjust,Array.setIfInBounds,h,outside,Array.getElem?_eq_none outside]

@[simp] theorem adjust_full (s : Slots) (k : Nat) (l : ByteLayout) : adjust s k (.full l) = s := by
  unfold adjust
  split
  · rename_i x got
    obtain ⟨inside,same⟩ := Array.getElem?_eq_some_iff.mp (occupied got)
    rw [identity,←same]; simp [Array.setIfInBounds,inside]
  · rfl

@[simp] theorem publish_whole (e : Effect) : publish Footprint.full op e = e := by
  unfold publish
  split <;> first | rfl | split <;> simp

@[simp] theorem operation_whole : operation Footprint.full policy s m op = runOp policy s m op := by
  unfold operation
  cases runOp policy s m op <;> simp [Except.map]

theorem untouched (plain : loadSite op = none) : operation pick policy s m op = runOp policy s m op := by
  unfold operation
  cases runOp policy s m op <;> simp [Except.map,publish,plain]

def Permitted (y : Need) (pick : Choice) (op : Op) :=
  ∀ {dst l}, loadSite op = some (dst,l) → fits l (y dst) (pick l)

theorem issuance (permits : Permitted y pick op) (h : Outputs y n a b) : Outputs y n a (publish pick op b) := by
  unfold publish
  by_cases yes : b.ok
  · simp only [yes,↓reduceIte]
    split <;> try exact h
    rename_i dst l cond_
    have raw : a.ok := h.status.trans yes
    refine ⟨raw,h.heap,h.slots.trans ?_⟩
    rw [if_pos raw]
    exact adjusted (permits cond_)
  · simp [yes,h]

theorem selectedOp (permits : Permitted y pick op) (h : Aligned (Vive.Core.BitDemand.Flow.uses y n op) s t) :
    Together (Outputs y n) (runOp policy s m op) (operation pick policy t m op) := by
  have match_ := transfer (policy := policy) (m := m) h
  unfold Matches at match_
  unfold operation
  generalize runOp policy s m op = a, runOp policy t m op = b at *
  cases match_ with
  | ok condition => exact .ok (issuance permits condition)
  | error => exact .error

theorem load (valid : fits l mask (pick l)) (view : readByteView s src = .ok v) (arg : readArg s pos = .ok x) :
    operation pick policy s m (.byteLoad dst src pos l) = if x.toNat + l.bytes ≤ v.length then
      .ok ⟨true,s.set! dst (some (.word (payload v m x.toNat (pick l)))),m⟩ else .ok ⟨false,s,m⟩ := by
  have eq := physical (window valid) v m x.toNat
  by_cases ok : x.toNat + l.bytes ≤ v.length
  · simp only [operation,runOp,view,arg,ok,Nat.not_lt.mpr ok,↓reduceIte,bind,Except.bind,pure,Except.pure,
      Except.map,publish,loadSite,adjust_set,eq]
  · simp [operation,runOp,view,arg,ok,Nat.lt_of_not_ge ok,bind,Except.bind,pure,Except.pure,Except.map,publish]

end ViveProofs.Optimization.BitDemand
