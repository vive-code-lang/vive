-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Code

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort

abbrev Before (p : StructuralKeys.Plan) (x y : Value) := p.order.le x y ∧ ¬p.order.le y x

theorem Before.trans (a : Before p x y) (b : Before p y z) : Before p x z :=
  ⟨p.order.trans a.1 b.1, fun h => a.2 (p.order.trans b.1 h)⟩

structure Dense extends Store where
  index : ∀ i, i < n → slot i = i

namespace Dense

def fromEmpty (u : Store) (zero : u.n = 0) : Dense := ⟨u,by intro i h;omega⟩

def source (s : Dense) (links : Resident.Stable.Indices) : Repack.Source :=
  ⟨s.toStore,links,true,by
    intro i lt
    change s.slot i = Repack.previous s.toStore i
    rw [s.index _ lt]
    cases i with
    | zero => rfl
    | succ i => rw [Repack.previous_next,s.index _ (by omega)]⟩

theorem previous (s : Dense) : Repack.previous s.toStore s.n = s.n := by
  cases len : s.n with
  | zero => rfl
  | succ i => rw [Repack.previous_next,s.index _ (by omega)]

theorem params (s : Dense) (links w : Resident.Stable.Indices) (root top : UInt64) :
    (s.source links).args w root top = #[w.slot,links.slot,reg s.n,reg s.n,reg 1,word root,word top] := by
  unfold Repack.Source.args
  change #[_,_,reg (Repack.previous s.toStore s.n),_,_,_,_] = _
  rw [s.previous]
  rfl

theorem vacant (s : Dense) (room : s.n < s.cells.size) : s.cells[s.n]? = some none := by
  cases eq : s.cells[s.n]? with
  | none => simp [room] at eq
  | some v =>
    cases v with
    | none => rfl
    | some val =>
      obtain ⟨i,live,slot⟩ := s.complete s.n (by simp [eq])
      have := s.index i live
      omega

structure CanPush (s : Dense) (key : Value) : Prop where
  space : s.n < s.cells.size
  ready : s.projection.Ready key
  higher : ∀ j, j < s.n → Before s.projection (s.key j) key

def push (s : Dense) (key val : Value) (ok : s.CanPush key) : Dense :=
  { projection := s.projection
    n := s.n+1
    cells := s.cells.set! s.n (some (.record [key,val]))
    slot := id
    key := fun i => if i=s.n then key else s.key i
    value := fun i => if i=s.n then val else s.value i
    width := by simp [s.width]
    length := by simpa using (show s.n+1 ≤ s.cells.size from ok.space)
    unique := fun _ _ _ _ eq => eq
    resident := by
      intro i lt
      by_cases last : i=s.n
      · subst i; simp [ok.space]
      have live : i<s.n := by omega
      have found := s.resident _ live
      rw [s.index _ live] at found
      simp [last,Ne.symm last,found]
    complete := by
      intro j hit
      by_cases last : j=s.n
      · exact ⟨j,by omega,rfl⟩
      obtain ⟨i,live,eq⟩ := s.complete j (by simpa [Ne.symm last] using hit)
      exact ⟨i,by omega,(s.index i live).symm.trans eq⟩
    valid := by
      intro i low
      split
      · exact ok.ready
      · exact s.valid i (by omega)
    ordered := by
      intro i j lt low
      simp only [if_neg (show i≠s.n by omega)]
      by_cases last : j=s.n
      · rw [if_pos last]
        exact ok.higher _ (by omega)
      rw [if_neg last]
      exact s.ordered _ _ lt (by omega)
    index := fun _ _ => rfl }

theorem pushed (s : Dense) (ok : s.CanPush k) (val : Value) (i : Nat) :
    (s.push k val ok).pair i = if i=s.n then .record [k,val] else s.pair i := by
  by_cases last : i=s.n <;> simp [Store.pair,push,last]

end Dense

end ViveProofs.Libraries.BTree.Append
