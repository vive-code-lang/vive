-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Objects.Memory

namespace ViveProofs.Objects


open Vive.Core Reference

/-- Disjoint ordered child objects within a parent of 'width' bytes.
    'lo' is the end of the preceding child, allowing alignment gaps. -/
inductive Group {α : Type} (sh : α → ObjectShape) (off : α → Nat) (width : Nat) : Nat → List α → Prop where
  | nil : Group sh off width lo []
  | cons (ordered : lo ≤ off f) (room : off f + (sh f).layout.size ≤ width) (law : Law (sh f))
      (rest : Group sh off width (off f + (sh f).layout.size) fs) : Group sh off width lo (f::fs)

namespace Group

variable {α : Type} {sh : α → ObjectShape} {off : α → Nat} {fs : List α}

def fields (sh : α → ObjectShape) (off : α → Nat) (fs : List α) (bs : ByteArray) (start : Nat) :=
  fs.mapM fun f => readObject (sh f) bs (start + off f)

def store (sh : α → ObjectShape) (off : α → Nat) (fs : List α) (bs : ByteArray) (start : Nat) (vs : List Value) :=
  (fs.zip vs).foldl (fun dst (f,v) => writeObject (sh f) dst (start+off f) v) bs

private theorem fields_cons (f : α) (fs : List α) :
    fields sh off (f::fs) bs start = do
      let v ← readObject (sh f) bs (start+off f)
      let vs ← fields sh off fs bs start
      return v :: vs := by
  simp only [fields,List.mapM_cons]

private theorem store_cons (f : α) (fs : List α) (v : Value) (vs : List Value) :
    store sh off (f::fs) bs start (v::vs) = store sh off fs (writeObject (sh f) bs (start+off f) v) start vs := rfl

theorem fields_length (ok : fields sh off fs bs start = some vs) : vs.length = fs.length := by
  induction fs generalizing vs with
  | nil => cases ok; rfl
  | cons f fs ih =>
    rw [fields_cons] at ok
    obtain ⟨v,_,more⟩ := Option.bind_eq_some.mp ok
    obtain ⟨tail,hit,eq⟩ := Option.bind_eq_some.mp more
    cases eq
    simp [ih hit]

theorem localRead (group : Group sh off width lo fs) (h : Agree a x b y width) :
    fields sh off fs a x = fields sh off fs b y := by
  induction group with
  | nil => simp [fields]
  | cons _ room law _ ih => rw [fields_cons,fields_cons,law.localRead (h.window room),ih]

def Clear (bs : ByteArray) (lo hi : Nat) (out : ByteArray) :=
  ∀ pos, pos < lo ∨ hi ≤ pos → out.data[pos]? = bs.data[pos]?

private theorem Clear.before (h : Clear bs (x+n) hi out) : Agree out x bs x n := by
  intro k inside
  rw [Library.Bytes.data_read,Library.Bytes.data_read,Array.getElem!_eq_getD,Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?,Array.getD_eq_getD_getElem?,h _ (by omega)]

theorem copied (group : Group sh off width lo fs) (read : fields sh off fs a x = some vs)
    (fits : y+width ≤ b.size) :
    let result := store sh off fs b y vs
    fields sh off fs result y = some vs ∧ Clear b (y+lo) (y+width) result := by
  induction group generalizing vs b with
  | nil => cases read; exact ⟨rfl,fun _ _ => rfl⟩
  | @cons lo f fs ordered room law tail ih =>
    rw [fields_cons] at read
    obtain ⟨v,first,more⟩ := Option.bind_eq_some.mp read
    obtain ⟨values,rest,eq⟩ := Option.bind_eq_some.mp more
    cases eq
    dsimp only
    rw [store_cons]
    obtain ⟨one,clear⟩ := law.copy (b := b) (y := y+off f) first (by omega)
    let mid := writeObject (sh f) b (y+off f) v
    obtain ⟨following,untouched⟩ := ih rest (b := mid) (by simpa [mid,Backing.object_extent] using fits)
    rw [←Nat.add_assoc] at untouched
    constructor
    · rw [fields_cons,law.localRead untouched.before,one,following]; rfl
    · intro pos out
      exact (untouched pos (by omega)).trans (clear pos (by omega))

/-- Lift the children through the Reference constructor for arrays and records. -/
theorem law {obj : ObjectShape} (group : Group sh off obj.layout.size 0 fs)
    (read : ∀ bs start, readObject obj bs start = (fields sh off fs bs start).map Value.record)
    (write : ∀ bs start vs, vs.length = fs.length → writeObject obj bs start (.record vs) = store sh off fs bs start vs) :
    Law obj := by
  constructor
  · intro a x b y h
    rw [read,read,group.localRead h]
  · intro a x b y v found fit
    rw [read] at found
    obtain ⟨vs,vals,rfl⟩ := Option.map_eq_some.mp found
    rw [write _ _ _ (fields_length vals),read]
    obtain ⟨written,clear⟩ := group.copied vals fit
    exact ⟨by simp [written],clear⟩

end Group

end ViveProofs.Objects
