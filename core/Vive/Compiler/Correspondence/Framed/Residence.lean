-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.FieldLoans

/-! A field may reside in a separate frame slot or inside the value
    of any enclosing record. Packing a product moves its fields up
    one level of their declared route. Unpacking moves them down. -/
namespace Vive.Compiler.Correspondence.Framed.Residence
open Core Reference FieldLoan
open Frame.Order (Performs)

variable {ids : List Nat} {values vs : List Reference.Value} {i : Nat}

private theorem gathered {s : Slots} {value : Reference.Value} {i : Nat}
    (read : ids.mapM (liveAt s) = .ok values) (pos : ids[i]? = some slot) (holds : liveAt s slot = .ok value) :
    values[i]? = some value := by
  induction ids generalizing i values with
  | nil => simp at pos
  | cons h ids ih =>
    rw [List.mapM_cons] at read
    obtain ⟨v,got,more⟩ := Result.bind_ok read
    obtain ⟨vs,all,eq⟩ := Result.bind_ok more
    cases eq
    cases i with
    | zero => cases pos; cases Except.ok.inj (holds.symm.trans got); rfl
    | succ j => exact ih (i:=j) (values:=vs) all pos

private def distribute (s : Slots) (indices : List Nat) (vs : List Reference.Value) :=
  (indices.zip vs).foldl (fun (t : Slots) (i,v) => t.set! i (some v)) s

private theorem other {s : Slots} (away : slot ∉ ids) : liveAt (distribute s ids vs) slot = liveAt s slot := by
  induction ids generalizing s vs with
  | nil => rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      have diff : x ≠ slot := fun eq => away (eq ▸ List.mem_cons_self)
      change liveAt (distribute (s.set! x (some v)) xs vs) slot = _
      rw [ih (fun h => away (.tail _ h))]
      simp [liveAt,diff]

private theorem distributed {s : Slots} {i : Nat} (pos : ids[i]? = some slot) (init : vs[i]? = some v)
    (fresh : slot ∉ ids.drop (i+1)) (inside : slot < s.size) :
    liveAt (distribute s ids vs) slot = .ok v := by
  induction ids generalizing i vs s with
  | nil => simp at pos
  | cons x xs ih =>
    cases vs with
    | nil => simp at init
    | cons y ys =>
      change liveAt (distribute (s.set! x (some y)) xs ys) slot = _
      cases i with
      | zero =>
        cases pos
        cases init
        rw [other (by simpa using fresh)]
        exact liveAt_set_self inside _
      | succ j => exact ih pos init (by simpa using fresh) (by simpa using inside)

private theorem clear_size (s : Slots) (ids : List Nat) : (ids.foldl (fun t i => t.set! i none) s).size = s.size := by
  induction ids generalizing s with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons,ih]; simp

def Sees (s : Slots) (slot : Nat) (fields : List Nat) (value : Reference.Value) :=
  ∃ root, liveAt s slot = .ok root ∧ readFields root fields = .ok value

theorem pack (op : Performs g dec policy s (.pack parent ids) event ok t)
    (pos : ids[i]? = some slot) (bound : parent < s.size) (seen : Sees s slot path value) :
    Sees t parent (i::path) value := by
  cases op with
  | primitive raw =>
    obtain ⟨vs,read,eq⟩ := Result.bind_ok raw
    cases eq
    obtain ⟨item,got,there⟩ := seen
    have at_ := gathered read pos got
    exact ⟨.record vs,liveAt_set_self (by rw [clear_size]; exact bound) _,by simpa [readFields,List.foldlM_cons,at_] using there⟩
  | denied no => cases no
  | scheduled e => cases e

theorem unpack (op : Performs g dec policy s (.unpack parent ids) event ok t)
    (pos : ids[i]? = some slot) (bound : slot < s.size) (fresh : slot ∉ ids.drop (i+1))
    (seen : Sees s parent (i::path) value) : Sees t slot path value := by
  obtain ⟨base,got,tail_⟩ := seen
  rw [readFields,List.foldlM_cons] at tail_
  obtain ⟨child,field,rest⟩ := Result.bind_ok tail_
  split at field
  · rename_i fs
    split at field
    · rename_i v key
      cases field
      cases op with
      | primitive raw =>
        obtain ⟨base,read,eq⟩ := Result.bind_ok raw
        cases Except.ok.inj (read.symm.trans got)
        cases eq
        exact ⟨child,distributed (s := s.set! parent none) pos key fresh (by simpa using bound),rest⟩
      | denied no => cases no
      | scheduled e => cases e
    · contradiction
  · contradiction

structure Place where
  base : Nat
  route : List Node

namespace Place

def storage (initial : Nat) : List Node → Nat → Nat
  | _,0 => initial
  | [],_ => initial
  | x::xs,k+1 => storage x.child xs k

def slotAt (p : Place) := storage p.base p.route

def tailAt (p : Place) (k : Nat) := (p.route.drop k).map Node.ordinal

abbrev Visible (p : Place) (k : Nat) (s : Slots) (value : Reference.Value) :=
  Sees s (p.slotAt k) (p.tailAt k) value

private theorem storage_get {xs : List Node} (hit : xs[i]? = some x) : storage start xs (i+1) = x.child := by
  induction xs generalizing i start with
  | nil => simp at hit
  | cons h rest ih =>
    cases i with
    | zero => cases hit; simp [storage]
    | succ j => exact ih (i := j) hit

private theorem next {p : Place} (hit : p.route[i]? = some x) :
    p.slotAt (i+1) = x.child ∧ p.tailAt i = x.ordinal :: p.tailAt (i+1) := by
  obtain ⟨bound,e⟩ := List.getElem?_eq_some_iff.mp hit
  refine ⟨storage_get hit,?_⟩
  unfold tailAt
  rw [List.drop_eq_getElem_cons bound,e,List.map_cons]

section
variable {base : Nat}

theorem endpoint (route : Opened p base names_ xs leaf) : storage base xs xs.length = leaf := by
  induction route with
  | root => rfl
  | field _ _ _ ih => exact ih

theorem atLeaf (route : Opened p base names_ xs leaf) (present : liveAt s leaf = .ok value) :
    Visible ⟨base,xs⟩ xs.length s value := by
  change Sees s (storage base xs xs.length) _ value
  rw [endpoint route]
  exact ⟨value,present,by simp [tailAt,readFields]; rfl⟩

theorem atRoot (route : Opened p base names_ xs leaf) (v : Visible ⟨base,xs⟩ 0 s value) :
    ∃ record, liveAt s base = .ok record ∧
      Selects p.context.linked.records (ValueInputs.bodyScope p.script.frame).layoutSite (typeOf p base) names_ record value := by
  obtain ⟨top,get,fields⟩ := v
  exact ⟨top,by simpa [slotAt,storage] using get,route.layout.selects fields⟩
end

inductive Motion (p : Place) (width : Nat) : Op → Nat → Nat → Prop where
  | stay (safe : Frame.Homes.stable op (p.slotAt k) = true) : Motion p width op k k
  | close (at_ : p.route[k]? = some f) (member : children[f.ordinal]? = some f.child) (bound : p.slotAt k < width) :
      Motion p width (.pack (p.slotAt k) children) (k+1) k
  | split (at_ : p.route[k]? = some f) (member : children[f.ordinal]? = some f.child)
      (bound : f.child < width) (last : f.child ∉ children.drop (f.ordinal+1)) :
      Motion p width (.unpack (p.slotAt k) children) k (k+1)

theorem Motion.level {p : Place} (motion : p.Motion width op k d) (start : k ≤ p.route.length) :
    d ≤ p.route.length := by
  cases motion with
  | stay => exact start
  | close => omega
  | split pos => exact (List.getElem?_eq_some_iff.mp pos).1

theorem Motion.move {p : Place} (motion : p.Motion width op k j) (size : s.size = width)
    (act : Performs g dec policy s op e ok t) (v : p.Visible k s value) : p.Visible j t value := by
  unfold Visible at v ⊢
  cases motion with
  | stay safe =>
    obtain ⟨x,has,get⟩ := v
    have eq := Frame.Lifetime.unchanged (key := .reg (p.slotAt k)) act safe
    exact ⟨x,eq.trans has,get⟩
  | close pos at_ bound =>
    rw [(next pos).1] at v
    rw [(next pos).2]
    exact pack act at_ (by rwa [size]) v
  | split pos at_ bound last =>
    rw [(next pos).2] at v
    rw [(next pos).1]
    exact unpack act at_ (by rwa [size]) last v

def motion (p : Place) (width k : Nat) (op : Op) : Option {j // p.Motion width op k j} :=
  if safe : Frame.Homes.stable op (p.slotAt k) then some ⟨k,.stay safe⟩ else
    match op,k with
    | .pack parent children,d+1 =>
      match hit : p.route[d]? with
      | none => none
      | some f =>
        if h : p.slotAt d = parent ∧ children[f.ordinal]? = some f.child ∧ p.slotAt d < width then
          some ⟨d,h.1 ▸ .close hit h.2.1 h.2.2⟩
        else none
    | .unpack parent children,d =>
      match hit : p.route[d]? with
      | none => none
      | some f =>
        if h : p.slotAt d = parent ∧ children[f.ordinal]? = some f.child ∧
            f.child < width ∧ f.child ∉ children.drop (f.ordinal+1) then
          some ⟨d+1,h.1 ▸ .split hit h.2.1 h.2.2.1 h.2.2.2⟩
        else none
    | _,_ => none

theorem blocked {p : Place} (absent : p.motion width k op = none) : Frame.Homes.stable op (p.slotAt k) = false := by
  cases h : Frame.Homes.stable op (p.slotAt k) with
  | false => rfl
  | true => simp [motion,h] at absent

end Place

end Vive.Compiler.Correspondence.Framed.Residence
