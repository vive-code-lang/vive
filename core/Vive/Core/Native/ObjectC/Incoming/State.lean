-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Incoming.Selection
import Vive.Core.Native.ObjectC.Machine.Change

namespace Vive.Core.Native.ObjectC.Incoming
open Reference Reference.Interleaving
open C.Objects.Machine (Datum Bases)
open Machine (Kind Scope Cells Match)
variable {ctx : Scope} {p : Addresses} {base : Bases} {m : Memory} {s : Slots} {c : Cells} {i : Nat}

def kind : Kind → Kind
  | .slice t => .incoming t false
  | .reference t => .incoming t true
  | k => k

def scope (q : CheckedProc) (rs : List Record) (w : C.Objects.Machine.Code) : Scope :=
  let ctx := Machine.scope q rs w
  {ctx with kinds := ctx.kinds.map kind,alignments := ⟨ctx.alignments.align,[]⟩}

/-- Ordinary descriptors may write their extent. External typed
    slices and element pointers read protected bytes at their live
    addresses. This qualification supplements the shared invariant
    for scalars, byte views and local aggregate copies. -/
def Access (p : Addresses) (base : Bases) (m : Memory) (v : Value) (u : Option Datum) : Kind → Prop
  | .incoming t ptr => ∃ raw, u = some raw ∧ Physical p base m t ptr v raw
  | .view stride => ∀ d, v = .byteView d → Covers (other p) d stride
  | _ => True

theorem Access.after (a : Access p base m v raw k) (edit : Confined (other p) m n) : Access p base n v raw k := by
  cases k <;> first | exact a | obtain ⟨value,hit,linked⟩ := a; exact ⟨value,hit,linked.after edit⟩

def Ready (ctx : Scope) (p : Addresses) (base : Bases) (m : Memory) (s : Slots) (c : Cells) :=
  ∀ {i : Nat} {v}, s[i]? = some (some v) → Access p base m v c[i]?.join (ctx.kind i)

structure State (ctx : Scope) (p : Addresses) (base : Bases) (m : Memory) (s : Slots) (c : Cells) : Prop where
  store : Match ctx base m s c
  ready : Ready ctx p base m s c

theorem Ready.after (a : Ready ctx p base m s c) (edit : Confined (other p) m n) : Ready ctx p base n s c :=
  fun hit => (a hit).after edit

theorem Ready.clear (a : Ready ctx p base m s c) (i : Nat) : Ready ctx p base m (s.set! i none) c := by
  intro j v h
  by_cases eq : i = j
  · subst i
    have lt : j < s.size := by simpa using (Array.getElem?_eq_some_iff.mp h).1
    simp [lt] at h
  · exact a (by simpa [eq] using h)

theorem Ready.retire (a : Ready ctx p base m s c) (xs : List Nat) :
    Ready ctx p base m (xs.foldl (fun t i => t.set! i none) s) c := by
  induction xs generalizing s with
  | nil => exact a
  | cons x xs ih => exact ih (a.clear x)

abbrev Carries (i : Nat) (c vals : Cells) := ∀ j, i ≠ j → vals[j]? = c[j]?

theorem carries (h : Machine.Change c (some i) src_ vals) : Carries i c vals := by
  intro j ne
  cases h <;> simp [ne]

theorem constant (h : Machine.Change c none src_ vals) : vals = c := by cases h; rfl

theorem Ready.put (a : Ready ctx p base m s c) (keeps : Carries i c vals) (insert_ : Access p base m v vals[i]?.join (ctx.kind i)) :
    Ready ctx p base m (s.set! i (some v)) vals := by
  intro j val hit
  by_cases eq : i = j
  · subst j
    have inside : i < s.size := by simpa using (Array.getElem?_eq_some_iff.mp hit).1
    simp [inside] at hit
    subst val
    exact insert_
  · rw [keeps _ eq]
    exact a (by simpa [eq] using hit)

theorem State.put (st : State ctx p base m s c) (bound : i < ctx.vars.length) (value : Machine.Holds ctx.alignments base m (ctx.kind i) v u)
    (ok : Access p base m v (some u) (ctx.kind i)) : State ctx p base m (s.set! i (some v)) (c.set! i (some u)) := by
  have lt : i < c.size := by rwa [st.store.size]
  exact ⟨st.store.updated bound value,Ready.put st.ready (by intro j ne; simp [ne]) (by simpa [lt] using ok)⟩

theorem State.set (st : State ctx p base m s c) (kind : ctx.kind i = .incoming t b) (val : Physical p base m t b v u) :
    State ctx p base m (s.set! i (some v)) (c.set! i (some u)) :=
  st.put (Scope.named kind) (by rw [kind]; exact .incoming val.basic) (by rw [kind]; exact ⟨u,rfl,val⟩)

private theorem present (read : liveAt s i = .ok v) : s[i]? = some (some v) := by
  unfold liveAt at read
  split at read <;> cases read
  apply Option.join_eq_some.mp
  assumption

theorem Ready.writer (h : Ready ctx p base m s c) (kind : ctx.kind i = .view w) (read : readByteView s i = .ok v) :
    Covers (other p) v w := by
  obtain ⟨x,live,ok⟩ := Result.bind_ok read
  cases x <;> cases ok
  have state := h (present live)
  rw [kind] at state
  exact state _ rfl

theorem Ready.range (h : Ready ctx p base m s c) (kind : ctx.kind i = .incoming t false) (read : liveAt s i = .ok v) :
    ∃ d xs, Arrays.Source v xs ∧ C.Objects.Incoming.view c i = some d ∧ Supplies p base m t d xs := by
  have state := h (present read)
  rw [kind] at state
  obtain ⟨raw,at_,val⟩ := state
  cases val with
  | range sel => exact ⟨_,_,.slice _,by simp [C.Objects.Incoming.view,Option.join_eq_some.mp at_],.inl sel⟩
  | blank z len => exact ⟨_,_,.slice _,by simp [C.Objects.Incoming.view,Option.join_eq_some.mp at_],.inr ⟨z,len⟩⟩
  | empty z => exact ⟨⟨0,0,0⟩,_,.slice _,by simp [C.Objects.Incoming.view,Option.join_eq_some.mp at_],.inr ⟨rfl,z⟩⟩

theorem Ready.item (h : Ready ctx p base m s c) (kind : ctx.kind i = .incoming t true) (read : liveAt s i = .ok v) :
    ∃ d val, v = .reference val ∧ C.Objects.Incoming.view c i = some d ∧ Item p base m d t val := by
  have state := h (present read)
  rw [kind] at state
  obtain ⟨raw,at_,val⟩ := state
  cases val with
  | item item => exact ⟨_,_,rfl,by simp [C.Objects.Incoming.view,Option.join_eq_some.mp at_],item⟩

end Vive.Core.Native.ObjectC.Incoming
