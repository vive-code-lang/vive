-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Edit

namespace Vive.Core.Reference.ObjectCodec
open Interleaving.Objects (MemberByte)
variable {p s t : ObjectShape} {data : ByteArray}

/-- Two paths diverge at a sibling selection. A path and its
    enclosing aggregate share the same subtree. -/
def siblings [BEq α] : List α → List α → Bool
  | i :: xs, j :: ys => i != j || siblings xs ys
  | _,_ => false

/-- Selecting a different sibling gives the same result before
    and after a logical replacement, even for an invalid suffix. -/
theorem replace_other (h : replace whole path value = some next) (different : siblings path other) :
    readFields next other = readFields whole other := by
  induction path generalizing whole next other with
  | nil => contradiction
  | cons i path ih =>
    cases whole <;> try contradiction
    rename_i xs
    cases other with
    | nil => contradiction
    | cons j rest =>
      simp only [replace,bind,Option.bind_eq_some] at h
      obtain ⟨old,found,item,edit,finish⟩ := h
      cases finish
      by_cases same : i = j
      · subst j
        have bound := (List.getElem?_eq_some_iff.mp found).1
        have get : (xs.set i item)[i]? = some item := by simp [bound]
        rw [field_lookup get,field_lookup found]
        exact ih edit (by simpa [siblings] using different)
      · simp [readFields,List.foldlM_cons,same]

theorem Path.siblings (x : Path p xs s a) (y : Path p ys t b) (layout : aligned p) (different : ObjectCodec.siblings xs ys) :
    a + s.layout.size ≤ b ∨ b + t.layout.size ≤ a := by
  induction x generalizing ys t b with
  | root => cases ys <;> contradiction
  | @step root i c k tail target off found branch ih =>
    cases y with
    | root => contradiction
    | @step _ j d m ids _ shift selected leaf =>
      have left := aligned_part layout (List.mem_of_getElem? found)
      by_cases eq : i = j
      · subst j
        cases Option.some.inj (found.symm.trans selected)
        simp [ObjectCodec.siblings] at different
        rcases ih leaf left different with bound | bound <;> omega
      have right := aligned_part layout (List.mem_of_getElem? selected)
      have front := (branch.form left).2
      have back := (leaf.form right).2
      have ordered := (geometry layout).2
      rcases Nat.lt_or_gt_of_ne eq with before | after
      · have := ordered.before found selected before; omega
      · have := ordered.before selected found after; omega

/-- Independence can also hold when a byte lies in padding of the
    other object. Only scalar members count as accessed positions. -/
def Apart (s : ObjectShape) (a : Nat) (t : ObjectShape) (b : Nat) :=
  ∀ pos, MemberByte pos s a → MemberByte pos t b → False

theorem Path.apart (x : Path p xs s a) (y : Path p ys t b) (layout : aligned p) (different : ObjectCodec.siblings xs ys)
    (base : Nat) : Apart s (base+a) t (base+b) := by
  intro pos l r
  have := l.inside
  have := r.inside
  rcases x.siblings y layout different <;> omega

theorem Apart.read (sep : Apart s a t b) (left : aligned s) (right : aligned t)
    (src : a+s.layout.size ≤ data.size) (dst : b+t.layout.size ≤ data.size) (value : Writable s v) :
    readObject t (writeObject s data a v) b = readObject t data b := by
  have after : b+t.layout.size ≤ (writeObject s data a v).size := by rwa [Backing.object_extent]
  apply decode_same right after dst
  intro i hit
  apply (pattern_write left value src).frame
  exact fun h => sep _ h (by simpa using shiftMember hit b)

theorem Apart.commute (sep : Apart s a t b) (left : aligned s) (right : aligned t)
    (sa : a+s.layout.size ≤ data.size) (sb : b+t.layout.size ≤ data.size) (v : Writable s x) (w : Writable t y) :
    writeObject s (writeObject t data b y) a x = writeObject t (writeObject s data a x) b y := by
  have la : a+s.layout.size ≤ (writeObject t data b y).size := by rwa [Backing.object_extent]
  have rb : b+t.layout.size ≤ (writeObject s data a x).size := by rwa [Backing.object_extent]
  have l := pattern_write left v sa
  have r := pattern_write right w sb
  have lastL := pattern_write left v la
  have lastR := pattern_write right w rb
  apply bytesEqual
  intro i
  by_cases hit : MemberByte i s a
  · rw [lastR.frame i (sep i hit)]
    exact lastL.image.agrees l.image hit
  by_cases got : MemberByte i t b
  · rw [lastL.frame i hit]
    exact r.image.agrees lastR.image got
  rw [lastL.frame i hit, lastR.frame i got, l.frame i hit, r.frame i got]

/-- Two writes into different member paths of the same backing
    store commute, including when the old bytes are malformed. -/
theorem Path.commute (x : Path p xs s a) (y : Path p ys t b) (layout : aligned p) (different : ObjectCodec.siblings xs ys)
    (width : base+p.layout.size ≤ data.size) (v : Writable s u) (w : Writable t z) :
    writeObject s (writeObject t data (base+b) z) (base+a) u = writeObject t (writeObject s data (base+a) u) (base+b) z := by
  obtain ⟨l, ha⟩ := x.form layout
  obtain ⟨r, hb⟩ := y.form layout
  exact (x.apart y layout different base).commute l r (by omega) (by omega) v w

theorem Path.unaffected (x : Path p xs s a) (y : Path p ys t b) (layout : aligned p)
    (different : ObjectCodec.siblings xs ys) (width : base+p.layout.size ≤ data.size) (v : Writable s u) :
    readObject t (writeObject s data (base+a) u) (base+b) = readObject t data (base+b) := by
  obtain ⟨l, ha⟩ := x.form layout
  obtain ⟨r, hb⟩ := y.form layout
  exact (x.apart y layout different base).read l r (by omega) (by omega) v

end Vive.Core.Reference.ObjectCodec
