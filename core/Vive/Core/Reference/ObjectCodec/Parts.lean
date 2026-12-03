-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Layout
import Vive.Core.Reference.Interleaving.Objects

namespace Vive.Core.Reference.ObjectCodec
open Interleaving.Objects (MemberByte)
variable {s child : ObjectShape} {off shift pos : Nat}

def composite : ObjectShape → Bool
  | .scalar _ => false
  | _ => true

theorem paired {xs : List α} {ys : List β} : (a,b) ∈ xs.zip ys ↔ ∃ i : Nat, xs[i]? = some a ∧ ys[i]? = some b := by
  constructor
  · intro hit
    obtain ⟨i, bound, get⟩ := List.getElem_of_mem hit
    rw [List.getElem_zip, Prod.mk.injEq] at get
    exact ⟨i, List.getElem?_eq_some_iff.mpr ⟨_,get.1⟩, List.getElem?_eq_some_iff.mpr ⟨_,get.2⟩⟩
  · rintro ⟨i, x, y⟩
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.mp x
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp y
    have from_ := List.getElem_mem (l := xs.zip ys) (show i < (xs.zip ys).length by rw [List.length_zip]; omega)
    simpa only [List.getElem_zip] using from_

theorem product_parts (a : Nat) (fs : List ObjectShape) : parts (.product a fs) =
    (fs.attach.zip (ObjectShape.product a fs).layout.offsets).map (Prod.map Subtype.val id) := by
  rw [parts, ← List.zip_map_left]
  simp

theorem smaller (h : (child, shift) ∈ parts s) : sizeOf child < sizeOf s := by
  cases s with
  | scalar => cases h
  | array n e =>
    obtain ⟨_, _, eq⟩ := List.mem_map.mp h
    cases (Prod.mk.inj eq).1
    simp; omega
  | product a fs =>
    have := List.sizeOf_lt_of_mem (List.of_mem_zip h).1
    simp; omega

theorem aligned_part (ok : aligned s) (h : (child, shift) ∈ parts s) : aligned child := by
  cases s with
  | scalar => cases h
  | array n e =>
    obtain ⟨_, _, eq⟩ := List.mem_map.mp h
    cases (Prod.mk.inj eq).1
    simpa only [aligned] using ok
  | product a fs =>
    simp only [aligned, Bool.and_eq_true, List.all_eq_true] at ok
    exact ok.2 ⟨_, (List.of_mem_zip h).1⟩ (by simp)

theorem member (ok : aligned s) (h : (child, shift) ∈ parts s) (read : MemberByte pos child (off + shift)) :
    MemberByte pos s off := by
  have room := ((geometry ok).2.part h).2
  cases s with
  | scalar => cases h
  | array n e =>
    obtain ⟨i, _, eq⟩ := List.mem_map.mp h
    cases eq
    exact .item (by simpa [Nat.add_mul] using room) read
  | product a fs =>
    rw [product_parts] at h
    obtain ⟨⟨_, _⟩, at_, eq⟩ := List.mem_map.mp h
    cases eq
    exact .field at_ room read

theorem shiftMember (h : MemberByte pos s off) (n : Nat) : MemberByte (n + pos) s (n + off) := by
  induction h with
  | scalar => exact .scalar (by omega) (by omega)
  | item room _ ih => exact .item room (by simpa only [Nat.add_assoc] using ih)
  | field part room _ ih => exact .field part room (by simpa only [Nat.add_assoc] using ih)

private theorem mapped (xs : List α) (f : α → β) (g : β → Option γ) :
    (xs.map f).mapM g = xs.mapM (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, ih]

theorem attached (xs : List α) (f : α → Option β) : xs.attach.mapM (fun p => f p.val) = xs.mapM f := by
  rw [← mapped xs.attach Subtype.val]
  simp

def decodeParts (data : ByteArray) (base : Nat) (ps : List (ObjectShape × Nat)) :=
  ps.mapM fun (t, off) => readObject t data (base + off)

private theorem wrap (xs : Option (List Value)) : (do return Value.record (← xs)) = xs.map Value.record := by
  cases xs <;> rfl

theorem decode_parts (many : composite s) : readObject s data base = (decodeParts data base (parts s)).map Value.record := by
  cases s with
  | scalar => contradiction
  | array n e => rw [readObject, decodeParts, parts, mapped]; exact wrap _
  | product a fs => rw [readObject, decodeParts, product_parts, mapped]; exact wrap _

def encodeParts (data : ByteArray) (base : Nat) (ps : List (ObjectShape × Nat)) (xs : List Value) :=
  (ps.zip xs).foldl (fun bs ((t,off),v) => writeObject t bs (base + off) v) data

private theorem enumerate (xs : List α) (f : Nat → β) (len : xs.length = n) :
    ((List.range n).map f).zip xs = xs.zipIdx.map (fun (x,i) => (f i,x)) := by
  apply List.ext_getElem (by simp [len])
  intro i ha hb
  simp

theorem encode_parts (many : composite s) (len : xs.length = (parts s).length) :
    writeObject s data base (.record xs) = encodeParts data base (parts s) xs := by
  cases s with
  | scalar => contradiction
  | array n e =>
    rw [writeObject, encodeParts, parts, enumerate xs _ (by simpa [parts] using len), List.foldl_map]
    rfl
  | product a fs =>
    rw [writeObject, encodeParts, product_parts, List.zip_map_left, List.foldl_map]
    rfl

private theorem listed (f : α → Option β) (xs : List α) (ys : List β) :
    xs.mapM f = some ys ↔ ys.length = xs.length ∧ ∀ x y, (x,y) ∈ xs.zip ys → f x = some y := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    constructor
    · simp only [List.mapM_cons, bind, Option.bind_eq_some]
      rintro ⟨y, head, ys, tail, eq⟩
      cases eq
      obtain ⟨len, rows⟩ := (ih ys).mp tail
      refine ⟨by simp [len], ?_⟩
      intro a b hit
      rcases List.mem_cons.mp hit with eq | next
      · cases eq; exact head
      · exact rows a b next
    · rintro ⟨len, rows⟩
      cases ys with
      | nil => cases len
      | cons y ys =>
        have head := rows x y (.head _)
        have tail := (ih ys).mpr ⟨by simpa using len, fun a b has => rows a b (.tail _ has)⟩
        simp [List.mapM_cons, head, tail]

theorem unpacked {ps : List (ObjectShape × Nat)} : decodeParts data off ps = some xs ↔ xs.length = ps.length ∧
    ∀ s k x, ((s,k),x) ∈ ps.zip xs → readObject s data (off+k) = some x := by
  simp [decodeParts, listed, Prod.forall]

end Vive.Core.Reference.ObjectCodec
