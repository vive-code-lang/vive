-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Fields
import Vive.Core.Reference.Primitive

/-!
# Representation of borrowed C records and logical host values

The application supplies initialized storage for the duration of the
call. Every declared member has its mapped content. A slice covers
whole elements at the C type's stride, and each is related to the
corresponding logical value. Text consists of exactly the selected
bytes, including embedded zeroes. This relation describes the caller's
obligations independently of any worker body.
-/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core
open Native.MappedC (Schema Member Logical)
open Reference (Value Memory ByteView)
open Vive.C.Mapped.Body (Datum Space Span Projection Element)

def truth (b : Bool) := if b then (1 : UInt64) else 0

def bytes (m : Memory) (v : ByteView) := (m.regions[v.region]?).map fun b =>
  (b.extract v.start (v.start+v.length)).data

inductive Rep (s : Schema) (m : Space) (h : Memory) : Logical → Option Datum → Option Value → Prop where
  | lowWord (w : UInt64) : Rep s m h .lowWord (some (.word w.toUInt32.toUInt64)) (some (.word w))
  | vector {b : Vive.C.Mapped.Vectors.Dense} (fits : b.Valid) :
      Rep s m h .vector (some (.vector b)) (some (.buffer b.storage.capacity (b.values.map Value.word)))
  | fullOwner {id : Nat} {words : Array UInt64} (fits : words.size.toUInt64.toNat = words.size) :
      Rep s m h .fullOwner (some (.owner ⟨some id,words.map some⟩)) (some (.owner id words))
  | owner {id : Nat} (fits : Native.MappedC.Owners.Contents.Supplied init data words) :
      Rep s m h (.owner init) (some (.owner ⟨some id,data⟩)) (some (.owner id words))
  | excluded (apart : active ≠ tag) :
      Rep s m h (.excluded tag) (some (.tagged active first ds)) (some (.record (.word active.toUInt64 :: vs)))
  | tagged {ty : Ty} {tag first : Nat} {ts : List Logical} {ds : List Datum} {vs : List Value}
      (arm : s.arm? ty tag = some (first,ts)) (left : ds.length = ts.length) (right : vs.length = ts.length)
      (members : ∀ (i : Nat) t, ts[i]? = some t → Rep s m h t ds[i]? vs[i]?) :
      Rep s m h (.product ty) (some (.tagged tag first ds)) (some (.record (.word tag.toUInt64 :: vs)))
  | product {ty : Ty} {ts : List Logical} {ds : List Datum} {vs : List Value}
      (layout : s.members? ty = some ts) (left : ds.length = ts.length) (right : vs.length = ts.length)
      (members : ∀ (i : Nat) t, ts[i]? = some t → Rep s m h t ds[i]? vs[i]?) :
      Rep s m h (.product ty) (some (.product ds)) (some (.record vs))
  | fixed {r : IntRep} (fit : r.lower ≤ v ∧ v ≤ r.upper) :
      Rep s m h (.fixed r) (some (.word (intWord v))) (some (.word (intWord v)))
  | octet (b : UInt8) : Rep s m h .octet (some (.word b.toUInt64)) (some (.octet b))
  | word : Rep s m h .word (some (.word n)) (some (.word n))
  | flag : Rep s m h .flag (some (.flag b)) (some (.word (truth b)))
  | text {v : Span} {b : ByteView} (valid : v.valid 1) (size : v.count.toNat = b.length)
      (located : bytes h b = some data) (same : m.read v = some data) :
      Rep s m h (.host .text) (some (.text v)) (some (.byteView b))
  | object (live : p ≠ 0)
      (members : ∀ i f, s.field record i = some f → ∃ d, f.select.Content m p d)
      (contents : ∀ i f d, s.field record i = some f → f.select.Content m p d →
        Rep s m h f.ty (some d) fields[i]?) :
      Rep s m h (.host (.record record)) (some (.object p)) (some (.reference (.record fields)))
  | sequence {v : Span} {cells : Array Value}
      (element : s.element ty = some e) (fits : v.valid (m.width e.ctype))
      (count : first + v.count.toNat = stop) (bound : stop ≤ cells.size)
      (contents : ∀ i : UInt64, i.toNat < v.count.toNat →
        Rep s m h (.host ty.type) (e.at m (UInt64.ofNat (v.base.toNat + i.toNat * (m.width e.ctype).toNat)))
          cells[first+i.toNat]?) :
      Rep s m h (.host (.slice ty)) (some (.sequence v)) (some (.slice cells first stop))

namespace Rep
variable {s : Schema} {m : Space} {h : Memory}

theorem present (rep : Rep s m h ty c v) : ∃ x y, c = some x ∧ v = some y := by
  cases rep <;> exact ⟨_,_,rfl,rfl⟩

theorem project (rep : Rep s m h (.host (.record name)) (some (.object obj)) (some (.reference (.record fs))))
    (field : s.field name i = some member) : Rep s m h member.ty (member.select.read m obj) fs[i]? := by
  cases rep with
  | object _ members contents =>
    obtain ⟨d,read⟩ := members i member field
    rw [read.exact]
    exact contents i member d field read

theorem item (rep : Rep s m h (.host (.slice ty)) (some (.sequence v)) (some (.slice cells first stop)))
    (kind : s.element ty = some e) (i : UInt64) (inside : i.toNat < v.count.toNat) :
    (v.offset (m.width e.ctype) i).toNat = v.base.toNat + i.toNat * (m.width e.ctype).toNat ∧
    Rep s m h (.host ty.type) (e.load m v i) cells[first+i.toNat]? := by
  cases rep with
  | sequence sel fits _ _ all =>
    cases Option.some.inj (sel.symm.trans kind)
    have addr := (Span.element fits i inside).1
    refine ⟨addr,?_⟩
    have related := all i inside
    rwa [← addr,UInt64.ofNat_toNat] at related

theorem compared (rep : Rep s m h (.host .text) (some (.text v)) (some (.byteView x)))
    (other : Rep s m h (.host .text) (some (.text w)) (some (.byteView y))) :
    ∃ xs ys, bytes h x = some xs ∧ bytes h y = some ys ∧ m.equal v w = some (xs == ys) := by
  cases rep with
  | text _ _ located read =>
    cases other with
    | text _ _ at_ read' => exact ⟨_,_,located,at_,Space.compared read read'⟩

end Rep
end ViveProofs.ABI.Mapped.Bodies
