-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.View

/-! A represented resource retains the source member's value
and type at each declaration ordinal. Every owner has an issued
identity and a complete initialized word array. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

/-- The destructor never observes a scalar's bits or follows a borrowed pointer.
    Its original bytes can have any representation of the declared C type. -/
def passive : Value → Bool
  | .word _ | .fp .. | .span _ | .byteView _ | .slice .. | .reference _ => true
  | _ => false

inductive RepresentsIn (family : Family) : Nat → Shape → Payload → Value → Prop where
  | atom (bits : List UInt8) (pure_ : passive v) : RepresentsIn family depth (.atom name_) (.raw bits) v
  | word : RepresentsIn family depth .word (.word n) (.word n)
  | owner {id : Nat} {xs : Array UInt64} (fit : xs.size.toUInt64.toNat = xs.size) :
      RepresentsIn family depth .owner (.owner ⟨some id,xs.map some⟩) (.owner id xs)
  | product (xs : List Entry) (all : ∀ e ∈ xs, RepresentsIn family depth e.ty e.item e.value) :
      RepresentsIn family depth (.product (.ofList (xs.map Entry.ty))) (.pack (xs.map Entry.item)) (.record (xs.map Entry.value))
  | fixed (xs : List Entry) (all : ∀ e ∈ xs, RepresentsIn family depth e.ty e.item e.value) :
      RepresentsIn family depth (.fixed (.ofList (xs.map Entry.ty))) (.pack (xs.map Entry.item)) (.record (xs.map Entry.value))
  | absent (path : Path) (full : Nat) (row : Shapes) (members : Payloads)
      (null_ : (Payload.aggregate members).address? path = some none) :
      RepresentsIn family depth (.nullable path full row) (.niche path members) (.record [.word (1-full).toUInt64])
  | present (path : Path) (full : Nat) (xs : List Entry)
      (live : (Payload.aggregate (.ofList (xs.map Entry.item))).address? path = some (some ptr))
      (all : ∀ e ∈ xs, RepresentsIn family depth e.ty e.item e.value) :
      RepresentsIn family depth (.nullable path full (.ofList (xs.map Entry.ty))) (.niche path (.ofList (xs.map Entry.item)))
        (.record (.word full.toUInt64 :: xs.map Entry.value))
  | tagged (before after_ : List Shape) (xs : List Entry)
      (fit : before.length.toUInt64.toNat = before.length)
      (all : ∀ e ∈ xs, RepresentsIn family depth e.ty e.item e.value) :
      RepresentsIn family depth (.tagged (.ofList (before ++ .product (.ofList (xs.map Entry.ty)) :: after_)))
        (.tagged before.length (offset before) (.ofList (xs.map Entry.item)))
        (.record (.word before.length.toUInt64 :: xs.map Entry.value))
  | array (xs : List Entry) (each : ∀ e ∈ xs,e.ty = elem) (all : ∀ e ∈ xs, RepresentsIn family depth e.ty e.item e.value) :
      RepresentsIn family depth (.array xs.length elem) (.pack (xs.map Entry.item)) (.record (xs.map Entry.value))
  | arrayPrefix (xs : List Payload) (room : xs.length ≤ capacity)
      (live : RepresentsIn family depth (.array xs.length elem) (.pack xs) v) :
      RepresentsIn family depth (.arrayPrefix capacity elem) (.pack xs) v
  | cell (ptr : Nat) (held : RepresentsIn family depth elem item v) :
      RepresentsIn family depth (.cell elemName visit elem) (.cell ptr item) (.buffer 1 #[v])
  | store (d : Storage) (data : List Payload) (xs : List Entry) (v : Value)
      (view : View d data xs v) (ready : d.readable data.length)
      (same : ∀ e ∈ xs,e.ty = elem) (all : ∀ e ∈ xs, RepresentsIn family depth e.ty e.item e.value) :
      RepresentsIn family depth (.store d.kind elemName visit elem) (.storage d (.ofList data)) v

  | link (rule : family position = some t) (child : RepresentsIn family depth t x v) :
      RepresentsIn family (depth+1) (.link position alias) x v

theorem RepresentsIn.extend (h : RepresentsIn family depth t x val) (extra : Nat) :
    RepresentsIn family (extra+depth) t x val := by
  induction h with
  | atom bytes ok => exact .atom bytes ok
  | word => exact .word
  | owner size => exact .owner size
  | product xs _ ih => exact .product xs ih
  | absent path t fields xs h => exact .absent path t fields xs h
  | present path t xs h _ ih => exact .present path t xs h ih
  | fixed xs _ ih => exact .fixed xs ih
  | tagged before after_ xs fit _ ih => exact .tagged before after_ xs fit ih
  | array xs same _ ih => exact .array xs same ih
  | arrayPrefix xs room _ ih => exact .arrayPrefix xs room ih
  | cell ptr _ ih => exact .cell ptr ih
  | store s data xs v view ready same _ ih => exact .store s data xs v view ready same ih
  | link matched _ ih => exact .link matched ih

theorem RepresentsIn.deeper (h : RepresentsIn family depth t x v) (ok : depth ≤ n) :
    RepresentsIn family n t x v := by
  simpa only [Nat.sub_add_cancel ok] using h.extend (n-depth)

abbrev Represents := RepresentsIn (fun _ => none) 0

namespace Represents
export RepresentsIn (atom word owner product tagged absent present fixed array cell store)
end Represents

def Performs (t : Shape) (x : Payload) (go : Handler := Vive.C.Resources.absent) := t.plan.under go x = some (x.cleared,x.trace)

end ViveProofs.ABI.Resources
