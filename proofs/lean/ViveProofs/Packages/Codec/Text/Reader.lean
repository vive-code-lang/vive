-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Write
import ViveProofs.Packages.Codec.Reload
import ViveProofs.Packages.Codec.Text.Equality
import Vive.JsonInput
import Vive.JsonOutput

namespace ViveProofs.Packages.Codec.Text
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (Recipe)

/-- The data recovered by an archive reader, and the exact effect of
    its writer on this representation. -/
structure Schema (α : Type) [ToJson α] [FromJson α] where
  project : α → α
  read : Reconstruct project
  loaded : Fixed project
  wire : SameJson project

def archive : Schema Image := ⟨image,read_image,image_fixed,write_image⟩
def native : Schema Recipe := ⟨recipe,read_recipe,recipe_fixed,write_recipe⟩

variable {α : Type} [ToJson α] [FromJson α]
def decode (packet : Result Json) : Result α := packet >>= fromJson?
def read (bytes : String) : Result α := decode (Vive.JsonInput.parse bytes)

private theorem same (spec : Schema α) (x : α) (hit : decode packet = .ok v) :
    toJson v = toJson x ↔ v = spec.project x := by
  constructor
  · intro eq
    obtain ⟨_,_,got⟩ := Result.bind_ok hit
    have e := congrArg (fromJson? (α := α)) eq
    rw [spec.read v,spec.read x,spec.loaded got] at e
    exact Except.ok.inj e
  · intro eq; rw [eq,spec.wire x]

/-- A receipt for the actual parser result. The supplied bytes may differ
    in key order or whitespace. Only the typed contents are compared. -/
structure Receipt (spec : Schema α) (x : α) (packet : Result Json) where
  value : α
  decoded : decode packet = .ok value
  expected : value = spec.project x

theorem Receipt.restore {spec : Schema α} (ok : Receipt spec x packet) : decode packet = .ok (spec.project x) := ok.decoded.trans (congrArg Except.ok ok.expected)

/-- Compare the object received by the public loader with the issued
    value. Re-encoding both sides with one writer avoids treating the
    parser's choice of object tree as part of the transport contract. -/
def verify (spec : Schema α) (expected : α) (packet : Result Json) : Result (Receipt spec expected packet) :=
  match hit : decode (α := α) packet with
  | .error e => .error e
  | .ok actual =>
    letI := Json.equal (toJson actual) (toJson expected)
    if h : toJson actual = toJson expected then .ok ⟨actual,hit,(same spec expected hit).mp h⟩
    else .error "received contents differ from the issued value"

def certify (spec : Schema α) (expected : α) (bytes : String) := verify spec expected (Vive.JsonInput.parse bytes)

theorem verify_iff (spec : Schema α) (x : α) (packet : Result Json) :
    (verify spec x packet).isOk ↔ decode packet = .ok (spec.project x) := by
  unfold verify
  split
  · rename_i msg hit; simp [hit,Except.isOk,Except.toBool]
  · rename_i val hit
    split
    · rename_i eq
      have got := (same spec x hit).mp eq
      simp [hit,got,Except.isOk,Except.toBool]
    · rename_i eq
      have bad := mt (same spec x hit).mpr eq
      simp [hit,bad,Except.isOk,Except.toBool]

theorem certify_iff (spec : Schema α) (x : α) (bytes : String) :
    (certify spec x bytes).isOk ↔ read bytes = .ok (spec.project x) := verify_iff spec x _

/-- Accept the actual text emitted by the writer precisely when
    parsing it reconstructs the canonical value. -/
def emitted (spec : Schema α) (x : α) := certify spec x (Vive.JsonOutput.document (toJson x))

end ViveProofs.Packages.Codec.Text
