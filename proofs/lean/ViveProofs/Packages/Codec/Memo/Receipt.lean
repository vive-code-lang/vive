-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Reader

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package.MemoFile (Entry Contents read splitLines load)
open Diagnostics.Editor (Returned)

structure Receipt (expected : List Entry) (lines : Array String) where
  contents : Contents
  parsed : read lines = .ok contents
  persisted : contents.previous.toList = expected.map stored

private theorem normalized (xs : List Entry) : packed (xs.map stored) = packed xs := by
  unfold packed
  rw [List.map_map];rfl

private theorem copies (xs : List Entry) (read_ : read lines = .ok c) :
    toJson (packed c.previous.toList) = toJson (packed xs) ↔ c.previous.toList = xs.map stored := by
  constructor
  · intro eq
    have copy := congrArg (List.map materialize) (packet_inj eq)
    have fix_ := (loaded read_).1
    rw [packet_eq,packet_eq,fix_] at copy;exact copy
  · intro eq; rw [eq,normalized]

/-- Check the entire memo against the frames and keys issued by the
    producer. The reader also records the exact header text and details
    for a subsequent incremental reply. -/
def certify (expected : List Entry) (lines : Array String) : Result (Receipt expected lines) :=
  match h : read lines with
  | .error e => .error e
  | .ok c =>
    let x := toJson (packed c.previous.toList)
    let y := toJson (packed expected)
    letI := Text.Json.equal x y
    if eq : x = y then .ok ⟨c,h,(copies expected h).mp eq⟩
    else .error "received frame or key differs from the package producer"

theorem certify_iff (xs : List Entry) (lines : Array String) :
    (certify xs lines).isOk ↔ ∃ c, read lines = .ok c ∧ c.previous.toList = xs.map stored := by
  unfold certify
  split
  · rename_i e ran
    simp [ran,Except.isOk,Except.toBool]
  · rename_i v ran
    dsimp only
    split
    · rename_i eq
      exact ⟨fun _ => ⟨v,ran,(copies _ ran).mp eq⟩,fun _ => rfl⟩
    · rename_i eq
      have bad := mt (copies xs ran).mpr eq
      simp [ran,bad,Except.isOk,Except.toBool]

theorem Receipt.reopened {text : String} (p : Receipt xs (splitLines text))
    (get : Returned (IO.FS.readFile path) u text v) :
    Returned (load (some path.toString)) u p.contents v :=
  Returned.then_.mpr ⟨text,v,get,Returned.lifted.mpr ⟨p.parsed,rfl⟩⟩

theorem Receipt.history (p : Receipt xs lines) (h : Cost.Cache.History r xs) :
    Cost.Cache.History r p.contents.previous.toList := by
  rw [p.persisted]
  exact h.save

end ViveProofs.Packages.Codec.Memo
