-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Packets
import ViveProofs.Packages.Codec.Text.Plan

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (Product Member)
open Vive.Compiler.Package.MemoFile (Packet Entry Contents writeRows publish)
open Diagnostics.Editor (Returned)
open Text.Files (Writes)

private theorem exists_unit (p : PUnit → Prop) : (∃ x, p x) ↔ p () :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨(),h⟩⟩

private def write (r : Product) (c : Contents) (inc : Bool) (h : IO.FS.Handle) :=
  writeRows h (.ofList r.reused) c.encoded inc

private def appended (rows : List OutputRow) (ms : Array Member) (ns : Array String) :=
  ((ms.toList ++ members rows).toArray, (ns.toList ++ omissions rows).toArray)

private theorem complete (r : Product) (c : Contents) (inc : Bool) (h : IO.FS.Handle)
    (entries : List Entry) (input : List Member) (ms : Array Member) (ns : Array String) :
    Returned (write r c inc h entries input ms ns) u out v ↔
      Writes h (lines (outputRows r c inc entries input)) u v ∧ out = appended (outputRows r c inc entries input) ms ns := by
  induction entries generalizing u input ms ns with
  | nil => simp [write,writeRows,lines,outputRows,Writes,appended,members,omissions,and_comm,eq_comm]
  | cons a es ih =>
    cases input with
    | nil =>
      rcases a with ⟨n,p⟩
      simp [write,writeRows,lines,outputRows,Writes,appended,members,omissions,and_comm,eq_comm]
    | cons b bs =>
      let hdr := prepare r c inc a b
      let rest := outputRows r c inc es bs
      let row := OutputRow.mk a hdr b
      let members_ := ms.push row.member
      let names := if hdr.omitBody then ns.push a.1 else ns
      have act : write r c inc h (a::es) (b::bs) ms ns = (do
          h.putStrLn hdr.text
          h.putStrLn a.2.key.encode
          write r c inc h es bs members_ names) := by
        rcases a with ⟨n,p⟩
        unfold write; rw [writeRows]
        unfold members_ names row OutputRow.member hdr prepare
        dsimp only
        split <;> rfl
      have tail : appended (row :: rest) ms ns = appended rest members_ names := by
        unfold appended members_ names members omissions OutputRow.omitted
        cases e : hdr.omitBody <;> simp [row,e]
      rw [act]
      change _ ↔ Writes h (hdr.text :: a.2.key.encode :: lines rest) u v ∧ out = appended (row::rest) ms ns
      rw [tail]
      simp only [Returned.then_,exists_unit,ih,Writes,←and_assoc,exists_and_right]
      rfl

def Written (output : String) (rows : List OutputRow) (u v : IO.RealWorld) :=
  ∃ h t, Returned (IO.FS.Handle.mk (output ++ ".memo") .write) u h t ∧ Writes h (lines rows) t v

theorem published (output : String) (r : Product) (c : Contents) (inc : Bool) :
    Returned (publish output r c.encoded inc) u data v ↔
      Written output (publication r c inc) u v ∧ data = sent r c inc := by
  unfold publish IO.FS.withFile
  constructor
  · intro ok
    obtain ⟨h,t,created,ran⟩ := Returned.then_.mp ok
    obtain ⟨arrays,_,done,next⟩ := Returned.then_.mp ran
    obtain ⟨saved,rfl⟩ := (complete r c inc h _ _ #[] #[]).mp done
    obtain ⟨rfl,rfl⟩ := Returned.given.mp next
    exact ⟨⟨h,t,created,saved⟩,rfl⟩
  · rintro ⟨⟨h,t,created,saved⟩,rfl⟩
    have work := (complete r c inc h r.cache r.image.members #[] #[]).mpr ⟨saved,rfl⟩
    exact Returned.then_.mpr ⟨h,t,created,Returned.then_.mpr ⟨_,v,work,rfl⟩⟩

end ViveProofs.Packages.Codec.Memo
