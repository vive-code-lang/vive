-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Collector

/-! Actual dependency revalidation in original owner order, including diagnostics emitted by each reader. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

abbrev Set := Std.HashSet String
abbrev Pending := MProd Set Server

def affected (changed : Option String) (k : String) (f : OpenFile) :=
  changed.all (fun path => k == path || f.index.error.isSome || f.index.files.toList.any (·.2 == path))

def needs (s : Server) (changed : Option String) (uri : String) :=
  ∃ (key : String) (f : OpenFile), s.docs[key]? = some f ∧ f.uri = uri ∧ affected changed key f

def replaceIndex (f : OpenFile) (i : Index) (d : Option (String × Json)) : OpenFile :=
  {f with index := i,previous := if i.error.isNone then some i else f.previous,diagnostic := d}

def Review (prior_ during : Server) (f g : OpenFile) (u v : IO.RealWorld) :=
  ∃ idx t diag, Returned (validate f.index.doc prior_.texts during) u idx t ∧
    Returned (idx.error.mapM (report idx during)) t diag v ∧ g = replaceIndex f idx diag

theorem Review.identity (h : Review prior_ during f g u v) : buffer g = buffer f := by
  obtain ⟨idx,_,diag,valid,_,rfl⟩ := h
  simp only [buffer,replaceIndex,validation valid]

inductive Scan (prior_ : Server) (changed : Option String) :
    List Owner → Pending → IO.RealWorld → Pending → IO.RealWorld → Prop
  | nil : Scan prior_ changed [] state u state u
  | unchanged (clear : ¬affected changed k f) (rest : Scan prior_ changed xs st u result v) :
      Scan prior_ changed ((k,f) :: xs) st u result v
  | updated (dirty : affected changed k f) (review : Review prior_ st.2 f g u t)
      (rest : Scan prior_ changed xs ⟨st.1.insert f.uri, put st.2 k g⟩ t result v) :
      Scan prior_ changed ((k,f) :: xs) st u result v

def visit (prior_ : Server) (changed : Option String) (x : Owner) (st : Pending) : IO (ForInStep Pending) := do
  let (k,f) := x
  if affected changed k f then
    let idx ← validate f.index.doc prior_.texts st.2
    let diag ← idx.error.mapM (report idx st.2)
    return .yield ⟨st.1.insert f.uri, put st.2 k (replaceIndex f idx diag)⟩
  return .yield st

theorem scan (run : Returned (forIn xs st (visit prior_ changed)) u result v) : Scan prior_ changed xs st u result v := by
  induction xs generalizing st u with
  | nil => obtain ⟨rfl,rfl⟩ := given.mp run; exact .nil
  | cons x xs ih =>
    obtain ⟨k,f⟩ := x
    rw [List.forIn_cons] at run
    obtain ⟨move,t,one,rest⟩ := then_.mp run
    simp only [visit] at one
    split at one
    · rename_i dirty
      obtain ⟨idx,w,ok,one⟩ := then_.mp one
      obtain ⟨diag,z,send,one⟩ := then_.mp one
      obtain ⟨rfl,rfl⟩ := given.mp one
      exact .updated dirty ⟨_,_,_,ok,send,rfl⟩ (ih rest)
    · rename_i clear
      obtain ⟨rfl,rfl⟩ := given.mp one
      exact .unchanged clear (ih rest)


end Broadcast

end ViveProofs.Diagnostics.Editor
