-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Header

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (Product Member)
open Vive.Compiler.Package.MemoFile (Packet Entry Contents response)
open Packages.Memo (emitted)

structure OutputRow where
  entry : Entry
  header : Packet
  worker : Member

def OutputRow.lines (p : OutputRow) := [p.header.text,p.entry.2.key.encode]

def OutputRow.member (p : OutputRow) := if p.header.omitBody then {p.worker with body := none} else p.worker

def OutputRow.omitted (p : OutputRow) := if p.header.omitBody then some p.entry.1 else none

def outputRows (r : Product) (c : Contents) (inc : Bool) (xs : List Entry) (ys : List Member) :=
  xs.zipWith (fun p m => OutputRow.mk p (prepare r c inc p m) m) ys

def publication (r : Product) (c : Contents) (inc : Bool) := outputRows r c inc r.cache r.image.members

def lines (xs : List OutputRow) := xs.flatMap OutputRow.lines

def members (xs : List OutputRow) := xs.map OutputRow.member

def omissions (xs : List OutputRow) := xs.filterMap OutputRow.omitted

def sent (p : Product) (c : Contents) (inc : Bool) :=
  let xs := publication p c inc
  response p.toAdmissionReport inc (members xs) (omissions xs).toArray

def Aligned (r : Product) := r.cache.map Prod.fst = emitted r

private theorem items (hdr : Entry → Member → Packet) {xs : List Entry} {ys : List Member}
    (eq : xs.map Prod.fst = ys.map (·.signature.name)) :
    let zs := xs.zipWith (fun p m => OutputRow.mk p (hdr p m) m) ys
    zs.map OutputRow.entry = xs ∧ zs.map OutputRow.worker = ys ∧
      ∀ p ∈ zs, p.entry.1 = p.worker.signature.name ∧ p.header = hdr p.entry p.worker := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj eq
      obtain ⟨entries,decls,ok⟩ := ih b
      simp only [List.zipWith_cons_cons, List.map_cons, List.forall_mem_cons]
      exact ⟨congrArg (x::·) entries, congrArg (y::·) decls,⟨a,True.intro⟩,ok⟩

theorem inventory (align : Aligned r) :
    (publication r c inc).map OutputRow.entry = r.cache ∧ (publication r c inc).map OutputRow.worker = r.image.members ∧
    ∀ p ∈ publication r c inc, p.entry.1 = p.worker.signature.name ∧ p.header = prepare r c inc p.entry p.worker :=
  items (prepare r c inc) align

theorem decoded (align : Aligned r) (old : Coherent c) (from_ : Carries c.previous.toList r)
    (valid : ∀ row ∈ publication r c inc, Recoverable row.header) :
    ∀ p ∈ publication r c inc, Decodes p.header.text p.entry := by
  obtain ⟨entries,_,ready⟩ := inventory (c := c) (inc := inc) align
  intro p hit
  have ok := valid p hit
  rw [(ready p hit).2] at ok ⊢
  have mem : p.entry ∈ r.cache := entries ▸ List.mem_map.mpr ⟨p,hit,rfl⟩
  exact restored old from_ mem ok

end ViveProofs.Packages.Codec.Memo
