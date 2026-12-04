-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Evidence

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Cost.Cache (Job Request)
open Memo (OutputRow publication)
open Vive.Compiler.Package (SourceRequest Admitted admitSources)
open Vive.Compiler.Package.MemoFile (Contents)
open Diagnostics.Editor (Returned)

def Labels (xs : List OutputRow) (inc : Bool) := ∀ row ∈ xs, Labeled inc row

instance : Decidable (Labels xs inc) := by unfold Labels;infer_instance

structure Certificate (r : Request) (xs : List OutputRow) (inc : Bool) where
  job : Job
  source : r.prepare = .ok job
  keys : Resolves job
  labels : Labels xs inc

/-- Reconstruct the actual key observations, check the typed fields
    in their printed text and check header metadata. The earlier
    version of the worker body is unnecessary for this check. -/
def certify (r : Request) (xs : List OutputRow) (inc : Bool) : Result (Certificate r xs inc) :=
  match h : r.prepare with
  | .error e => .error e
  | .ok j =>
    if key : Resolves j then
      if tags : Labels xs inc then .ok ⟨j,h,key,tags⟩
      else .error "memo header differs from its issued frame or source positions"
    else .error "memo key loses a source input or callable signature"

theorem certify_iff (r : Request) (xs : List OutputRow) (inc : Bool) :
    (certify r xs inc).isOk ↔ ∃ j, r.prepare = .ok j ∧ Resolves j ∧ Labels xs inc := by
  unfold certify
  split
  · rename_i e ran; simp [ran,Except.isOk,Except.toBool]
  · rename_i j ran
    by_cases has_ : Resolves j <;> by_cases tags : Labels xs inc <;> simp [ran,has_,tags,Except.isOk,Except.toBool]

abbrev Producer (req : SourceRequest) (deps : List Image) (c : Contents) (p : Admitted) (inc : Bool) :=
  Certificate (Memo.job req deps p) (publication p.product c inc) inc

def inspect (req : SourceRequest) (deps : List Image) (c : Contents) (p : Admitted) (inc : Bool) : Result (Producer req deps c p inc) :=
  certify (Memo.job req deps p) (publication p.product c inc) inc

variable {p : Admitted} {c : Contents}

theorem Producer.original (h : Producer r deps c p inc)
    (run : Returned (admitSources r deps c.previous.toList overlay) u p v) (prior : Memo.Frozen c)
    (mem : row ∈ publication p.product c inc) : Original (.ofList c.previous.toList) h.job.batch row := by
  have made : (Memo.job r deps p).produce c.previous.toList (Memo.refinement p) = .ok p.product := Loader.admitted_product run
  obtain ⟨j,prepare,rows⟩ := producer prior ordinary Packages.Memo.ordinary made
  cases Except.ok.inj (prepare.symm.trans h.source)
  exact rows _ mem

theorem Producer.materialized (h : Producer r deps c p inc)
    (run : Returned (admitSources r deps c.previous.toList overlay) u p v) (prior : Memo.Frozen c)
    (mem : row ∈ publication p.product c inc) : Recoverable row :=
  recovers (h.original run prior mem) h.keys (h.labels row mem)

end ViveProofs.Packages.Codec.Recovery
