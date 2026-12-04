-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Producer
import ViveProofs.Packages.Codec.Recovery.Index
import ViveProofs.Packages.Codec.Memo.Command

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Diagnostics.Cache (key)
open Vive.Compiler.Package (Body)
open Vive.Compiler.Package.MemoFile (Header decode)
open Memo (OutputRow)
open Cost.Cache (Job)

deriving instance DecidableEq for SSA.Formal

def Confirmed (a b : SSA.Signatures) (ins : Instr) :=
  match Cost.Cache.Reads.target ins with
  | none => True
  | some n => a.get! n = b.get! n

instance : Decidable (Confirmed a b ins) := by unfold Confirmed; split <;> infer_instance

def Calls (a b : SSA.Signatures) (code : Array Instr) := ∀ ins ∈ code.toList, Confirmed a b ins

instance : Decidable (Calls a b code) := by unfold Calls; infer_instance

def Compatible (c : Admission.Bodies) (x : Admission.Body) :=
  Calls (expected (key c x)).project.signatures c.signatures x.code

theorem agree (h : Compatible c x) : Agree (expected (key c x)).project.signatures c.signatures x.code :=
  fun _ _ _ _ _ _ _ get => h _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? get))

theorem available (h : Indexed c) : Compatible c b := by
  have ok := signatures (b:=b) h
  intro ins m
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp m
  simp only [Array.getElem?_toList] at e
  cases ins <;> try exact True.intro
  rename_i op _ _
  cases op <;> try exact True.intro
  exact ok _ _ _ _ _ _ _ e

instance : Decidable (Compatible c b) := by unfold Compatible; infer_instance

/-- Check the typed key's round trip and the signatures of the
    physical call targets. Eligibility depends on the current source. -/
def Supports (c : Admission.Bodies) (x : Result Admission.Body) :=
  match x with
  | .error _ => True
  | .ok b => (printed (key c b)).isOk ∧ Compatible c b

instance : Decidable (Supports c x) := by unfold Supports; split <;> infer_instance

def Batch (c : Admission.Bodies) := ∀ x ∈ c.resolved, Supports c x

instance : Decidable (Batch c) := by unfold Batch; infer_instance

def Resolves (job : Job) := Batch job.batch

instance : Decidable (Resolves j) := by unfold Resolves; infer_instance

def header (inc : Bool) (r : OutputRow) : Header :=
  (r.entry.1,r.entry.2.toSavedFrame,if inc then r.worker.body.bind Body.details? else none)

def Labeled (inc : Bool) (row : OutputRow) := decode row.header.text = .ok (header inc row)

instance : Decidable (Labeled inc row) :=
  letI : DecidableEq Json := Text.Json.equal
  letI : DecidableEq Vive.Compiler.Package.SavedFrame := Memo.sameFrame
  Memo.accepted _ _

theorem labeled (ok : Labeled inc row) : Memo.Decodes row.header.text row.entry := by
  unfold Memo.Decodes;rw [ok];rfl

def Recoverable (row : OutputRow) := ∀ n frame tags, decode row.header.text = .ok (n,frame,some tags) →
    ∃ b, row.worker.body = some b ∧ materialize row.header.text row.entry.2.key.encode = .ok (row.entry.1,body b)

theorem recovers (origin : Original prev job.batch row) (good : Resolves job)
    (tagged : Labeled inc row) : Recoverable row := by
  obtain ⟨b,q,hidden,mem,phys,_,frame_,wire,packed,_⟩ := origin
  obtain ⟨text,refs⟩ := good (.ok b) mem
  intro n frame tags get
  let w := Body.pack (Publication.markBody hidden q)
  have eq := Except.ok.inj (tagged.symm.trans get)
  obtain ⟨n_,rest⟩ := Prod.mk.inj eq
  obtain ⟨forwards,marked⟩ := Prod.mk.inj rest
  change (if inc then row.worker.body.bind Body.details? else none) = some tags at marked
  have data : w.details? = some tags := by
    split at marked <;> try contradiction
    rw [packed] at marked;exact marked
  refine ⟨w,packed,?_⟩
  unfold materialize
  rw [get,wire]
  simp only [bind,Except.bind]
  rw [fields data,(printed_iff _).mp text]
  change Except.ok (n, build _ (attributes w) frame) = _
  rw [←n_,←forwards,frame_,issued phys (agree refs)]

def Printed (job : Job) := ∀ b, .ok b ∈ job.batch.resolved → (printed (key job.batch b)).isOk

theorem source (prepared : Cost.Cache.Request.prepare r = .ok job)
    (names : ∀ d ∈ job.batch.program.procs, Proper d) (files : Printed job) : Resolves job := by
  have good := indexed job prepared names
  intro item mem
  cases item with
  | error _ => exact True.intro
  | ok b => exact ⟨files b mem,available good⟩

end ViveProofs.Packages.Codec.Recovery
