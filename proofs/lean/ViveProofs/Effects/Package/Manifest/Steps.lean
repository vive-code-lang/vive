-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Read
import ViveProofs.Surface.Rewrite.Arrays

/-! Ordered file receipts, physical location pairs and callable
    contributions of a single manifest module. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (Files Draft Access readUnit)
open Collection (Includes)
open ViveProofs.Surface.Rewrite (Ordered)

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M]

abbrev Slot := Bool × String

def slots (mode : Bool) (names : List String) : List Slot := names.map (fun n => (mode,n))

def requests (spec : ModuleSpec) := slots false (spec.core.getD []) ++ slots true (spec.surface.getD [])

inductive Steps (o : Observation M) (r : Access M) : Draft → List Slot → List Event → Draft → Prop
  | nil (s) : Steps o r s [] [] s
  | cons (step : Step o r mode n a e b) (rest : Steps o r b xs es c) : Steps o r a ((mode,n)::xs) (e::es) c

theorem Steps.append {o : Observation M} (first : Steps o r a xs es b) (more : Steps o r b ys fs c) :
    Steps o r a (xs++ys) (es++fs) c := by
  induction first with
  | nil => exact more
  | cons h _ ih => exact .cons h (ih more)

theorem receive {o : Observation M} {names : List String}
    (done_ : o.Returns (names.foldlM (readUnit r mode) prior) out) : ∃ es, Steps o r prior (slots mode names) es out := by
  induction names generalizing prior with
  | nil => cases o.returned done_; exact ⟨[],.nil _⟩
  | cons n ns ih =>
    obtain ⟨_,read,done_⟩ := o.then_ done_
    obtain ⟨_,item⟩ := step read
    obtain ⟨_,rest⟩ := ih done_
    exact ⟨_,.cons item rest⟩

def records (es : List Event) := es.map Event.file

def cells (es : List Event) := es.flatMap fun e => contributions true e.file.parsed

def typeCells (es : List Event) := es.flatMap fun e => typeContributions e.file.parsed

def locations (root : System.FilePath) (name canonical : String) := [(root / name).toString,canonical]

def paths (root : System.FilePath) (es : List Event) := es.flatMap fun e => locations root e.file.disk e.path

def Requested (o : Observation M) (r : Access M) (slot : Slot) (e : Event) :=
  e.file.disk = slot.2 ∧ Acquired o r slot.1 slot.2 e

variable {o : Observation M}

theorem Step.incorporates (h : Step o r mode file a e b) : Incorporates true e.file.parsed a.catalog b.catalog := by
  rw [h.result]; exact h.checked.incorporates

theorem Steps.catalog (h : Steps o r a slots_ es b) : Catalog.Extends a.catalog (cells es) b.catalog (typeCells es) := by
  induction h with
  | nil => exact .refl _
  | cons first _ ih =>
    rw [cells,typeCells,List.flatMap_cons,List.flatMap_cons]
    exact first.incorporates.catalog.append ih

theorem Steps.includes (h : Steps o r a slots_ es b) (mem : e ∈ es) (src : e.file.parsed = some u) : Includes true u b.catalog := by
  induction h with
  | nil => cases mem
  | cons one more ih =>
    rcases List.mem_cons.mp mem with rfl|hit
    · exact (one.incorporates.includes src).later more.catalog
    · exact ih hit

theorem Steps.owner (h : Steps o r a slots_ es b) (mem : e ∈ es) : e.file.module = a.catalog.name := by
  induction h with
  | nil => cases mem
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with rfl|hit
    · exact first.checked.address
    · exact (ih hit).trans (congrArg Prod.snd first.incorporates.catalog.address)

theorem Steps.ordered (h : Steps o r a slots_ es b) : Ordered (Requested o r) slots_ es := by
  induction h with
  | nil => simp [Ordered]
  | cons first _ ih => exact Ordered.cons.mpr ⟨⟨first.checked.disk,first.acquired⟩,ih⟩

theorem Steps.units (h : Steps o r a slots_ es b) : b.files.units.toList = a.files.units.toList ++ records es := by
  induction h with
  | nil => simp [records]
  | cons first _ ih => simpa [first.result,Files.receive,Files.path,records] using ih

theorem Steps.locations (h : Steps o r a slots_ es b) : b.files.paths.toList = a.files.paths.toList ++ paths r.root es := by
  induction h with
  | nil => simp [paths]
  | cons first _ ih => simpa [first.result,←first.checked.disk,Files.receive,Files.path,paths,Manifest.locations] using ih

end ViveProofs.Effects.Package.Manifest
