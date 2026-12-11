-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Parser
import Vive.C.Sync.Carried.Method
import Vive.C.Sync.Carried.Port
import Vive.C.Sync.Lock.Repetition

/-! Symbolically execute the compiled method and compare its complete returned frame under each possible outcome. At a blocking retry site, one refusal must return the full caller stack to the same interaction endpoint. This establishes arbitrarily many repetitions before the final accepted call. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Lock (IssuedAt Served)
variable {p : Program} {ty : TypeInfo} {r : Role} {d : Decision} {x : Input α} {h last : Heap α}

def start (p : Program) (sym : String) (ms : List Mode) (r : Role) := Lock.start p (Native.cost p) sym symbolic ms (template.inputs r)
def route (ty : TypeInfo) (p : Program) (sym : String) (ms : List Mode) (r : Role) :=
  Lock.Repetition.run ((test ty).post p) (start p sym ms r)

def Returns (ty : TypeInfo) (p : Program) (sym : String) (ms : List Mode) (r : Role) (d : Decision) (n : Nat) :=
  route ty p sym ms r (template.ops r d n) = some (.ret (template.out r d))
instance : Decidable (Returns ty p sym ms r d n) := by unfold Returns; infer_instance

def Loop (ty : TypeInfo) (p : Program) (sym : String) (ms : List Mode) (r : Role) :=
  Lock.Repetition.Repeat ((test ty).post p) (start p sym ms r) (template.opening r) (template.raw r false)
instance : Decidable (Loop ty p sym ms r) := by unfold Loop Lock.Repetition.Repeat; infer_instance

def Paths (ty : TypeInfo) (p : Program) (sym : String) (ms : List Mode) (r : Role) :=
  Returns ty p sym ms r .accepted 0 ∧
  (r.may .exhausted → Returns ty p sym ms r .exhausted 0) ∧
  (r.may .denied → Returns ty p sym ms r .denied 0) ∧ (r.retry → Loop ty p sym ms r)
instance : Decidable (Paths ty p sym ms r) := by unfold Paths; infer_instance

private theorem Paths.one (pl : Paths ty p sym ms r) (admit : r.may d) : Returns ty p sym ms r d 0 := by
  cases d
  · exact pl.2.1 admit
  · exact pl.2.2.1 admit
  · exact pl.1

theorem Paths.valid (pl : Paths ty p sym ms r) (ok : Allowed r d n) : Returns ty p sym ms r d n := by
  have basic := pl.one ok.1
  rcases ok.2 with rfl|loop
  · exact basic
  · unfold Returns Values.ops at *
    split <;> rename_i h
    · simpa [h] using basic
    · have eq := Lock.Repetition.Repeat.absorb (pl.2.2.2 loop) n (template.raw r d.ok :: template.suffix r d.ok)
      unfold route
      rw [eq]; simpa [route,h] using basic

structure Plan (u : TranslationUnit) (sym : String) (r : Role) where
  ty : TypeInfo
  inferred : payload u sym r = some ty
  nonempty : 0 < ty.size.toNat
  modes : List Mode
  form : params ty r modes
  checks : Paths ty (program u ty) sym modes r

/-- Methods on the same payload use one reading of the translation unit.
    A hit carries the exact program for this type, including its byte size. -/
structure Programs (u : TranslationUnit) where
  unit : {r // r = UnitReader.prepare u} := ⟨_,rfl⟩
  byType : Std.DHashMap TypeInfo (fun ty => {p // p = program u ty}) := {}

private def Programs.read (seen : Programs u) (ty : TypeInfo) : {p // p = program u ty} × Programs u :=
  match seen.byType.get? ty with
  | some p => (p,seen)
  | none =>
    let p : {p // p = program u ty} := ⟨seen.unit.val.program ty,by rw [seen.unit.property]; rfl⟩
    (p,{seen with byType := seen.byType.insert ty p})

def planWith (u : TranslationUnit) (sym : String) (r : Role) (seen : Programs u) : Option (Plan u sym r × Programs u) :=
  match got : seen.unit.val.payload sym r with
  | none => none
  | some ty => do
    have inferred : payload u sym r = some ty := by rwa [seen.unit.property] at got
    let (p,seen) := seen.read ty
    let fn ← Callback.Workers.find p.val sym
    if ok : 0 < ty.size.toNat ∧ params ty r fn.modes ∧ Paths ty p.val sym fn.modes r then
      return (⟨ty,inferred,ok.1,fn.modes,ok.2.1,p.property ▸ ok.2.2⟩,seen)
    none

def plan? (u : TranslationUnit) (sym : String) (r : Role) : Option (Plan u sym r) :=
  (planWith u sym r {}).map Prod.fst

abbrev Plan.run (pl : Plan u sym r) (header text : String) (x : Input α) :=
  (engine pl.ty α).execute pl.ty.size (program u pl.ty) sym header text pl.modes (x.values.inputs r)

theorem Plan.returns (pl : Plan u sym r) (ok : Allowed r d n)
    (calls : IssuedAt pl.ty.size header text policy 0 h (x.values.ops r d n) last es)
    (budget : (x.values.ops r d n).length ≤ k) :
    pl.run header text x policy h k = some ⟨x.values.out r d,x.values.ops r d n,last,es⟩ := by
  have exact_ := pl.checks.valid (n := n) ok
  have issued_ := calls
  rw [←ops_eq] at issued_ budget
  have run_ := (x.refines (ty := pl.ty)).executes exact_ issued_ (by simpa using budget)
  change (engine pl.ty α).execute _ _ _ _ _ _ (x.bind.slots (template.inputs r)) _ _ _ =
    some ⟨x.bind.result (template.out r d),(template.ops r d n).map x.event,last,es⟩ at run_
  rw [inputs_eq,out_eq,ops_eq] at run_
  exact run_

end Vive.C.Sync.Carried
