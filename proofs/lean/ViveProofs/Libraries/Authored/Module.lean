-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog

/-! A complete module carries an execution certificate for every
    requested type tuple of every public declaration in the
    captured root. Request sets retain a coverage proof. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

variable {lib : Inventory files}

structure Requests (lib : Inventory files) where
  instances : List (Query lib)
  covers : ∀ d : Entry lib, ∃ q∈instances,q.authored=d
def Requests.standard (lib : Inventory files) : Requests lib := ⟨requests lib,requested⟩
def Requests.withTypes (lib : Inventory files) (types : Entry lib → List Ty) : Requests lib :=
  ⟨lib.exports.attach.map (fun d => Query.mk d (types d)),fun d =>
    ⟨⟨d,types d⟩,List.mem_map.mpr ⟨d,List.mem_attach _ _,rfl⟩,rfl⟩⟩
def Requests.answers (s : Requests lib) := batch lib s.instances

def registered (a : Answer lib) := chooseRule lib.rules a.1
structure CheckedRow (a : Answer lib) where
  found : (registered a).isSome
  certificate : Certificate a.1 ((registered a).get found)
  selection : a.2=.ok certificate.selected
  read : ((registered a).get found).read? certificate.selected.graph certificate.selected.proc=some certificate.proof
def CheckedRow.rule {a : Answer lib} (r : CheckedRow a) := (registered a).get r.found
def inspectRow (a : Answer lib) : Result (CheckedRow a) :=
  match known : a.2 with
  | .error why => .error why
  | .ok s =>
    if found : (registered a).isSome then
      let r := (registered a).get found
      match h : r.read? s.graph s.proc with
      | none => .error s!"{a.1.inst.spelling}: selected body does not match {r.meaning.model}"
      | some c => .ok ⟨found,⟨s,c⟩,known,h⟩
    else .error s!"{a.1.inst.spelling}: no registered model"
theorem CheckedRow.issued {a : Answer lib} (r : CheckedRow a) :
    chooseRule lib.rules a.1=some r.rule ∧ a.2=.ok r.certificate.selected :=
  ⟨(Option.some_get r.found).symm,r.selection⟩
theorem CheckedRow.verified {a : Answer lib} (r : CheckedRow a) :
    (assess lib.rules a).verified := by
  have eq := r.issued
  have read : r.rule.read? r.certificate.selected.graph r.certificate.selected.proc=some r.certificate.proof := r.read
  simp [assess,eq.1,eq.2,Rule.inspect?,read,Assessment.verified]
abbrev Verified (lib : Inventory files) := Sigma (fun a : Answer lib => CheckedRow a)
private def collect : (as : List (Answer lib)) → Result {vs : List (Verified lib) // vs.map Sigma.fst=as}
  | [] => .ok ⟨[],rfl⟩
  | a::rest => do
    let cert ← inspectRow a
    let ⟨vs,h⟩ ← collect rest
    return ⟨⟨a,cert⟩::vs,by simp [h]⟩

structure Module (lib : Inventory files) (s : Requests lib) where
  rows : List (Verified lib)
  observed : rows.map Sigma.fst=s.answers
def certifyModule (lib : Inventory files) (s := Requests.standard lib) : Result (Module lib s) := do
  let ⟨rows,h⟩ ← collect s.answers
  return ⟨rows,h⟩
theorem Module.instances (m : Module lib s) : m.rows.map (·.1.1)=s.instances := by
  have map := congrArg (List.map Sigma.fst) m.observed
  simpa [Requests.answers,enumerated,Function.comp_def] using map
theorem Module.every (m : Module lib s) (d : Entry lib) : ∃ r∈m.rows,r.1.1.authored=d := by
  obtain ⟨q,in_,eq⟩ := s.covers d
  rw [←m.instances] at in_
  obtain ⟨row,h,rfl⟩ := List.mem_map.mp in_
  exact ⟨row,h,eq⟩

end ViveProofs.Libraries.Authored
