-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Groups.Coverage

namespace ViveProofs.Scheduling.Admission.Groups
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (Denials resolveFiles resolveText)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals)
open Vive.Surface.Concurrency (checkedStatements scopes scope)

variable {α : Type} [Origin α] {src : Result α}

/-- Read all launch binders in the nominated lexical procedures.
    A branch or a helper can contribute a separate group. -/
def listed (src : α) (parents : List String) : Result Denials := do
  let mut out := #[]
  for n in parents do
    let row ← Origin.parent src n
    let some body := checkedStatements row | continue
    for (group,stmts) in body.flatMap scopes do
      let plan ← scope row.path group stmts
      for job in plan.children do out := out.push (Origin.scopeKey src n group,job.name.text)
  return out.toList

variable (c : Translation src compiled root target nominal selection)

private abbrev parentsOf := Origin.parents c.front c.lexical.members

abbrev Case (jobs : Jobs) := Instance c (keys jobs) (mask jobs)

private def assign (ks : Denials) : Result Jobs := do
  let mut places := locations c.graph
  let mut rows := #[]
  for key in ks do
    let point? := places.find? fun pt => (Admission.certify c [key] [Gate.here pt.1 pt.2]).isOk
    let some pt := point? | throw s!"no dispatch site matches '{key.1}.{key.2}'"
    rows := rows.push (key,pt)
    places := places.erase pt
  return rows.toList

private def variants : (options : List Jobs) → Result (∀ js ∈ options, Case c js)
  | [] => .ok (fun _ mem => (List.not_mem_nil mem).elim)
  | jobs::rest => do
    let h ← Admission.certify c (keys jobs) (mask jobs)
    let more ← variants rest
    return fun which hit => if eq : which = jobs then eq.symm ▸ h else more which ((List.mem_cons.mp hit).resolve_left eq)

/-- Each subset of the author’s launch binders has a checked
    replay in the selected graph. The history theorem covers all
    varying host decisions, including within branch alternatives. -/
structure Catalog (src : Result α) (compiled : Result Checked) (root target : String) (nominal := false) (selection : Selector := Checked.prepareRoots) where
  original : Translation src compiled root target nominal selection
  jobs : Jobs
  parsed : listed original.front (parentsOf original) = .ok (keys jobs)
  locations : covers jobs original.graph
  histories : Stable original.graph original.lexical.entry.proc
  cases : ∀ js ∈ subsets jobs, Case original js

def check : Result (Catalog src compiled root target nominal selection) :=
  match known : listed c.front (parentsOf c) with
  | .error why => .error why
  | .ok ks => do
    let allSites ← coverage c.graph
    let table ← assign c ks
    if h : ks = keys table ∧ covers table c.graph then
      let all ← variants c (subsets table)
      return ⟨c,table,known.trans (congrArg Except.ok h.1),h.2,allSites.stable c.lexical.selected,all⟩
    throw "the selected gate positions differ from the declared launch observations"

def certifyText (text : String) (root : String) (target := root) (nominal := false) :=
  translate (resolveText text) (Vive.Compiler.fromSource text) root target nominal >>= check

def certifyFiles (files : Vive.Source.Files) (root : String) (target := root) (nominal := false) :=
  translate (resolveFiles files) (Vive.Compiler.fromFiles files) root target nominal >>= check

namespace Catalog
variable (cert : Catalog src compiled root target nominal selection)

abbrev parents := parentsOf cert.original

abbrev worker := cert.original.lexical.entry.proc

def assumptions (args : Actuals) (mem : Memory) := ∀ j (h : j ∈ subsets cert.jobs), (cert.cases j h).assumptions args mem

def unrestricted := (subsets cert.jobs).attach.all (fun j => (cert.cases j.val j.property).unrestricted)

theorem valid (d : Lexical.Domains nominal cert.original.lexical.entry.defn.decl xs) (ok : cert.unrestricted) :
    cert.assumptions xs mem := by
  intro j h
  let sc := cert.cases j h
  have same : sc.lexical.entry.defn = cert.original.lexical.entry.defn :=
    Option.some.inj (sc.lexical.entry.body.symm.trans cert.original.lexical.entry.body)
  exact Lexical.requirements.mpr ⟨same.symm ▸ d,sc.any_memory (List.all_eq_true.mp ok ⟨j,h⟩ (by simp))⟩

end Catalog

end ViveProofs.Scheduling.Admission.Groups
