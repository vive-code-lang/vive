-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Routing
import Vive.Core.Native.ScalarC.Workers

namespace Vive.Core.Native.ObjectC.Group
open C.Objects.Group (Statement)
variable {p : Checked} {u : C.TranslationUnit}

inductive Rule (all : List (Member p u)) (f : Member p u) (pc : Nat) : Instr → Statement → Prop where
  | atom (ok : Machine.Rule f.proc pc (f.scope (alignments all)) i b) : Rule all f pc i (.atom b)
  | call {site : C.Scalar.Invocation} (g : Member p u) (known : g ∈ all) (pass : Edge f g (alignments all) site args y n) :
      Rule all f pc (.step (.call g.key.1 [] args []) y n) (.call site)

private def certify (all : List (Member p u)) (f : Member p u) (analysis : Machine.Analysis f.proc)
    (pc : Nat) (ins : Instr) (body : Statement) : Result (PLift (Rule all f pc ins body)) :=
  match body,ins with
  | .atom b,i =>
    match Machine.rule analysis pc (f.scope (alignments all)) i b with
    | some ok => .ok ⟨.atom ok.down⟩
    | none => .error "C instruction differs from the source"
  | .call site,.step (.call name [] args []) y n =>
    match found : all.find? (·.key == (name,site.symbol)) with
    | none => .error s!"missing callee {site.symbol}"
    | some g => do
      let pass ← edge f g (alignments all) site args y n
      have eq : g.key = (name,site.symbol) := by simpa using List.find?_some found
      have id : g.key.1 = name := congrArg Prod.fst eq
      return ⟨id ▸ Rule.call g (List.mem_of_find?_eq_some found) pass⟩
  | _,_ => .error "different call site"

def Site (all : List (Member p u)) (f : Member p u) (pc : Nat) :=
  ∃ ins stmt, f.proc.code[pc]? = some ins ∧ C.Objects.Group.lookup f.worker (C.label pc) = some stmt ∧
    Rule all f pc ins stmt

private def check (all : List (Member p u)) (f : Member p u) (analysis : Machine.Analysis f.proc)
    (pc : Nat) : Result (PLift (Site all f pc)) :=
  match a : f.proc.code[pc]?, b : C.Objects.Group.lookup f.worker (C.label pc) with
  | some i,some stmt => do
    let rule ← (certify all f analysis pc i stmt).mapError (fun e => s!"{f.key.1}:{pc}: {e}")
    return ⟨⟨i,stmt,a,b,rule.down⟩⟩
  | _,_ => .error s!"{f.key.1}:{pc}: unrecognized or missing block"

/-- The named definitions reached by following the actual invocation
    symbols through the complete translation unit. -/
structure Image (p : Checked) (root symbol : String) (u : C.TranslationUnit) where
  all : List (Member p u)
  top : Member p u
  first : top ∈ all
  key : top.key = (root,symbol)
  checked : ∀ f ∈ all, ∀ pc ∈ List.range f.proc.code.size, Site all f pc

def inspect (p : Checked) (root symbol : String) (u : C.TranslationUnit) : Result (Image p root symbol u) := do
  let all ← members p u (root,symbol)
  match first : all.find? (·.key == (root,symbol)) with
  | none => throw "missing root worker"
  | some f =>
    let valid ← ScalarC.Workers.each (fun g =>
      ScalarC.Workers.each (check all g {}) (List.range g.proc.code.size)) all
    return ⟨all,f,List.mem_of_find?_eq_some first,by simpa using List.find?_some first,valid.down⟩

variable (im : Image p root sym u)
abbrev Image.proc := im.top.proc
abbrev Image.worker := im.top.worker
abbrev Image.context (f : Member p u) := f.scope (alignments im.all)
abbrev Image.scope := im.context im.top

theorem Image.named : p.findProc? root = some im.proc := by simpa [im.key] using im.top.found
theorem Image.parsed : C.Objects.Machine.parse u sym = some im.worker := by simpa [im.key] using im.top.parsed

theorem Image.site {pc : Nat} (member : f ∈ im.all) (site : f.proc.code[pc]? = some ins) :
    ∃ b, C.Objects.Group.lookup f.worker (C.label pc) = some b ∧ Rule im.all f pc ins b := by
  obtain ⟨_,b,read,where_,rule⟩ := im.checked f member pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp site).1)
  cases Option.some.inj (site.symm.trans read)
  exact ⟨b,where_,rule⟩

end Vive.Core.Native.ObjectC.Group
