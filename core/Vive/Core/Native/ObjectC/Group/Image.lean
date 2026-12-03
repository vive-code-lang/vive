-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Routing
import Vive.Core.IR.RecordForms.Check
import Vive.Core.Reference.Typing.Preservation
import Vive.Core.Native.ObjectC.Locals.Rule
import Vive.Core.Native.ScalarC.Workers

namespace Vive.Core.Native.ObjectC.Group
open C.Objects.Group (Statement)
variable {p : Checked} {u : C.TranslationUnit}

def free (w : C.Objects.Machine.Code) : Instr → Prop
  | .jump pc => needs w pc = none
  | .step _ y n => needs w y = none ∧ needs w n = none
  | _ => True
instance : Decidable (free w i) := by unfold free; split <;> infer_instance

/-- A use of a local reference obtains its backing witness from
    the preceding block. This profile covers immediately consumed
    reference chains, including chained field and cell borrows. -/
def supplies (w : C.Objects.Machine.Code) (b : C.Objects.Locals.Block) (y n : Nat) :=
  ∀ ok : Bool, needs w (if ok then y else n) = none ∨ needs w (if ok then y else n) = b.gives ok

instance : Decidable (supplies w b y n) := by unfold supplies; infer_instance

inductive Rule (all : List (Member p u)) (f : Member p u) (pc : Nat) : Instr → Statement → Prop where
  | access (ok : Locals.Rule (f.scope (alignments all)) op (C.label y) (C.label n) b)
      (next : supplies f.worker b y n) : Rule all f pc (.step op y n) (.local_ b)
  | atom (next : free f.worker i) (ok : Machine.Rule f.proc pc (f.scope (alignments all)) i b) : Rule all f pc i (.atom b)
  | call {site : C.Scalar.Invocation} (g : Member p u) (known : g ∈ all) (pass : Edge f g (alignments all) site args y n) :
      Rule all f pc (.step (.call g.key.1 [] args []) y n) (.call site)

private def certify (all : List (Member p u)) (f : Member p u) (analysis : Machine.Analysis f.proc)
    (pc : Nat) (ins : Instr) (body : Statement) : Result (PLift (Rule all f pc ins body)) :=
  match body,ins with
  | .local_ b,.step op y n =>
    if next : supplies f.worker b y n then
      match Locals.inspect (f.scope (alignments all)) (C.label y) (C.label n) op b with
      | some ok => .ok ⟨.access ok.down next⟩
      | none => .error "C aggregate access differs from the source"
    else .error "missing local pointer provenance"
  | .atom b,i =>
    if next : free f.worker i then
      match Machine.rule analysis pc (f.scope (alignments all)) i b with
      | some ok => .ok ⟨.atom next ok.down⟩
      | none => .error "C instruction differs from the source"
    else .error "missing local pointer provenance"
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

def represented (rs : List Record) := RecordForms rs ∧ Reference.Typed.WordTags rs
instance : Decidable (represented rs) := by unfold represented RecordForms Reference.Typed.WordTags; infer_instance

/-- The named definitions reached by following the actual invocation
    symbols through the complete translation unit. -/
structure Image (p : Checked) (root symbol : String) (u : C.TranslationUnit) where
  records : represented p.records
  all : List (Member p u)
  top : Member p u
  first : top ∈ all
  key : top.key = (root,symbol)
  checked : ∀ f ∈ all, ∀ pc ∈ List.range f.proc.code.size, Site all f pc

def inspect (p : Checked) (root symbol : String) (u : C.TranslationUnit) : Result (Image p root symbol u) := do
  let ⟨forms⟩ ← if h : represented p.records then pure (PLift.up h) else throw "invalid record declaration"
  let all ← members p u (root,symbol)
  match first : all.find? (·.key == (root,symbol)) with
  | none => throw "missing root worker"
  | some f =>
    let valid ← ScalarC.Workers.each (fun g =>
      ScalarC.Workers.each (check all g {}) (List.range g.proc.code.size)) all
    return ⟨forms,all,f,List.mem_of_find?_eq_some first,by simpa using List.find?_some first,valid.down⟩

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
