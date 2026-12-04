-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Interpretation
import Vive.Compiler.Correspondence.Link.Instances.Provider

/-! An independently resolved request and its concrete worker.
    Use the same certificate for a forwarding client and for a
    procedure inside an actual consuming program. -/
namespace Vive.Compiler.Correspondence.Selection.Instance
open Core

abbrev Meaning (input graph : Checked) (names : Names) (root : String) :=
  Interpretation (standalone input) input graph names root

structure Certificate (input graph : Checked) (names : Names) (request : ProcInstance) (proc : CheckedProc) where
  choice : ProcInstance
  selected : instanceOf names proc.decl.name = some choice
  assigned : target (standalone input) input names request = some proc.decl.name
  found : graph.findProc? proc.decl.name = some proc
  model : Meaning input graph names proc.decl.name

variable {input graph : Checked} {names : Names} {request : ProcInstance} {proc : CheckedProc}

def certify (request : ProcInstance) (found : graph.findProc? proc.decl.name = some proc)
    (model : Meaning input graph names proc.decl.name) : Result (Certificate input graph names request proc) :=
  if hit : target (standalone input) input names request = some proc.decl.name then
    match h : instanceOf names proc.decl.name with
    | some i => .ok ⟨i,h,hit,found,model⟩
    | none => .error s!"{proc.decl.name}: no library instance"
  else .error s!"{request.spelling}: independently selected binding differs from '{proc.decl.name}'"

/-- Start at another installed worker inside one shared interpretation.
The closed alignment relations apply at that worker in both directions. -/
def reenter (model : Interpretation src input graph names root)
    (h : n ∈ model.forward.names ∧ n ∈ model.backward.names) : Interpretation src input graph names n :=
  { model with
    forward := ⟨_,h.1,model.forward.lookup⟩,
    backward := ⟨_,h.2,model.backward.lookup⟩ }

def Meaning.atWorker (model : Meaning input graph names root) (n : String) : Result (Meaning input graph names n) :=
  if h : n ∈ model.forward.names ∧ n ∈ model.backward.names then .ok (reenter model h)
  else .error s!"{n}: missing interpreted worker"

theorem Certificate.resolves (c : Certificate input graph names request proc) :
    choose input.methods request = some c.choice ∧ input.selectMethod request = .ok c.choice ∧
      symbolOf names c.choice = some proc.decl.name := by
  obtain ⟨_,binding,selected,symbol,choice⟩ := target_selected c.assigned
  cases Option.some.inj (choice.symm.trans c.selected)
  exact ⟨binding,selected,symbol⟩

/-- The chosen source is a worker of the independently admitted library.
Its instantiated instructions have the same finite responses as the
worker found through the production selector, for every provider. -/
theorem Certificate.implementation (c : Certificate input graph names request proc) :
    ∃ raw inst, input.findProc? c.choice.name = some raw ∧
      Original c.model.context c.choice (Package.Body.pack raw) inst ∧
      c.model.meaning.findProc? proc.decl.name = some inst ∧
      Alignment.Body c.model.meaning graph c.model.forward.names inst proc := by
  obtain ⟨body,inst,entry,original,found,at_,same⟩ := c.model.definition c.model.forward.rootMem c.selected
  cases Option.some.inj (at_.symm.trans c.found)
  have get : (standalone input).read c.choice.name = some body := original.read
  unfold Inputs.read standalone at get
  cases raw : input.findProc? c.choice.name with
  | none => simp only [raw,Option.map_none] at get; contradiction
  | some p =>
    simp only [raw,Option.map_some] at get
    cases get
    exact ⟨p,inst,rfl,original,found,same⟩

theorem Certificate.response_iff (c : Certificate input graph names request proc) (inst : c.model.meaning.findProc? proc.decl.name = some a) :
    Response c.model.meaning a policy oracle args mem start out final host ↔
      Response graph proc policy oracle args mem start out final host :=
  c.model.response_iff inst c.found

/-- A source worker whose instructions already have their concrete
operational meaning can run directly in the named graph. Compare with
the final worker or with its independently instantiated body. -/
inductive Named (c : Certificate input graph names request proc) where
  | direct (link : Link.Instances.Certificate input graph (c.choice.name,proc.decl.name))
  | aligned (link : Link.Instances.Certificate input c.model.meaning (c.choice.name,proc.decl.name))

def Certificate.named (c : Certificate input graph names request proc) : Result (Named c) := do
  let key := (c.choice.name,proc.decl.name)
  match Link.Instances.certify input graph key with
  | .ok link => return .direct link
  | .error _ => return .aligned (← Link.Instances.certify input c.model.meaning key)

theorem Named.response_iff {c : Certificate input graph names request proc} (check : Named c) (src : input.findProc? c.choice.name = some raw) :
    Response input raw policy oracle args mem start out final host ↔
      Response graph proc policy oracle args mem start out final host := by
  cases check with
  | direct link => simp only [Response,link.invocation_iff src c.found]
  | aligned link =>
    obtain ⟨_,_,_,_,at_,_⟩ := c.implementation
    rw [←c.response_iff at_]
    simp only [Response,link.invocation_iff src at_]

end Vive.Compiler.Correspondence.Selection.Instance
