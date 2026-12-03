-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Representation
import Vive.Compiler.Correspondence.Marked.Markers
import Vive.Compiler.Correspondence.Whole
import Vive.Core.Typing

/-! Read every retained authored value declaration of a selected graph.
Generated adapters and explicit Core operations provide their actual
transitions at the boundary. A failed catalog lookup is an error. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned
open Core Reference
open FrameOccupancy.Composition (Inputs)

def retained (catalog : Catalog) (named : Selection.Names) (name : String) : Result (Option Expression.Source) :=
  match Whole.read catalog named name with
  | .error why => .error why
  | .ok (some (.value c)) => .ok (if c.adapter?.isNone then some (Marked.selectProviders named c) else none)
  | .ok _ => .ok none

def program (catalog : Catalog) (named : Selection.Names) (records : List Record) : Program :=
  ⟨fun name => (retained catalog named name).toOption.join,records⟩

theorem program_authored (src : (program catalog named records).source name = some c) :
    ∃ body, Whole.read catalog named name = .ok (some (.value body)) ∧ body.adapter? = none ∧
      Marked.selectProviders named body = c := by
  simp only [program,retained] at src
  split at src <;> try contradiction
  rename_i body archived
  split at src <;> try contradiction
  rename_i ordinary
  exact ⟨body,archived,Option.isNone_iff_eq_none.mp ordinary,Option.some.inj src⟩

private def member (c : Expression.Source) (graph : Checked) (q : CheckedProc) : Result (Member c graph q) :=
  if ready : prepared q then
    if arity : incomingArity graph q then do
      return ⟨ready,arity,← Marked.Invocation.certify c q (some graph)⟩
    else .error "a caller has a different argument count"
  else .error "unsupported local storage, release or memory effect"

private def here (catalog : Catalog) (named : Selection.Names) (graph : Checked) (q : CheckedProc) :
    Result (PLift (∀ c, (program catalog named graph.records).source q.decl.name = some c → Nonempty (Member c graph q))) :=
  match eq : retained catalog named q.decl.name with
  | .error why => .error why
  | .ok none => .ok ⟨by simp [program,eq,Except.toOption]⟩
  | .ok (some c) => do
    let cert ← member c graph q
    return ⟨by
      intro d src
      change (retained catalog named q.decl.name).toOption.join = some d at src
      rw [eq] at src
      cases src
      exact ⟨cert⟩⟩

private def members (catalog : Catalog) (named : Selection.Names) (graph : Checked) : (qs : List CheckedProc) →
    Result (PLift (∀ q ∈ qs, ∀ c, (program catalog named graph.records).source q.decl.name = some c →
      Nonempty (Member c graph q)))
  | [] => .ok ⟨by simp⟩
  | q :: qs => do
    let h ← (here catalog named graph q).mapError (fun why => s!"{q.decl.name}: {why}")
    let t ← members catalog named graph qs
    return ⟨List.forall_mem_cons.mpr ⟨h.down,t.down⟩⟩

structure Certificate (catalog : Catalog) (graph : Checked) (named : Selection.Names) (root : String) where
  worker : CheckedProc
  selected : graph.findProc? root = some worker
  decl : Expression.Source
  authored : (program catalog named graph.records).source root = some decl
  checked : Family (program catalog named graph.records) graph
  available : Available graph
  notes : Typing.Notes
  typed : Typing.WellTyped graph root notes

def certifyProgram (catalog : Catalog) (graph : Checked) (named : Selection.Names) (root : String)
    (typed : Except Typing.Failure {n // Typing.WellTyped graph root n} := Typing.certify graph root) :
    Result (Certificate catalog graph named root) :=
  match selected : graph.findProc? root with
  | none => .error s!"missing selected worker '{root}'"
  | some q =>
    match src : (program catalog named graph.records).source root with
    | none => .error s!"missing retained declaration '{root}'"
    | some c =>
      if available : Available graph then do
        let shape ← typed.mapError (fun reason => reason.reason)
        let local_ ← members catalog named graph graph.procs
        let checked := Family.mk (prog := program catalog named graph.records) (p := graph) rfl
          (fun {q} found {c} h => local_.down q found c h)
        return ⟨q,selected,c,src,checked,available,shape.1,shape.2⟩
      else .error "requires concrete workers and formed layouts without pool finish"

theorem Certificate.backward (cert : Certificate catalog p named name)
    (inputs : Inputs p.records cert.worker.decl args) (provider : Provider.Supplies p oracle (Typed.Reply p.records))
    (run : Provider.Execution p policy oracle (Machine.frame cert.worker args) [] m h (.returned ok slots) n k) :
    Produces (program catalog named p.records) (External p policy oracle) name args m h ok slots n k :=
  cert.checked.backward (cert.available.inert cert.typed cert.selected inputs provider)
    (by simp [-Checked.findProc?_eq,Machine.findProc,cert.selected]) cert.authored inputs.arity run

end Vive.Compiler.Correspondence.Lexical.Owned

