-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Forward
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Sequence
import Vive.Compiler.Correspondence.Lexical.Owned.Reader

/-! Check public headers and lexical continuation protocols for all
retained declarations in a selected family. Reuse the graph typing,
operand representation and catalog checks of the initial reader. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference
open FrameOccupancy.Composition (Inputs)
variable {g : Checked} {prog : Program}

private def validateScripts (p : Program) (name : String) (g : Checked) (q : CheckedProc) (s : Scripts) :
    Result (PLift (Marked.Validation q (completeRoles p.contracts (p.contracts name) [] (s.protocol (p.contracts name))) (some g))) :=
  match s with
  | .body plan => Marked.validate q (completeRoles p.contracts (p.contracts name) [] plan) (some g)
  | .series target parts => Joins.validate (some g) q p.contracts (p.contracts name) target parts

private def member (p : Program) (g : Checked) (name : String) (q : CheckedProc) (sel : g.findProc? name = some q) :
    Result (Member p g name q) :=
  if local_ : q.decl.nativeLeaf.isSome = false then
    if exec : q.code.all (enabled g q) then
      match authored : p.scripts name with
      | none => .error "missing the lexical source protocol"
      | some scripts => do
        let finish ← progress g q
        let ok ← validateScripts p name g q scripts
        let body := scripts.protocol (p.contracts name)
        return ⟨sel,local_,body,by simp [Program.plan,authored,body],ok.down,exec,finish.down⟩
    else .error "unsupported operation in a lexical continuation"
  else .error "missing local implementation"

private def CheckedName (p : Program) (g : Checked) (name : String) :=
  ∀ q, g.findProc? name = some q → (used p g name → Compatible (p.contracts name) q.decl) ∧
    ((p.definition name).isSome → Nonempty (Member p g name q))

private def cover (p : Program) (g : Checked) (name : String) (q : CheckedProc) (selected : g.findProc? name = some q) :
    Result (PLift ((p.definition name).isSome → Nonempty (Member p g name q))) :=
  if yes : (p.definition name).isSome then do
    let checked ← member p g name q selected
    return ⟨fun _ => ⟨checked⟩⟩
  else .ok ⟨fun h => (yes h).elim⟩

private def check (p : Program) (g : Checked) (name : String) : Result (PLift (CheckedName p g name)) :=
  match selected : g.findProc? name with
  | none => .error "missing selected worker"
  | some q =>
    if shape : Compatible (p.contracts name) q.decl ∨ ¬used p g name then do
      let local_ ← cover p g name q selected
      return ⟨by
        intro t lookup
        cases Option.some.inj (lookup.symm.trans selected)
        exact ⟨fun h => shape.resolve_right (fun no => no h),local_.down⟩⟩
    else .error "public worker roles differ from the source"

private def family (p : Program) (g : Checked) : (qs : List CheckedProc) → Result (PLift (∀ q ∈ qs, CheckedName p g q.decl.name))
  | [] => .ok ⟨by simp⟩
  | q :: rest => do
    let first ← (check p g q.decl.name).mapError fun why => s!"{q.decl.name}: {why}"
    let later ← family p g rest
    return ⟨List.forall_mem_cons.mpr ⟨first.down,later.down⟩⟩

def verify (p : Program) (g : Checked) : Result (PLift (Family p g)) := do
  let all ← family p g g.procs
  have checked : ∀ {name q}, g.findProc? name = some q → CheckedName p g name := by
    intro name q found
    rw [Checked.findProc?_eq] at found
    have named := List.find?_some found
    rw [←beq_iff_eq.mp named]
    exact all.down _ (List.mem_of_find?_eq_some found)
  return ⟨⟨fun hit => (checked hit _ hit).1,fun hit => (checked hit _ hit).2⟩⟩

def program (catalog : Catalog) (named : Selection.Names) (g : Checked) :=
  declared (Owned.program catalog named g.records) (declarations g)

structure Certificate (catalog : Catalog) (g : Checked) (named : Selection.Names) (root : String) where
  original : Owned.Certificate catalog g named root
  sig : Signature
  layout : signature original.decl = .ok sig
  family : Family (program catalog named g) g

def upgrade (c : Owned.Certificate catalog g named root) : Result (Certificate catalog g named root) :=
  match layout : signature c.decl with
  | .error why => .error why
  | .ok sig => do
    let result ← verify (program catalog named g) g
    return ⟨c,sig,layout,result.down⟩

def certifyProgram (catalog : Catalog) (g : Checked) (named : Selection.Names) (root : String) : Result (Certificate catalog g named root) := do
  upgrade (← Owned.certifyProgram catalog g named root)

def Emits (prog : Program) (name : String) (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (q : CheckedProc)
    (args : Slots) (m : Memory) (h : σ) (ok : Bool) (out : Slots) (n : Memory) (k : σ) :=
  ∃ raw, Provider.Execution g policy oracle (Machine.frame q args) [] m h (.returned ok raw) n k ∧ prog.publicSlots name raw = out

theorem Family.definition_iff (f : Family prog g) (ctx : Session g σ) (own : (prog.definition ctx.root).isSome) :
    Produces prog (prog.environment ctx) ctx.root ctx.args ctx.mem ctx.host bit slots n k ↔
      Emits prog ctx.root g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host bit slots n k := by
  obtain ⟨member⟩ := f.covered ctx.selected own
  constructor
  · intro run
    obtain ⟨_,_,seen,done⟩ := f.forwardAt run member (Running.root ctx) rfl
    exact ⟨_,seen.execution,done⟩
  · rintro ⟨raw,seen,rfl⟩
    obtain ⟨_,body⟩ := Marked.History.ofExecution seen
    exact f.backwardAt body rfl member (Running.root ctx)

theorem Family.emits_iff (f : Family prog g) (ctx : Session g σ) (own : (prog.source ctx.root).isSome) :
    Produces prog (prog.environment ctx) ctx.root ctx.args ctx.mem ctx.host bit slots n k ↔
      Emits prog ctx.root g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host bit slots n k := by
  exact f.definition_iff ctx (prog.value own)

namespace Certificate
variable (cert : Certificate catalog g named root)

def source (_cert : Certificate catalog g named root) := program catalog named g
def worker := cert.original.worker

theorem projection :
    ∃ f n, Marked.Body.interface cert.original.decl = .ok f ∧
      Marked.Body.arity cert.original.decl.types cert.original.decl.fn.result = .ok n ∧
      (cert.source.contracts root).projection = ⟨f.ports.tag,f.ports.tag+n,loanSlots cert.original.decl f⟩ := by
  obtain ⟨f,n,frame,width,visible⟩ := result_layout cert.layout
  refine ⟨f,n,frame,width,?_⟩
  have eq : cert.source.contracts root = cert.sig := authored cert.original.authored cert.layout
  rw [eq,visible]

theorem emits_iff (inputs : Inputs g.records cert.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records)) :
    Produces cert.source (replies cert.source.contracts (External g policy oracle)) root args m h ok result n k ↔
      Emits cert.source root g policy oracle cert.worker args m h ok result n k := by
  let c := cert.original
  let ctx : Session g _ := ⟨policy,oracle,root,c.notes,c.worker,c.selected,c.available,c.typed,args,inputs,supplied,m,h⟩
  have own : (cert.source.source root).isSome := by
    change ((Owned.program catalog named g.records).source root).isSome
    rw [c.authored]
    rfl
  exact cert.family.emits_iff ctx own

end Certificate
end Vive.Compiler.Correspondence.Lexical.Owned.Exact
