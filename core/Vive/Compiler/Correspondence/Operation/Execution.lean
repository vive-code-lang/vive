-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Operation.Identity
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Verifier

/-!
# Executions of private lexical operations

The retained operation supplies the initial call, handlers and roles.
Each return exposes the whole role frame in declaration order. On
an indexed exchange the input buffer and word determine the reply
before the continuation resumes. Calls to other retained private
operations recurse in the same interpretation.
-/
namespace Vive.Compiler.Correspondence.Operation.Execution
open Core Reference Lexical.Owned
open FrameOccupancy.Composition (Inputs)

def signature (s : Surface.Operations.Signature) : Exact.Signature :=
  { first := 0, grants := [], width := s.roles.size
    input := fun i => s.roles[i]?.any (·.entry)
    output := fun bit i => s.roles[i]?.any fun role => if bit then role.ok else role.err }

private def get (catalog : Catalog) (ns : Selection.Names) (name : String) : Result (Option Client) :=
  match Whole.read catalog ns name with
  | .error e => .error e
  | .ok (some (.framed s)) => .ok (s.operation?.map (client · s.resolve ns))
  | _ => .ok none

private def protocol (c : Client) (g : Checked) : Marked.Protocol :=
  match Operation.read c g with
  | .ok plan => plan.protocol
  | .error why => .unsupported why

private def operations (catalog : Catalog) (ns : Selection.Names) (g : Checked) (name : String) :=
  match get catalog ns name with
  | .error why => some (Marked.Protocol.unsupported why)
  | .ok op => op.map (protocol · g)

def program (catalog : Catalog) (ns : Selection.Names) (g : Checked) : Exact.Program :=
  let base := Exact.declared ⟨fun _ => none,g.records⟩ (Exact.declarations g)
  {base with operations := operations catalog ns g
             contracts := fun name => match get catalog ns name with
               | .ok (some c) => signature c.frame
               | _ => base.contracts name}

variable {catalog : Catalog} {ns : Selection.Names} {g : Checked} {q : CheckedProc}

theorem original (s : Stored catalog ns g q) : (program catalog ns g).operations q.decl.name = some s.meaning.plan.protocol := by
  simp [program,operations,get,s.archived,s.original,protocol,s.meaning.parsed]

theorem roleSlots (s : Stored catalog ns g q) (values : Slots) :
    (program catalog ns g).publicSlots q.decl.name values = (Array.range s.origin.frame.roles.size).map fun i => values[i]! := by
  simp [Exact.Program.publicSlots,program,get,s.archived,s.original,signature,client,Exact.Signature.projection,Exact.Projection.project]

structure Certificate (catalog : Catalog) (ns : Selection.Names) (g : Checked) (q : CheckedProc) where
  stored : Stored catalog ns g q
  selected : g.findProc? q.decl.name = some q
  available : Available g
  notes : Typing.Notes
  typed : Typing.WellTyped g q.decl.name notes
  family : Exact.Family (program catalog ns g) g

theorem named (found : g.findProc? root = some q) : g.findProc? q.decl.name = some q := by
  rw [Checked.findProc?_eq] at found ⊢
  have same := List.find?_some found
  rw [beq_iff_eq.mp same]
  exact found

def upgrade (s : Stored catalog ns g q) (found : g.findProc? root = some q) : Result (Certificate catalog ns g q) :=
  if ready : Available g then do
    let typed ← (Typing.certify g q.decl.name).mapError (·.reason)
    let family ← Exact.verify (program catalog ns g) g
    return ⟨s,named found,ready,typed.1,typed.2,family.down⟩
  else .error "requires concrete workers and formed layouts without pool finish"

def select (catalog : Catalog) (ns : Selection.Names) (g : Checked) (root : String) :
    Result (Σ q, Certificate catalog ns g q) :=
  match hit : g.findProc? root with
  | none => .error "missing selected worker"
  | some q => do
    let some s ← Operation.stored catalog ns g q | throw "requires a private operation"
    return ⟨q,←upgrade s hit⟩

def Produces (catalog : Catalog) (ns : Selection.Names) (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :=
  let source := program catalog ns g
  Exact.Produces source (Exact.replies source.contracts (External g policy oracle))

theorem Certificate.emits_iff (c : Certificate catalog ns g q) (inputs : Inputs g.records q.decl args)
    (supplied : Provider.Supplies g oracle (Typed.Reply g.records)) :
    Produces catalog ns g policy oracle q.decl.name args m h ok result n k ↔
      ∃ raw, Provider.Execution g policy oracle (Machine.frame q args) [] m h (.returned ok raw) n k ∧
        (Array.range c.stored.origin.frame.roles.size).map (fun i => raw[i]!) = result := by
  let ctx : Exact.Session g _ := ⟨policy,oracle,q.decl.name,c.notes,q,c.selected,c.available,c.typed,args,inputs,supplied,m,h⟩
  have own : ((program catalog ns g).definition q.decl.name).isSome := by
    unfold Exact.Program.definition
    rw [original c.stored]
    rfl
  have result := c.family.definition_iff ctx own (bit := ok) (slots := result) (n := n) (k := k)
  simpa only [Exact.Emits,ctx,roleSlots c.stored,Produces,Exact.Program.environment] using result

theorem Certificate.retains (c : Certificate catalog ns g q) (tracks : c.stored.meaning.retains)
    (inputs : Inputs g.records q.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records))
    (live : args[rootPosition c.stored.origin.frame]! = some v)
    (run : Produces catalog ns g policy oracle q.decl.name args m h ok result n k) :
    result[rootPosition c.stored.origin.frame]! = some v := by
  obtain ⟨raw,seen,rfl⟩ := (c.emits_iff inputs supplied).mp run
  let frame := c.stored.origin.frame
  have count : args.size = frame.roles.size := inputs.arity.trans c.stored.meaning.presented.2.1
  have inside : rootPosition frame < frame.roles.size := by
    rw [←count]
    by_cases h : rootPosition frame < args.size
    · exact h
    · rw [getElem!_neg args _ h] at live
      contradiction
  have result : raw[rootPosition frame]! = some v := c.stored.meaning.originalRoot tracks inputs.arity live seen
  rw [getElem!_pos _ _ (by simpa [frame] using inside),Array.getElem_map,Array.getElem_range]
  exact result

end Vive.Compiler.Correspondence.Operation.Execution
