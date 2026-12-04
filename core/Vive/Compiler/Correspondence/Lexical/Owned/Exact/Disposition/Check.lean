-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition.Stop
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition.Cells
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition.Vacant
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition.Fault

/-!
# Validating the ordered reservations of a lexical caller

For each potential fault the checker compares the source's
reservation operands with the retained positions of the
physical frame. The cut worker exposes those positions at the
request. The verified analysis uses the public values of all
earlier replies.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition

open Core Reference Marked
open Paths (Focus Location Event Active)
open Interruption (Pending Origin Stack)
variable {g : Checked} {ctx : Session g σ} {p : Program}


variable {q : CheckedProc} {policy : RunPolicy} {oracle : Provider.Oracle σ}

def atSite (g : Checked) (notes : Typing.Notes) (q : CheckedProc) (key : String) (count : Nat) (pc : Nat) : Instr → Bool
  | .step (.call name _ args _) .. => name == key && (cells g notes q pc args).length == count
  | _ => false

def Seen (p : Program) (g : Checked) (notes : Typing.Notes) (q : CheckedProc) (key : String) (indices : List Nat) :=
  ∀ {σ} {oracle : Provider.Oracle σ} {policy xs m h pc s n k prior ins},
    xs.size = q.decl.args.length → Segment g policy oracle q xs m h pc s n k prior →
    q.code[pc]? = some ins → atSite g notes q key indices.length pc ins →
    collect p q.decl.name ⟨xs,p.history prior⟩ (.procedure key) = some (slots indices s)

private theorem found {indices : List Nat} (c : Cut (atSite g notes q key indices.length) q) (body : survey p q.decl.name = some plan)
    (ok : Validation c.worker (watch (.procedure key) indices (responses p.contracts) q.decl.args.length [] plan) (some g)) :
    Seen p g notes q key indices := by
  intro σ oracle policy xs m h pc s n k prior ins width seg fetch hit
  have stopped := c.inspect seg fetch hit
  have same : entrySlots q xs = entrySlots c.worker xs := by simp [entrySlots,c.decl]
  rw [same] at stopped
  have view := ok.allows (by rw [c.decl]; exact width) stopped (.inr rfl)
  have snapshot_ := observed (past := []) view
  simp only [collect,body,Option.some_bind]
  simpa [initial,←width,entry_project,Program.history] using snapshot_

def probe (p : Program) (g : Checked) (notes : Typing.Notes) (q : CheckedProc) (key : String) (indices : List Nat) :
    Result (PLift (Seen p g notes q key indices)) := do
  match body : survey p q.decl.name with
  | none => throw "missing lexical disposition"
  | some plan =>
    let c ← cut (atSite g notes q key indices.length) q
    let observe := watch (.procedure key) indices (responses p.contracts) q.decl.args.length [] plan
    let ⟨ok⟩ ← Marked.validate c.worker observe (some g)
    return ⟨found c body ok⟩

def checkSite (p : Program) (g : Checked) (notes : Typing.Notes) (names : Typing.Faults.Set) (q : CheckedProc)
    (pc : Nat) : Instr → Bool
  | .step (.call child _ args _) .. =>
    if names.contains child then
      let kept := cells g notes q pc args
      (probe p g notes q child kept).isOk || (kept.isEmpty && vacant p q.decl.name (.procedure child))
    else true
  | _ => true

def Valid (p : Program) (g : Checked) (notes : Typing.Notes) :=
  let names := Typing.Faults.potential g
  ∀ q ∈ g.procs, (p.definition q.decl.name).isSome →
    q.code.toList.zipIdx.all (fun (ins,pc) => checkSite p g notes names q pc ins) = true

instance : Decidable (Valid p g notes) := by unfold Valid; infer_instance

theorem Valid.conforms (ok : Valid p g ctx.notes) : Conforms p ctx (lexical p) := by
  intro a key ts sent ws y z xs parents live fetch prep potential m
  obtain ⟨member⟩ := live.checked
  have hit := member.lookup
  rw [Checked.findProc?_eq] at hit
  have caller : a.proc.decl.name = a.name := by simpa using List.find?_some hit
  have src : (p.definition a.proc.decl.name).isSome := by
    rw [caller]
    cases h : p.definition a.name
    · have found := member.authored
      simp [Program.plan,Program.scripts,h] at found
    · rfl
  have sites := ok a.proc (List.mem_of_find?_eq_some hit) src
  have at_ : (.step (.call key ts sent ws) y z,a.pc) ∈ a.proc.code.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using fetch)
  have site := List.all_eq_true.mp sites _ at_
  rw [Std.HashSet.mem_iff_contains] at potential
  let positions := cells g ctx.notes a.proc a.pc sent
  have checked : (probe p g ctx.notes a.proc key positions).isOk ∨
      positions = [] ∧ vacant p a.name (.procedure key) := by simpa [checkSite,potential,caller] using site
  rcases checked with response | checked
  case inr =>
    obtain ⟨none,empty⟩ := checked
    rw [remaining live sent m, show cells g ctx.notes a.proc a.pc sent = [] from none]
    simp [Order.current,Location.expose,unheld empty]
  cases picked : probe p g ctx.notes a.proc key positions with
  | error why => rw [picked] at response; contradiction
  | ok cert =>
    obtain ⟨_,_,seg⟩ := live.running.segment
    have values := cert.down live.running.arity seg fetch (by simp [atSite,positions])
    rw [caller] at values
    rw [remaining live sent m]
    simp [Order.current,Location.expose,lexical,values,slots,positions,Function.comp_def]

theorem certified (family : Family p g) (ctx : Session g σ) (own : (p.definition ctx.root).isSome)
    (ok : Valid p g ctx.notes) :
    Fault p (p.environment ctx) (Failed g ctx.policy ctx.oracle) (lexical p) ctx.root ctx.args ctx.mem ctx.host msg final k ↔
      Provider.Execution g ctx.policy ctx.oracle (Machine.frame ctx.proc ctx.args) [] ctx.mem ctx.host (.fault msg) final k :=
  fault_iff family ctx own _ ok.conforms

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition
