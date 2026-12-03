-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Support

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Refinement (Contracts)
open Reference Optimization.WordFacts.Physical
variable {q : CheckedProc} {p : Checked} {start : Slots}

structure Body (q : CheckedProc) (rules : Contracts) (plan : CallFrame.Plan) : Prop where
  origin : Nonempty (Identity (context q) plan)
  sources : Nonempty (Support q rules plan)
  claims : ∀ pc, Property q rules pc

private def validate (q : CheckedProc) (rules : Contracts) (plan : CallFrame.Plan) : Except String (PLift (Body q rules plan)) := do
  let origin ← inspect plan (context q)
  let source ← support q rules plan origin.path
  match ran : checkRefinements q rules true false with
  | .error err => throw err
  | .ok () => return ⟨⟨⟨origin⟩,⟨source⟩,fun _ => inspected ran⟩⟩

private def workers (rules : Contracts) (plan : CallFrame.Plan) (all : List CheckedProc) :
    Except String (PLift (∀ q ∈ all, Body q rules plan)) := do
  match all with
  | [] => return ⟨by simp⟩
  | q :: more =>
    let ok ← (validate q rules plan).mapError (q.decl.name ++ ": " ++ ·)
    let rest ← workers rules plan more
    return ⟨List.forall_mem_cons.mpr ⟨ok.down,rest.down⟩⟩

structure Program (p : Checked) (rules : Contracts) where
  plan : CallFrame.Plan
  valid : CallFrame.validates p plan
  ranges : Proper rules
  body : ∀ q ∈ p.procs, Body q rules plan

/-- Replay the package producer on the concrete call graph and trace
each SSA occurrence that attributes a range to an input or call. -/
def validateProgram (p : Checked) (rules : Contracts) : Except String (Program p rules) := do
  if well : proper rules then
    let plan := Vive.Compiler.Optimization.Flow.retention p
    let bs ← workers rules plan p.procs
    return ⟨plan,Vive.Compiler.Optimization.Flow.validated,proper_iff.mp well,bs.down⟩
  throw "a constructor tag or range endpoint exceeds a word"

theorem Program.frame (cert : Program p rules) (body : q ∈ p.procs) (path : Provider.History p policy supply q start pc s) :
    AtFrame (context q) pc s := by
  obtain ⟨seen⟩ := (cert.body _ body).origin
  exact seen.history cert.valid path (Admits.unrestricted rfl)

def Entered (rules : Contracts) (q : CheckedProc) (s : Slots) := Domain rules q.decl.name "entry" s
def Returns (rules : Contracts) (q : CheckedProc) (ok : Bool) := Domain rules q.decl.name (direction ok)

theorem named {q : CheckedProc} (found : p.procs.find? (·.decl.name == name) = some q) : q.decl.name = name := by
  simpa using List.find?_some found

theorem entry_words (q : CheckedProc) (s : Slots) : words (entrySlots q s) = words s := by
  funext i
  apply Option.ext
  intro w
  change words (entrySlots q s) i = some w ↔ words s i = some w
  simp only [gets,has_iff]
  by_cases ix : i < s.size
  · simp only [entrySlots,Array.getElem?_append_left ix]
  have outside := Nat.le_of_not_gt ix
  exact iff_of_false (entry_local_not_word q s i outside w) (by simp [Array.getElem?_eq_none outside])

theorem enters : Entered rules q (entrySlots q a) ↔ Entered rules q a := by simp only [Entered,Domain,entry_words]

/-- A foreign result must meet its offered contract when its caller
has supplied an input within the declared domain. -/
def Supply (rules : Contracts) : Provider.Supply :=
  fun d xs ok zs => Domain rules d.name "entry" xs → Domain rules d.name (direction ok) zs

def Provides (rules : Contracts) (grant : Provider.Supply) :=
  ∀ decl vals ok out, grant decl vals ok out → Supply rules decl vals ok out

variable (cert : Program p rules) (body : q ∈ p.procs) (path : Provider.History p policy grant q start pc s)
    (src : Sources q rules pc s)
include cert body path src

theorem Program.callee (site : q.code[pc]? = some (.step (.call name ts ids ws) y n))
    (prep : prepareCall s ids ws = .ok (some (xs,parents))) (found : p.procs.find? (·.decl.name == name) = some child) :
    Entered rules child (entrySlots child xs) := by
  unfold Entered
  rw [named found]
  exact borrowed cert.ranges ((cert.body q body).claims pc) (cert.frame body path) src path.toRaw site prep

theorem Program.finish (site : q.code[pc]? = some (.ret ok)) : Returns rules q ok s :=
  delivered cert.ranges ((cert.body q body).claims pc) (cert.frame body path) src path.toRaw site

end ViveProofs.Packages.Refinements
