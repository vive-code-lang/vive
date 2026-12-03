-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Literals

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open ViveProofs.Scheduling.Admission (Origin)
open Vive.Compiler.Correspondence.Lexical

/-- Lane names in the public word-leaves calling convention. -/
def names (width : Nat) : List String := (List.range width).map fun n => "v" ++ toString n

private def field (d : Proc) (s : Slot) := if d.liveOnExit true s then some s.name else none

def named (d : Proc) (outputs : List String) :=
  (d.args.filter (!·.live)).map (field d) = outputs.map some

instance : Decidable (named d outputs) := by unfold named; infer_instance

private theorem fields {outputs : List String} (ss : List Slot) (d : Proc) (hs : ss.map (field d) = outputs.map some) (ws : Packet) :
    ((ss.zip ws).filter (fun (s,_) => d.liveOnExit true s)).map (fun (s,x) => (s.name,x)) = outputs.zip ws := by
  induction ss generalizing outputs ws with
  | nil => cases outputs <;> cases hs; rfl
  | cons s ss ih =>
    cases outputs with
    | nil => cases hs
    | cons n outputs =>
      obtain ⟨head,tail⟩ := List.cons.inj hs
      cases h : d.liveOnExit true s <;> simp [field,h] at head
      cases ws <;> simp [h,head,ih tail]

def respond (width : Nat) (answer : Option Packet) (m : Memory) : RunReport × Array ByteArray :=
  (⟨answer.isSome,(names width).zip (answer.getD []),m.attempts,m.owners,m.released,m.held,none⟩,m.regions)

private theorem eq_respond (h : named d (names k)) : report d 0 v m = respond k v m := by
  simp [report,respond,labels,fields _ _ h]

/-- A host execution specified entirely by the source. External
    regions start at zero, and output lane count comes from the
    source result type. -/
def interpret (program : Result Borrowed.Program) (name : String)
    (inputs : List HostInput) (n : Nat) (policy : RunPolicy := {}) : Option (RunReport × Array ByteArray) := do
  let p ← program.toOption
  let d ← p.find name
  let (args,mem) ← start #[] d.decl.params inputs
  let (_,v,m) ← (p.serial policy).evaluate n name args mem
  return respond d.decl.body.result.width v m

private theorem interpreted {p : Borrowed.Program} (lookup : p.find name = some d)
    (abi : named header (names d.decl.body.result.width)) :
    evaluate (.ok p) name header data xs n policy = interpret (.ok p) name xs n policy := by
  rw [literal_pool]
  simp [evaluate,present,interpret,Except.toOption,lookup,eq_respond abi]

variable {α : Type} [Origin α] {src : Result α}

def Certificate.standard (c : Certificate src compiled name target nominal) :=
  decide (named c.lexical.entry.proc.decl (names c.lexical.entry.defn.decl.body.result.width))

/-- Equality of the complete public response relations. The user
    supplies a source name, host arguments and launch policy to
    both interpreters. Their instruction budgets can differ. -/
theorem public_given (c : Certificate src compiled name target nominal) (valid : c.standard)
    (inputs : nominal → accepted (src.map Origin.program) name xs) :
    (∃ n, (compiled >>= fun graph => runHostObserved graph target xs n policy) = .ok result) ↔
      (∃ n, interpret (src.map Origin.program) name xs n policy = some result) := by
  rw [observed_given c inputs]
  have eq : src.map Origin.program = .ok (Origin.program c.original) := by simp [c.resolved,Except.map]
  have lookup : (Origin.program c.original).find name = some c.lexical.entry.defn := c.lexical.entry.body
  simp only [eq,interpreted lookup (of_decide_eq_true valid)]

theorem public_iff (c : Certificate src compiled name target) (valid : c.standard) :
    (∃ n, (compiled >>= fun graph => runHostObserved graph target xs n policy) = .ok result) ↔
      (∃ n, interpret (src.map Origin.program) name xs n policy = some result) :=
  public_given c valid (by simp)

theorem nominal_iff (c : Certificate src compiled name target true) (valid : c.standard)
    (inputs : accepted (src.map Origin.program) name xs) :
    (∃ n, (compiled >>= fun graph => runHostObserved graph target xs n policy) = .ok result) ↔
      (∃ n, interpret (src.map Origin.program) name xs n policy = some result) :=
  public_given c valid (fun _ => inputs)

theorem files_iff {files : Vive.Source.Files} (c : Certificate (resolveFiles files) (Vive.Compiler.fromFiles files) name target)
    (valid : c.standard) :
    (∃ n, (Vive.Compiler.fromFiles files >>= fun p => runHostObserved p target xs n policy) = .ok result) ↔
      (∃ n, interpret (Borrowed.Program.fromFiles files) name xs n policy = some result) :=
  public_iff c valid

end ViveProofs.Scheduling.Lexical.Host
