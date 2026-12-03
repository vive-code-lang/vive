-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Cells.Count
import ViveProofs.Concurrency.Locking.Opportunity

/-! # Matching the declared lock effect to the shared descriptor port

    Non-transfer calls can leave the bank intact. Acquisition
    and release require a checked descriptor port. The effect
    metadata assigns its role independently of the C symbol. -/
namespace ViveProofs.Concurrency.Locking.Cells
open Vive.Core Reference
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Interleaving.Hosted (Driver)
open Provider.Shared (Cell Bank Posting Role Port)

open Provider.Shared (port?)
open Interleaving.Hosted (Request)
variable {p : Checked}

def ported (d : Proc) :=
  match kind d with
  | some .acquire | some .release => (port? d).isSome
  | _ => true

def covered (p : Checked) := p.procs.all (fun q => ported q.decl)

theorem port_valid (covers : covered p) (call : Request p a) : ported call.callee.decl :=
  List.all_eq_true.mp covers _ (List.mem_of_find?_eq_some (Provider.resolved call.found))

theorem role (port : Port d) : kind d = some (action port.role) := by
  have spec := port.action
  simp only [kind,port.effect,Option.map_some]
  unfold Role.read? at spec
  split at spec <;> try split at spec
  all_goals first | contradiction | (simp only [Option.some.injEq] at spec; rw [← spec]; clear spec; simp_all [action])

private theorem without (ok : ported d) (absent : port? d = none) : Delta (kind d) true n n := by
  unfold ported at ok
  cases k : kind d <;> simp only [k,absent,Option.isSome_none] at ok
  · rfl
  rename_i mode
  cases mode <;> first | contradiction | rfl

theorem transfer_delta {out : Effect} (ok : ported d) (accepted : Provider.Shared.accepts d args out b c) :
    Delta (kind d) out.ok (count b) (count c) := by
  unfold Provider.Shared.accepts at accepted
  cases status : out.ok <;> simp only [status,Bool.false_eq_true,↓reduceIte] at accepted
  · subst c
    cases kind d with
    | none => rfl
    | some k => cases k <;> rfl
  cases get : port? d <;> simp only [get] at accepted
  · subst c
    exact without ok get
  rename_i port
  obtain ⟨_,_,move⟩ := accepted
  rw [role port]
  exact changed move

/-- A suspension on a held shared cell. The handle is read
    from the same request that will be submitted to the driver. -/
def WaitingOn (r : External.Request) (bank : Bank) :=
  ∃ (port : Port r.declaration), ∃ key ty, port? r.declaration = some port ∧ port.role = .acquire ∧
    r.values[port.handle]! = some (.word key) ∧ bank key = Cell.held ty

theorem WaitingOn.disabled (ask : WaitingOn r bank) : ¬Locking.Eligible (count bank) r := by
  obtain ⟨port,_,_,_,mode,_,has⟩ := ask
  have k : kind r.declaration = some Kind.acquire := by rw [role port,mode]; rfl
  intro ready
  exact ready.elim (held has) (fun not_ => not_ k)

end ViveProofs.Concurrency.Locking.Cells
