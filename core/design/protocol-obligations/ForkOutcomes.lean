import Vive.Core.Check.CallTyping.Arguments
import Vive.Compiler.Load
import Vive.Language
import Vive.Core.Check
import Vive.Frontend

/-! Separate ordinary worker outcomes on the existing Core fork. The native
    prototype and admitted/rejected source controls are under `fork/`. -/
namespace Vive.ForkOutcomes
open Language

private theorem both_selected {test : Bool → Bool} (ok : both test = true) (b : Bool) : test b = true := by
  cases b <;> simp_all [both]

/-- Each pair of admitted child outcomes must fit the continuation chosen by
    the current Core fork. Its ordinary error label serves three pairs. -/
theorem checked_fork_edge {r : Rules T Op Cut} {p : Program T Op Cut} {f left right : Proc T Op Cut}
    {t lt rt : T} {k : Cut} {li ri yes no : Nat}
    (ok : checkBlock r p f t (.fork k li ri yes no) = true)
    (split : r.split k t = some (lt, rt)) (hl : p[li]? = some left) (hr : p[ri]? = some right)
    (bl br : Bool) :
    ∃ u, r.join k (pick left.exits bl) (pick right.exits br) = some u ∧
      edge r f u (pick (yes, no) (bl && br)) = true := by
  simp only [checkBlock, split, hl, hr, Option.any_some, Bool.and_eq_true] at ok
  have hit := both_selected (both_selected ok.2 bl) br
  cases joined : r.join k (pick left.exits bl) (pick right.exits br) with
  | none => simp [joined] at hit
  | some u => exact ⟨u, rfl, by simpa [joined] using hit⟩

/-- If both outcomes are independently possible for each worker, a single
    all-succeeded bit recovers their exact return states iff each worker
    returns the same state on both exits. Each worker can still report failure. -/
theorem combined_iff (left : Bool → α) (right : Bool → β) :
    (∃ result : Bool → α × β, ∀ l r, result (l && r) = (left l, right r)) ↔
      left true = left false ∧ right true = right false := by
  constructor
  · rintro ⟨result, all⟩
    exact ⟨congrArg Prod.fst ((all true false).symm.trans (all false false)),
      congrArg Prod.snd ((all false true).symm.trans (all false false))⟩
  · rintro ⟨h, k⟩
    refine ⟨fun _ => (left false, right false), ?_⟩
    intro l r
    cases l <;> cases r <;> simp [h, k]

/-- The native experiment returns one byte with the left status in bit one. -/
def status (left right : Bool) : UInt8 :=
  ((if left then (1 : UInt8) else 0) <<< 1) ||| (if right then (1 : UInt8) else 0)

theorem read_status (left right : Bool) :
    ((status left right &&& 2) != 0) = left ∧ ((status left right &&& 1) != 0) = right := by
  cases left <;> cases right <;> decide

theorem aggregate_status (left right : Bool) : (status left right == 3) = (left && right) := by
  cases left <;> cases right <;> decide

private theorem bool_injective {f : Bool → α} (changes : f true ≠ f false) : ∀ ⦃a b⦄, f a = f b → a = b := by
  intro a b eq
  cases a <;> cases b <;> first | rfl | exact (changes eq).elim | exact (changes eq.symm).elim

/-- When both workers change custody across their ordinary exits, any result
    that recovers the exact pair of states distinguishes all four outcomes. -/
theorem preserving_outcomes_injective {left : Bool → α} {right : Bool → β}
    (hl : left true ≠ left false) (hr : right true ≠ right false)
    {encode : Bool × Bool → σ} {decode : σ → α × β}
    (faithful : ∀ p, decode (encode p) = (left p.1, right p.2)) :
    ∀ ⦃p q⦄, encode p = encode q → p = q := by
  intro p q same
  have restored := (faithful p).symm.trans ((congrArg decode same).trans (faithful q))
  exact Prod.ext (bool_injective hl (congrArg Prod.fst restored))
    (bool_injective hr (congrArg Prod.snd restored))

/-- Checking the concatenated argument list rules out handing one nominal slot
    to both workers. Checking their argument lists separately would miss it. -/
theorem other_arm_absent {d : Core.Proc} {left right : List (Nat × Core.Ty)}
    {i : Nat} {name : String} {params : List Core.Ty}
    (admitted : Core.checkCallArgs d ((left ++ right).map Prod.fst) (left ++ right) = .ok ())
    (owned : (i, .named name params) ∈ left) {other : Core.Ty} : (i, other) ∉ right := by
  intro repeated
  have once := (Core.checkCallArgs_named rfl admitted (List.mem_append_left right owned)).2
  have inLeft : i ∈ left.map Prod.fst := List.mem_map.mpr ⟨_, owned, rfl⟩
  have inRight : i ∈ right.map Prod.fst := List.mem_map.mpr ⟨_, repeated, rfl⟩
  have hl := List.count_pos_iff.mpr inLeft
  have hr := List.count_pos_iff.mpr inRight
  simp only [List.map_append, List.count_append] at once
  omega

/-- For a Core procedure signature, a named slot may be live on precisely one
    exit. Two independent calls with that signature cannot recover which caller
    slots remain live from their combined success bit. -/
theorem changing_slot {d : Core.Proc} {slot : Core.Slot}
    (changes : d.liveOnExit true slot ≠ d.liveOnExit false slot) :
    ¬ ∃ result : Bool → Bool × Bool, ∀ l r,
        result (l && r) = (d.liveOnExit l slot, d.liveOnExit r slot) := by
  intro possible
  let live := fun b => d.liveOnExit b slot
  exact changes ((combined_iff live live).mp possible).1

end Vive.ForkOutcomes

open Vive.Core

private def outstanding (p : Checked) (f : CheckedProc) (ok : Bool) : List (String × Bool) :=
  (f.decl.args.filter fun s => (s.ty.dropParams p.records).isNone).map fun s => (s.name, f.decl.liveOnExit ok s)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "pass the read-jobs client")
  let p ← Vive.Compiler.load file
  for name in ["read_start", "read_cancel", "read_join", "read_join_cancelling", "cancel_and_join"] do
    let some f := p.procs.find? (·.decl.name == name) | throw (IO.userError name)
    IO.println s!"{name} success {repr (outstanding p f true)} refusal {repr (outstanding p f false)}"

  let some cancel := p.procs.find? (·.decl.name == "read_cancel") | throw (IO.userError "missing cancel")
  let ty := cancel.decl.args[0]!.ty
  let single := checkCallArgs cancel.decl [0] [(0, ty)]
  let repeated := checkCallArgs cancel.decl [0, 0] [(0, ty), (0, ty)]
  unless single.isOk && !repeated.isOk do throw (IO.userError "unexpected nominal sharing")
  IO.println s!"one arm {repr single}, same handle in both {repr repeated}"
