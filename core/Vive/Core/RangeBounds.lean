-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.RangeFacts

namespace Vive.Core.Range

structure Plan (proc : CheckedProc) where
  known : List (Certificate proc false) := []
  guarded : List (Certificate proc true) := []

private def guardList (cs : List (Certificate proc true)) : List (Nat × Nat) :=
  cs.foldr (fun c gs => gs.insert (c.rule.storage,c.rule.limit)) []

def Plan.guards (p : Plan proc) := guardList p.guarded

/-- A common endpoint often stops at the first short column. Keeping its
    checked loop in the original function lets the C compiler use caller facts. -/
def outlinesFallback : List (Nat × Nat) → Bool
  | [] => false
  | (_,first) :: rest => rest.any fun (_,stop) => stop != first

theorem Plan.contains_guard (p : Plan proc) (h : c ∈ p.guarded) : (c.rule.storage,c.rule.limit) ∈ p.guards := by
  suffices ∀ (cs : List (Certificate proc true)), c ∈ cs → (c.rule.storage,c.rule.limit) ∈ guardList cs from this _ h
  intro cs
  induction cs with
  | nil => simp
  | cons first rest ih =>
    intro member
    change _ ∈ (guardList rest).insert _
    rcases List.mem_cons.mp member with rfl | prior
    · exact List.mem_insert_self
    · exact List.mem_insert_of_mem (ih prior)

def Plan.admits (p : Plan proc) (hot : Bool) (pc owner : Nat) (idx : Arg) :=
  p.known.any (·.admits pc owner idx) || (hot && p.guarded.any (·.admits pc owner idx))

end Vive.Core.Range
