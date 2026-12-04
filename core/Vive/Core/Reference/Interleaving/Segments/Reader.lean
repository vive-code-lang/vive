-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Segments.Stack

/-! Traverse the actual checked control-flow graph one ordinary scheduler instruction at a time. The reader stops at a call requiring a host, a launch, a returned worker or an operation the symbolic environment cannot justify. Its length counts exact scheduler turns. -/
namespace Vive.Core.Reference.Interleaving.Segments

open Library.Adapter (Reader)
variable {p : Checked} {W V I : Type} [DecidableEq W] {env : Library.Adapter.World I W V}

abbrev Advance (env : Library.Adapter.World I W V) (c : Cursor p W V) :=
  {next : Head p W V // Leads env c next 1}

def advance (r : Reader env p) (c : Cursor p W V) : Option (Advance env c) :=
  match site : c.code with
  | some (.ret b) => some ⟨c.return_ b,tick_return site⟩
  | some (.jump pc) => some ⟨.active (c.goto pc c.current.slots),tick_jump site⟩
  | some (.step (.call name _ xs []) y n) => do
    if found : (p.findProc? name).isSome then
      let target : ProcRef p := ⟨name,found⟩
      if solved : Scope c target then return ⟨.active (c.call target xs y n),tick_call site solved⟩
    none
  | some (.step op y n) => do
    if kind : simple op then
      let out ← r.effect? op c.current.slots 0
      if pure_ : out.final = 0 then
        return ⟨.active (c.goto (if out.ok then y else n) out.out),tick_local site kind out pure_⟩
    none
  | _ => none

def read (r : Reader env p) (c : Cursor p W V) : Nat → Segment env c
  | 0 => .start env c
  | n+1 => match advance r c with
    | none => .start env c
    | some ⟨.returned ok slots,done⟩ => ⟨.returned ok slots,1,done⟩
    | some ⟨.active next,step_⟩ =>
      let rest := read r next n
      ⟨rest.head,rest.length+1,step_.step rest.sound⟩

def size (p : Checked) := (p.procs.map (·.code.size)).sum

@[noinline, nospecialize] def walk (r : Reader env p) (c : Cursor p W V) := read r c (size p)

theorem shorter (r : Reader env p) (c : Cursor p W V) (n : Nat) : (read r c n).length ≤ n := by
  induction n generalizing c with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [read]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih _)

end Vive.Core.Reference.Interleaving.Segments
