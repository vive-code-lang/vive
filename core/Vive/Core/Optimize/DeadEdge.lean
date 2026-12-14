-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Core.Optimize.DeadEdge.Access
import Vive.Core.Optimize.Elision.Flow
import Vive.Core.Optimize.ZeroConstruction
import Vive.Core.CursorVacancy

/-! A refusal can be the only predecessor of a cleanup instruction.
Certify that each such edge is impossible on the selected graph,
allowing provider replies, resource denial and scheduling. -/
namespace Vive.Core.Optimizer.DeadEdge
open Reference

structure Plan (g : Checked) (q : CheckedProc) where
  words : Elision.Sites q (frames g q)
  cursor : CursorVacancy.Plan q
  valid : CallFrame.validates g cursor.frames

def prepare (g : Checked) (q : CheckedProc) : Plan g q :=
  let words := Elision.selectSites q (frames g q) {} {} (Array.range q.code.size)
  ⟨words,CursorVacancy.select q g,CallFrame.inferredFrom_valid g _⟩

def Plan.certain (p : Plan g q) (pc : Nat) : Op → Bool
  | .store .. | .load .. => p.words.pcs.contains pc
  | .compactKeep cursor _ => p.cursor.admits pc cursor
  | op@(.init ..) | op@(.sinit ..) => (ZeroConstruction.emptyStore? op).isSome
  | _ => false

def Plan.avoids (p : Plan g q) (dst pc : Nat) : Instr → Bool
  | .jump j => j != dst
  | .step op y n => y != dst && (n != dst || p.certain pc op)
  | _ => true

def Plan.excludes (p : Plan g q) (dst : Nat) :=
  dst != 0 && Analysis.Indexed.allArray q.code (p.avoids dst)

variable {g : Checked} {q : CheckedProc} (p : Plan g q) {s start : Slots} {out : Effect}

private theorem emptyStore (known : (ZeroConstruction.emptyStore? op).isSome)
    (ran : runOp policy s m op = .ok out) : out.ok = true := by
  unfold ZeroConstruction.emptyStore? at known
  split at known <;> (first | contradiction | cases ran; rfl)

theorem Plan.success (shape : q.decl.slots.length ≤ start.size) (path : Provider.History g policy supply q start pc s)
    (code : q.code[pc]? = some (.step op y n)) (known : p.certain pc op) (ran : runOp policy s m op = .ok out) :
    out.ok = true := by
  cases op <;> try contradiction
  case load => exact load p.words path shape known code ran
  case store => exact store p.words path shape known code ran
  case compactKeep => exact p.cursor.on_supplied p.valid path known ran
  case init => exact emptyStore known ran
  case sinit => exact emptyStore known ran

private theorem edge (ok : p.excludes dst) (code : q.code[pc]? = some ins) : p.avoids dst pc ins :=
  Analysis.Indexed.allArray_at (Bool.and_eq_true_iff.mp ok).2 code

private theorem branched (ok : p.excludes dst) (code : q.code[pc]? = some (.step op y n))
    (success : p.certain pc op → yes = true) : (if yes then y else n) ≠ dst := by
  have h := edge p ok code
  simp only [Plan.avoids,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
  cases yes with
  | true => exact h.1
  | false => exact h.2.resolve_right (fun known => Bool.noConfusion (success known))

private theorem distinct (ok : p.excludes dst) (shape : q.decl.slots.length ≤ start.size)
    (path : Provider.History g policy supply q start pc s) : pc ≠ dst := by
  cases path with
  | entry => exact Ne.symm (bne_iff_ne.mp (Bool.and_eq_true_iff.mp ok).1)
  | jump _ code => exact bne_iff_ne.mp (edge p ok code)
  | op prior code ran => exact branched p ok code (fun k => p.success shape prior code k ran)
  | denied _ code eligible =>
    apply branched (yes := false) p ok code
    have denial := Provider.mayDeny eligible
    cases denial <;> simp [Plan.certain]
  | scheduled _ code obs =>
    apply branched p ok code
    cases obs <;> simp [Plan.certain]
  | windowRefused _ code _ => exact branched (yes := false) p ok code (by simp [Plan.certain])
  | call _ code _ _ _ _ | native _ code _ _ _ _ => exact branched p ok code (by simp [Plan.certain])

theorem Plan.absent (ok : p.excludes dst) (shape : q.decl.slots.length ≤ start.size)
    (path : Provider.History g policy supply q start dst slots) : False := distinct p ok shape path rfl

end Vive.Core.Optimizer.DeadEdge
