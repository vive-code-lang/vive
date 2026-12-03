-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Layout
import Vive.Compiler.ValueABI.Validate

/-!
# Preflight of a concrete procedure

The public raw ABI supplies one word per input lane in declaration order.
The remaining public slots are fresh. A certificate checks this layout
and the actual worker control flow. Malformed inputs reach the ordinary
refusal without changing memory or a single public slot. Valid inputs
reach one common continuation after the expected comparisons. The
property holds for all tuples, including words that encode no value of
the nominal input type.
-/

namespace Vive.Compiler.ValueABI
open Vive.Core Reference

/-- A transport frame for incoming words followed by writable result
    slots. Nominal results require vacancy on refusal. A public
    wrapper which discards the entire refusal frame only reads the
    result slots on success. -/
def WordFrame (d : Proc) (n k : Nat) (vacantOnRefusal := true) : Prop :=
  d.args.length = n+k ∧ ∀ x ∈ d.args.zipIdx, (x.1.ty matches .word) = true ∧
    x.1.live = decide (x.2 < n) ∧ (n ≤ x.2 → d.liveOnExit true x.1 ∧ (if vacantOnRefusal then d.liveOnExit false x.1 = false else True))

instance : Decidable (WordFrame d n k vacantOnRefusal) := by unfold WordFrame; infer_instance

def entryArgs (n size : Nat) (w : Words) : Slots :=
  Array.ofFn fun i : Fin size => if i.val < n then some (.word (w i)) else none

def initial (d : Proc) (n : Nat) : Cursor :=
  ⟨0, Array.ofFn fun i : Fin d.slots.length => if i.val < n then some (.word i) else none⟩

def start (q : CheckedProc) (n : Nat) (w : Words) : Point :=
  ⟨0, entrySlots q (entryArgs n q.decl.args.length w)⟩

theorem start_knows (n : Nat) (bound : n ≤ q.decl.args.length) :
    Knows w (initial q.decl n).homes (start q n w).slots := by
  refine ⟨by simp [initial,start,entryArgs,entrySlots,Proc.slots], ?_⟩
  intro i sym hit
  by_cases inside : i < n
  · have formal : i < q.decl.args.length := by omega
    have frame : i < q.decl.slots.length := by simp [Proc.slots]; omega
    simp [initial,frame,inside] at hit
    subst sym
    simp [start,entrySlots,Array.getElem?_append,entryArgs,formal,inside,Atom.get]
  · by_cases frame : i < q.decl.slots.length <;> simp [initial,Array.getElem?_ofFn,frame,inside] at hit

structure Preflight (layout : Signature env fn) (q : CheckedProc) where
  physical : WordFrame q.decl layout.inputs.width layout.output.width
  continuation : Cursor
  checked : Checks q (initial q.decl layout.inputs.width) (layout.inputs.plan 0) continuation

def preflight (layout : Signature env fn) (q : CheckedProc) : Verdict (Preflight layout q) := do
  if frame : WordFrame q.decl layout.inputs.width layout.output.width then
    let ⟨target, checked⟩ ← validate q (initial q.decl layout.inputs.width) (layout.inputs.plan 0)
    return ⟨frame,target,checked⟩
  throw ⟨none, s!"expected {layout.inputs.width} incoming and {layout.output.width} result words"⟩

namespace Signature
variable (layout : Signature env fn)

def args (w : Words) := entryArgs layout.inputs.width (layout.inputs.width + layout.output.width) w

def legal (w : Words) : Prop := layout.inputs.legal w 0

def tests (w : Words) := (layout.inputs.plan 0).events w

end Signature

namespace Preflight
variable {layout : Signature env fn} (p : Preflight layout q)
include p

theorem entry (w : Words) : layout.args w = entryArgs layout.inputs.width q.decl.args.length w := by
  rw [Signature.args,p.physical.1]

theorem enter (w : Words) (ok : layout.legal w) :
    ∃ slots, Path q (start q layout.inputs.width w) (layout.tests w) ⟨p.continuation.pc,slots⟩ ∧
      Knows w p.continuation.homes slots := by
  have h := p.checked w
  rw [if_pos ((layout.inputs.plan_iff layout.parameters.valid).mpr ok)] at h
  exact h _ (start_knows _ (by have := p.physical.1; omega))

theorem rejected (w : Words) (bad : ¬layout.legal w) :
    ∃ stop, Path q (start q layout.inputs.width w) (layout.tests w) stop ∧ q.code[stop.pc]? = some (.ret false) := by
  have h := p.checked w
  rw [if_neg (mt (layout.inputs.plan_iff layout.parameters.valid).mp bad)] at h
  exact h _ (start_knows _ (by have := p.physical.1; omega))

private theorem preserved {i : Nat} (h : Path q (start q layout.inputs.width w) es out)
    (hit : i < q.decl.args.length) : out.slots[i]? = (layout.args w)[i]? := by
  rw [h.formal hit,p.entry]
  simp [start,entrySlots,Array.getElem?_append,entryArgs,hit]

/-- Validating an input finishes before any public slot or external
memory is written. Execution of the remaining body can still refuse. -/
theorem valid_call (w : Words) (ok : layout.legal w) :
    ∃ slots cost, (∀ i < q.decl.args.length, slots[i]? = (layout.args w)[i]?) ∧
      ∀ graph policy stack m fuel, Machine.exec graph policy (fuel+cost) (Machine.frame q (layout.args w)) stack m =
        Machine.exec graph policy fuel ⟨q,p.continuation.pc,slots⟩ stack m := by
  obtain ⟨slots,path,_⟩ := p.enter w ok
  obtain ⟨cost,ran⟩ := path.exec
  exact ⟨slots, cost, fun _ hit => p.preserved path hit, by rw [p.entry]; exact ran⟩

/-- A malformed input returns false for all sufficient fuel. No private
body or provider is run, and every result slot remains vacant. -/
theorem invalid_call (w : Words) (bad : ¬layout.legal w) :
    ∃ slots cost, (∀ i < q.decl.args.length, slots[i]? = (layout.args w)[i]?) ∧
      ∀ graph policy m fuel, Machine.exec graph policy (fuel+cost) (Machine.frame q (layout.args w)) [] m =
        .ok (.returned false slots,m) := by
  obtain ⟨last,path,no⟩ := p.rejected w bad
  obtain ⟨cost,ran⟩ := path.refused no
  exact ⟨last.slots, cost, fun _ hit => p.preserved path hit, by rw [p.entry]; exact ran⟩

end Preflight
end Vive.Compiler.ValueABI
