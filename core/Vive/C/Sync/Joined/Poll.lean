-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Cursor

/-! Locate a poll without fixing instruction numbers. The header keeps the operands needed by the first call and captures unused vacant slots as arbitrary private state. The overlay check ensures that the initial path and every backedge really re-enter this invariant. A comparison reads the observed word and a literal threshold. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Library
open Scheduled (Note observe quiet)
variable {p : Core.Checked} {q : Core.CheckedProc} {c last : Point}

def header (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) : Point :=
  let t := walk p q pt
  let active : List Nat := match (q.code[t.pc]? : Option Core.Instr) with | some (.step (.call _ _ args _) ..) => args | _ => []
  {t with slots := t.slots.mapIdx fun i x => if x = .vacant ∧ i ∉ active then .saved i else x}

def Begins (p : Core.Checked) (q : Core.CheckedProc) (first last : Point) :=
  let t := walk p q first
  t.pc = last.pc ∧ Adapter.Template.overlay t.slots last.slots = t.slots

instance : Decidable (Begins p q c last) := by unfold Begins; infer_instance

theorem Begins.reaches (link : Begins p q first last) (ran : run d p q first s log tag slots) :
    ∃ saved, run d p q last {s with saved} log tag slots := by
  let t := walk p q first
  let saved := (env s).slots t.slots
  refine ⟨saved,?_⟩
  have call_ := walked ran
  have actual : last.at q (env {s with saved}) = t.at q (env s) := by
    simp only [Transfer.Point.at,←link.1]
    have eq := (env s).agrees link.2
    change _ = (env {s with saved}).slots last.slots at eq
    rw [←eq]
  unfold run
  rw [actual]
  exact call_

structure Compare (p : Core.Checked) (q : Core.CheckedProc) (start : Point) (want : UInt64) where
  left : Core.IR.Arg
  right : Core.IR.Arg
  yes : Nat
  no : Nat
  loc : q.code[(walk p q start).pc]? = some (.step (.cmp .eq left right) yes no)
  source : (walk p q start).slots.number? left = some (.ref ())
  target : (walk p q start).slots.number? right = some (.lit want)

def compare? (p : Core.Checked) (q : Core.CheckedProc) (start : Point) (want : UInt64) : Option (Compare p q start want) :=
  let t := walk p q start
  match loc : q.code[t.pc]? with
  | some (.step (.cmp .eq a b) yes no) =>
    if ok : t.slots.number? a = some (.ref ()) ∧ t.slots.number? b = some (.lit want) then
      some ⟨a,b,yes,no,loc,ok.1,ok.2⟩
    else none
  | _ => none

def Compare.next (v : Compare p q c want) (b : Bool) := {walk p q c with pc := if b then v.yes else v.no}

theorem Compare.selected (v : Compare p q c want) (ran : run d p q c s xs tag slots) :
    run d p q (v.next (s.old == want)) s xs tag slots := by
  let t := walk p q c
  have val : runOp s.policy ((env s).slots t.slots) {} (.cmp .eq v.left v.right) = .ok ⟨s.old == want,(env s).slots t.slots,{}⟩ := by
    simp only [runOp,t,Adapter.Env.arg _ v.source,Adapter.Env.arg _ v.target,bind,Except.bind,pure,Except.pure]
    rfl
  exact (walked ran).after v.loc rfl quiet val

end Vive.C.Sync.Joined
