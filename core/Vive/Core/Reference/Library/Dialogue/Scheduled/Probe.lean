-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Invert
import Vive.Core.Reference.Library.Adapter.Reader

/-! Advance to the first instruction with an observable effect
    in a scheduled invocation. The ordinary adapter reader
    supplies each symbolic operand and its concrete value. -/
namespace Vive.Core.Reference.Library.Dialogue.Scheduled

open Interleaving.CallTree (Eval Observe Quiet portable)
open Adapter (World Reader Template)
variable {I W V : Type} {e : World I W V} {q : CheckedProc}

structure Probe (e : World I W V) (p : Checked) (q : CheckedProc) (start : I → Machine.Frame) where
  pc : Nat
  slots : Template W V
  reaches : ∀ {σ α : Type} {o : Observe α} {d : Interleaving.Hosted.Driver σ} {log tag s},
    Quiet o → ∀ x, Eval o d p (e x).policy (start x) log tag s →
      Eval o d p (e x).policy (Adapter.site e q pc slots x) log tag s

private def stop (pc : Nat) (slots : Template W V) : Probe e p q (Adapter.site e q pc slots) :=
  ⟨pc,slots,fun _ _ h => h⟩

private theorem effect {o : Observe α} (loc : q.code[pc]? = some (.step op y n)) (portable_ : portable op)
    (eff : Adapter.Effect e op cells 0) (silent : Quiet o) (x : I)
    (run : Eval o d p (e x).policy (Adapter.site e q pc cells x) xs tag slots) :
    Eval o d p (e x).policy (Adapter.site e q (if eff.ok then y else n) eff.out x) xs tag slots := by
  have h := eff.sound x
  exact Eval.after (f := Adapter.site e q pc cells x) (policy := (e x).policy) loc portable_ silent h run

/-- Keep one instruction walk for all symbolic states and callback branches. -/
@[nospecialize] def scan [DecidableEq W] [DecidableEq V] (reader : Reader e p) (q : CheckedProc) :
    Nat → (pc : Nat) → (slots : Template W V) → Probe e p q (Adapter.site e q pc slots)
  | 0, pc, slots => stop pc slots
  | fuel+1, pc, slots =>
    match here : q.code[pc]? with
    | some (.jump dst) =>
      let next := scan reader q fuel dst slots
      ⟨next.pc,next.slots,fun silent x h => next.reaches silent x (h.goto here)⟩
    | some (.step op y n) =>
      if local_ : portable op then
        if let some effect := reader.effect? op slots 0 then
          let next := scan reader q fuel (if effect.ok then y else n) effect.out
          ⟨next.pc,next.slots,fun silent x h => next.reaches silent x (Scheduled.effect here local_ effect silent x h)⟩
        else stop pc slots
      else stop pc slots
    | _ => stop pc slots

def entry? [DecidableEq W] [DecidableEq V] (reader : Reader e p) (q : CheckedProc) (s : Template W V) :
    Option (Probe e p q (Adapter.entry e q s)) :=
  let k := q.decl.locals.length
  if clear : VacantLocals q k then
    let h := scan reader q q.code.size 0 (s.enter k)
    some ⟨h.pc,h.slots,fun silent x run => h.reaches silent x (by
      change Eval _ _ _ _ ⟨_,_,(e x).slots (s.enter k)⟩ _ _ _
      rw [(e x).enter s clear]
      exact run)⟩
  else none

def Terminal (e : World I W V) (p : Checked) (start : I → Machine.Frame) (ok : Bool) (expected : Template W V) :=
  ∀ {σ α : Type} {o : Observe α} {d : Interleaving.Hosted.Driver σ} {log tag out},
    Quiet o → ∀ x, Eval o d p (e x).policy (start x) log tag out →
      log = [] ∧ tag = ok ∧ Prefix ((e x).slots expected) out

def Probe.exit? [DecidableEq W] [DecidableEq V] (h : Probe e p q start) (ok : Bool) (want : Template W V) :
    Option (PLift (Terminal e p start ok want)) :=
  match done_ : q.code[h.pc]? with
  | some (.ret tag) =>
    if got : tag = ok ∧ Prefix want h.slots then
      some ⟨fun silent x call => by
        obtain ⟨rfl,rfl,rfl⟩ := (h.reaches silent x call).finished done_
        exact ⟨rfl,got.1,(e x).truncate got.2 (by simp [Prefix,Adapter.site])⟩⟩
    else none
  | _ => none

end Vive.Core.Reference.Library.Dialogue.Scheduled
