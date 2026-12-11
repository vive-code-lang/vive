-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Approach

/-! An indexed action can have preparatory frame transfers at its
    lexical key. Its consuming instruction may redirect an operand
    to a home carrying the same value. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Operations
open Core

structure Command where
  op : Op
  yes : Nat
  no : Nat

structure Site (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) (want : Op) (c : Command) : Prop where
  step : q.code[pc]? = some (.step c.op c.yes c.no)
  same : Frame.Homes.matchesOp (Frame.Homes.known q pc) want c.op
  ready : Runnable p.graph q pc c.op (states p.graph q)

private def command (p : Frame.Order.Program) (q : CheckedProc) (sites : Sites p q) (want : Op) (pc : Nat) :
    Result (PLift (∃ c, Site p q pc want c)) :=
  match h : q.code[pc]? with
  | some (.step op y n) =>
    if same : sites.pcs.homes.matches pc want op then
      if ready : Runnable p.graph q pc op sites.states then .ok ⟨⟨op,y,n⟩,h,sites.pcs.homes.matches_eq .. ▸ same,sites.flow ▸ ready⟩
      else .error s!"unavailable indexed operand at {pc}"
    else .error s!"different indexed operation at {pc}"
  | _ => .error s!"missing indexed operation at {pc}"

def Enabled (p : Frame.Order.Program) (q : CheckedProc) (key : Nat) (want : Op) :=
  ∀ pc, Frame.Order.Reached p q key pc → Approach p q key (fun pc => ∃ c, Site p q pc want c) pc

def check (p : Frame.Order.Program) (q : CheckedProc) (sites : Sites p q) (key : Nat) (want : Op) :
    Result (PLift (Enabled p q key want)) :=
  sites.each key _ (approach p q sites key _ (command p q sites want) q.code.size)

end Vive.Compiler.Correspondence.Framed.Indexed.Operations
