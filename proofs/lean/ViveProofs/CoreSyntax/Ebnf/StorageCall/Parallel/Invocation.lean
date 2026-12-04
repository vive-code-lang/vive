-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Workers
import ViveProofs.CoreSyntax.Policy.Transport.Payload

/-! A worker invocation carries its target, ordered grant words,
    and named continuation. The source row resolves a unique pair. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line Slot)
open Vive.Frontend (parallelInputs)
open Policy.Transport (OrdinaryExit)
open Vive.Frontend.Body (appendStatement)
open Header (splitClause_iff)

theorem Worker.injective {x y : Worker} (h : x.words = y.words) : (x : Worker) = (y : Worker) := by
  cases x; cases y; simpa [Worker.words] using h

theorem Layout.unique (l : Layout words x) (r : Layout words y) : x = y := by
  obtain ⟨rest,a,b⟩ := l
  obtain ⟨tail,c,d⟩ := r
  obtain ⟨left,eq⟩ := Prod.mk.inj (Except.ok.inj ((splitClause_iff.mpr a).symm.trans (splitClause_iff.mpr c)))
  subst tail
  obtain ⟨right,exits⟩ := Prod.mk.inj (Except.ok.inj ((splitClause_iff.mpr b).symm.trans (splitClause_iff.mpr d)))
  have lx := Worker.injective left
  have rx := Worker.injective right
  cases x; cases y
  simp_all [Pair.exits]

theorem Position.ordinary (w : Plan) (total) (pos : Position) : OrdinaryExit (pos.call w total).edge := by
  cases pos with
  | left => exact fun h => nomatch h
  | right yes => cases yes <;> exact fun h => nomatch h

def Given (line : Line) (w : Worker) :=
  ∃ inv, line.content = .invoke inv ∧ inv.target = w.name ∧ inv.binding.grants = Call.grants w.args ∧ OrdinaryExit inv.edge

def Routed (w : Pair) (start : Nat) (rows : Array Line) :=
  ∀ pos : Position, ∃ line, rows[start+pos.index]? = some line ∧ Given line (pos.input w)

theorem Routed.append {ys : Array Line} (old : Routed w n xs) (next : xs.toList <+: ys.toList) : Routed w n ys := by
  intro pos
  obtain ⟨ln,hit,payload⟩ := old pos
  obtain ⟨extra,eq⟩ := next
  have bound := (Array.getElem?_eq_some_iff.mp hit).1
  have at_ : (xs.toList ++ extra)[n+pos.index]? = some ln := by rw [List.getElem?_append_left (by simpa using bound)]; simpa
  rw [eq] at at_
  exact ⟨ln,by simpa using at_,payload⟩

theorem routed (src : (ln : Line).words = "parallel" :: ws) (form : Layout ws w)
    (step : appendStatement resolve records p ln = .ok q) (names : Physical p) : Routed w p.body.size q.body := by
  obtain ⟨v,layout,_,writes⟩ := issued src step names
  have eq := layout.unique form
  subst v
  intro pos
  obtain ⟨⟨l,hit,c⟩,name_,selector⟩ := writes pos
  exact ⟨l,hit,_,c,name_,selector,pos.ordinary _ _⟩

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
