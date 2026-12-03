-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Execution
import Vive.Core.Reference.Provider.Prefix
import Vive.Core.Reference.Provider.Replay

/-! The guarantee for one input position of a published worker.
    A live invocation and either ordinary return have the original
    input at that position. The only external premise concerns
    providers that receive the forwarded position. -/
namespace ViveProofs.Inputs
open Vive.Core Reference

structure Guarantee (g : Checked) (n : String) (q : CheckedProc) (i : Nat) : Prop where
  selected : ∃ kind : Kind, kind.allow g (n,i)
  bound : i < q.decl.args.length
  history : ∀ {policy args pc xs}, Provider.History g policy (Preserves g (n,i)) q args pc xs → xs[i]? = args[i]?

variable {g : Checked} {q : CheckedProc} {n : String} {i : Nat} {args : Slots}

private theorem initial (ok : Guarantee g n q i) (arity : q.decl.args.length = args.size) :
    (entrySlots q args)[i]? = args[i]? := by
  rw [entrySlots,Array.getElem?_append_left (arity ▸ ok.bound)]

theorem Guarantee.returned (ok : Guarantee g n q i) (arity : q.decl.args.length = args.size) (provided : Supplies g o (n,i))
    (run : Provider.Execution g policy o (Machine.frame q args) [] m state (.returned tag out) mem final) :
    out[i]? = args[i]? := by
  obtain ⟨_,h,_⟩ := run.history provided
  exact (ok.history h).trans (initial ok arity)

theorem Guarantee.current (ok : Guarantee g n q i) (arity : q.decl.args.length = args.size) (provided : Supplies g o (n,i))
    (run : Provider.Prefix g policy o q args m state f [] mem final) : f.slots[i]? = args[i]? := by
  obtain ⟨start,holds,path⟩ := run.current provided
  cases holds
  exact (ok.history path).trans (initial ok arity)

theorem Guarantee.replay (ok : Guarantee g n q i) (arity : q.decl.args.length = args.size) (driver : Provider.Driver σ)
    (provided : Supplies g driver.oracle (n,i))
    (ran : (driver.run g policy fuel (Machine.frame q args) [] m input).map (·.val) = .ok (.returned tag ys,mem,host)) :
    ys[i]? = args[i]? := by
  cases h : driver.run g policy fuel (Machine.frame q args) [] m input <;> rw [h] at ran
  · cases ran
  rename_i result
  have run := result.property
  rw [show result.val = _ from Except.ok.inj ran] at run
  exact ok.returned arity provided run

theorem Guarantee.supplies (ok : Guarantee g n q i) (d : Distinct g) (native : Provider.Supplies g o (Honors g)) :
    Supplies g o (n,i) := by
  obtain ⟨k,yes⟩ := ok.selected
  exact Inputs.supplies d yes native

theorem Kind.guarantee (k : Kind) (d : Distinct g) (read : g.findProc? n = some q)
    (m : k.allow g (n,i)) : Guarantee g n q i := by
  obtain ⟨s,at_,_⟩ := ((k.accepted d read).mp m).1
  exact ⟨⟨k,m⟩,(List.getElem?_eq_some_iff.mp at_).1,fun path => k.preserved d read m path⟩

def Inherited (q : CheckedProc) (i : Nat) := ∃ w, q.decl.nativeLeaf = some (.linked w) ∧ i ∈ w.retained

def Position (g : Checked) (n : String) (i : Nat) :=
  ∃ q, g.findProc? n = some q ∧ (Inherited q i ∨ HoldsRef q i ∨ Guarantee g n q i)

theorem Retained.guarantee (d : Distinct g) (m : Retained g n i) : Position g n i := by
  obtain ⟨q,a,rfl,contract⟩ := m
  have read := d.find.mpr ⟨a,rfl⟩
  refine ⟨q,read,?_⟩
  unfold Contract at contract
  split at contract
  · rename_i w provider
    exact .inl ⟨w,provider,contract⟩
  rcases contract with x|x|x
  · exact .inr (.inl x)
  · exact .inr (.inr (Kind.word.guarantee d read x))
  · exact .inr (.inr (Kind.descriptor.guarantee d read x))

theorem Position.local_ (p : Position g n i) (found : g.findProc? n = some q) (own : Owned q)
    (arg : ¬HoldsRef q i) : Guarantee g n q i := by
  obtain ⟨w,read,hit⟩ := p
  cases Option.some.inj (read.symm.trans found)
  rcases hit with ⟨v,l,_⟩|r|ok
  · exact (own v l).elim
  · exact (arg r).elim
  · exact ok

end ViveProofs.Inputs
