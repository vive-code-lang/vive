-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Execution

/-! A lossless journal of local operations and completed
    provider responses. Every observation of the hosted
    tree factors through this journal. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

inductive Sample where
  | operation (op : Op) (slots : Slots) (mem : Memory) (out : Effect)
  | answer (decl : Proc) (args : Slots) (mem : Memory) (out : Effect)

def all : Observe Sample := ⟨fun op s m out => [.operation op s m out],fun decl s m out => [.answer decl s m out]⟩

def Observe.read (o : Observe α) : Sample → List α
  | .operation op s m out => o.operation op s m out
  | .answer decl s m out => o.answer decl s m out

def Observe.log (o : Observe α) (xs : List Sample) := xs.flatMap o.read

@[simp] theorem Observe.append (o : Observe α) (xs ys : List Sample) : o.log (xs ++ ys) = o.log xs ++ o.log ys :=
  List.flatMap_append

theorem Observe.interleaved (o : Observe α) (order : Interleave xs ys both) :
    Interleave (o.log xs) (o.log ys) (o.log both) := by
  induction order with
  | nil => exact .nil
  | left _ ih => exact interleave_left ih _
  | right _ ih => exact interleave_right ih _

theorem Eval.observe (o : Observe α) (tree : Eval all d p policy f xs ok out) :
    Eval o d p policy f (o.log xs) ok out := by
  induction tree with
  | ret h => exact .ret h
  | jump h _ ih => exact .jump h ih
  | op site act _ ih => exact .op site act ih
  | refused site no _ ih => exact .refused site no ih
  | call site prep found plain _ _ child rest => rw [o.append]; exact .call site prep found plain child rest
  | foreign site prep found nat sent _ ih => exact .foreign site prep found nat sent ih
  | fork site lp rp _ _ pair _ l r t => rw [o.append]; exact .fork site lp rp l r (o.interleaved pair) t

def Waiting (d : Hosted.Driver σ) (load : σ → τ) := ∀ {decl args m h k}, d decl args m h = .ok (none,k) → load k = load h

def Answered (d : Hosted.Driver σ) (load : σ → τ) (decl : Proc) (args : Slots) (m : Memory) (h : τ) (out : Effect) (k : τ) :=
  ∃ a b, load a = h ∧ load b = k ∧ d decl args m a = .ok (some out,b)

def projectedOracle (d : Hosted.Driver σ) (load : σ → τ) : Provider.Oracle τ :=
  fun leaf args m h out k => ∃ decl, decl.nativeLeaf = some leaf ∧ Answered d load decl args m h out k

inductive Chain (d : Hosted.Driver σ) (load : σ → τ) (policy : RunPolicy) :
    Memory → τ → List Sample → Memory → τ → Prop where
  | nil : Chain d load policy m h [] m h
  | operation (change : Change policy decl s m op out) (tail : Chain d load policy out.mem h xs n k) :
    Chain d load policy m h (.operation op s m out :: xs) n k
  | answer (sent : Answered d load decl args m h out t) (tail : Chain d load policy out.mem t xs n k) :
    Chain d load policy m h (.answer decl args m out :: xs) n k

theorem Chain.split (chain : Chain d load policy m h (xs ++ ys) n k) :
    ∃ t a, Chain d load policy m h xs t a ∧ Chain d load policy t a ys n k := by
  induction xs generalizing m h with
  | nil => exact ⟨m,h,.nil,chain⟩
  | cons x xs ih =>
    cases chain <;> rename_i raw tail <;> obtain ⟨t,a,first,last⟩ := ih tail
    · exact ⟨t,a,.operation raw first,last⟩
    · exact ⟨t,a,.answer raw first,last⟩

theorem Flow.exact_ (wait : Waiting d load) (flow : Flow all d p policy m h xs n k) :
    Chain d load policy m (load h) xs n (load k) := by
  induction flow with
  | nil => exact .nil
  | op act _ ih => exact .operation act ih
  | reply _ _ sent _ ih => exact .answer ⟨_,_,rfl,rfl,sent⟩ ih
  | wait _ _ sent _ ih => rwa [wait sent] at ih

def Returned (d : Hosted.Driver σ) (load : σ → τ) (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args : Slots)
    (m : Memory) (h : τ) (out : Effect) (k : τ) :=
  ∃ xs, Eval all d p policy (Machine.frame q args) xs out.ok out.slots ∧ Chain d load policy m h xs out.mem k

theorem hosted {a : Activation} (wait : Waiting d load) (outer : a.stack = [])
    (initial_ : a.frame = Machine.frame q args)
    (run_ : Hosted.run d p cfg policy (.active a) (w,before) fuel admit =
      .ok (.returned (.returned tag slots) grants banks,v,after)) :
    Returned d load p policy q args w.memory (load before) ⟨tag,slots,v.memory⟩ (load after) := by
  obtain ⟨xs,_,tree,flow⟩ := (executed outer all).mp run_
  exact ⟨xs,initial_ ▸ tree,flow.exact_ wait⟩

end Vive.Core.Reference.Interleaving.CallTree
