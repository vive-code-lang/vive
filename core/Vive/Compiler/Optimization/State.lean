-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Graph
import Vive.Core.Reference.Provider.Prefix

/-! Relate activations and parked callers through their own projections.
Only the caller's actual arguments reappear on return. The invariant
keeps all public slots, even those marked vacant on an exit. -/

namespace Vive.Compiler.Optimization
open Core Reference Reference.Machine Visibility Correspondence

def observed (arity : Nat) : Stop → Option (Bool × List (Option Value))
  | .fault _ => none
  | .returned ok s => some (ok,(List.range arity).map fun i => s[i]!)

def publicOutcome (arity : Nat) (result : Option (Bool × Slots)) :=
  result.map (fun (ok,s) => (ok,(List.range arity).map fun i => s[i]!))

theorem observed_eq (n : Nat) (r : Stop) : observed n r = publicOutcome n (Link.outcome r) := by cases r <;> rfl

theorem seen (same : PrefixEqual n s t) :
    observed n (.returned ok s) = observed n (.returned ok t) := by
  have eq : (List.range n).map (fun i => s[i]!) = (List.range n).map (fun i => t[i]!) :=
    List.map_congr_left (fun i hi => same i (List.mem_range.mp hi))
  simp only [observed,eq]

variable {source : Program} {p : Checked} {names : List String} {n : Nat}

inductive Saved (source : Program) (p : Checked) (names : List String) (n : Nat) :
    Nat → List Continuation → List Continuation → Prop where
  | nil : Saved source p names n n [] []
  | cons (body : Body source p names a b)
      (local_ : a.decl.nativeLeaf = none) (clean : Clean body.mask s)
      (visible : ∀ i ∈ args, body.mask i = true)
      (targets : ∀ ok : Bool, Reached b (if ok then y else z))
      (tail : Saved source p names n a.decl.args.length ks ls) :
      Saved source p names n args.length
        (⟨⟨a,pc,s⟩,args,parents,y,z⟩::ks)
        (⟨⟨b,pc,erase body.mask s⟩,args,parents,y,z⟩::ls)

inductive Active (source : Program) (p : Checked) (names : List String) (n : Nat) :
    Frame → List Continuation → Frame → List Continuation → Prop where
  | pair (body : Body source p names a b) (local_ : a.decl.nativeLeaf = none)
      (visited : Reached b pc) (clean : Clean body.mask s)
      (saved : Saved source p names n a.decl.args.length ks ls) :
      Active source p names n ⟨a,pc,s⟩ ks ⟨b,pc,erase body.mask s⟩ ls

inductive Related (source : Program) (p : Checked) (names : List String) (n : Nat) : Next → Next → Prop where
  | done (same : observed n answer = observed n other) :
      Related source p names n (.stop answer mem) (.stop other mem)
  | next (active : Active source p names n f ks g ls) :
      Related source p names n (.next f ks m) (.next g ls m)

inductive Steps (source : Program) (p : Checked) (names : List String) (n : Nat) :
    Result Next → Result Next → Prop where
  | error : Steps source p names n (.error msg) (.error other)
  | ok (rel : Related source p names n x y) : Steps source p names n (.ok x) (.ok y)

theorem Active.enter (body : Body source p names a b) (local_ : a.decl.nativeLeaf = none)
    (saved : Saved source p names n a.decl.args.length ks ls)
    (arity : args.size = a.decl.args.length) :
    Active source p names n (frame a args) ks (frame b args) ls := by
  have clean : Clean body.mask (entrySlots a args) := body.private_.entry arity
  have pair := Active.pair body local_ .entry clean saved
  unfold erase at pair
  rw [body.private_.entry arity] at pair
  unfold frame
  rw [←Link.entrySlots_eq body.layout]
  exact pair

def unwind (mem : Memory) (k : Continuation) := k.caller.slots.foldr dispose mem

theorem Saved.unwind_eq (s : Saved source p names n arity ks ls) (mem : Memory) :
    ls.foldl unwind mem = ks.foldl unwind mem := by
  induction s generalizing mem with
  | nil => rfl
  | cons _ _ clean _ _ _ ih =>
    simp only [List.foldl_cons,unwind,clean.unwind]
    exact ih _

def resume (stack : List Continuation) (ok : Bool) (s : Slots) (mem : Memory) : Next :=
  match stack with
  | [] => .stop (.returned ok s) mem
  | k :: ks => .next {k.caller with pc := if ok then k.yes else k.no,
                                    slots := restoreArgs k.caller.slots k.args (restoreParents k.parents s)} ks mem

theorem Saved.resume_eq (saved : Saved source p names n arity ks ls)
    (equal : PrefixEqual arity s t) (size : s.size = t.size) :
    Related source p names n (resume ks ok s mem) (resume ls ok t mem) := by
  cases saved with
  | nil => exact .done (seen equal)
  | cons body local_ clean visible targets tail =>
    dsimp only [resume,erase]
    rw [←restore visible (equal.parents size _)]
    exact .next (.pair body local_ (targets ok) (clean.restore visible) tail)

end Vive.Compiler.Optimization
