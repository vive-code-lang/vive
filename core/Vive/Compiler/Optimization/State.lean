-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Observation
import Vive.Compiler.Optimization.Graph
import Vive.Core.Reference.Provider.Prefix

/-! Relate activations and parked callers through their own projections.
Only the caller's actual arguments reappear on return. The invariant
keeps all public slots, even those marked vacant on an exit. Parked
frames agree on the call site's release order in case a callee faults. -/

namespace Vive.Compiler.Optimization
open Core Reference Reference.Machine Visibility Correspondence Correspondence.Frame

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

variable {source : Scope} {p : Checked} {workers : List Worker} {n : Nat}

def Passing (ins : Option Instr) (point : Point) (seed : Homes.Facts) :=
  ∀ {name ts xs ws y n}, ins = some (.step (.call name ts xs ws) y n) → Installs point xs ws seed

theorem passing (site : ins = some (.step (.call name ts xs ws) y n)) (enter : Installs point xs ws seed) :
    Passing ins point seed := by
  intro _ _ _ _ _ _ same
  cases site.symm.trans same
  exact enter

inductive Saved (source : Scope) (p : Checked) (workers : List Worker) (n : Nat) :
    Nat → Homes.Facts → (Bool → Bool) → List Continuation → List Continuation → Prop where
  | nil : Saved source p workers n n [] permitted [] []
  | cons (body : Body source p workers params a b)
      (local_ : a.decl.nativeLeaf = none) (matches_ : Agree (body.positions pc) s t)
      (visible : ∀ i ∈ args, (body.positions pc).visible i = true)
      (targets : ∀ ok : Bool, permitted ok = true →
        (if ok then y else z) = (if ok then yes else no) ∧ Reached p a b (if ok then yes else no) ∧
          (∀ {a b}, Agree (body.positions pc) (restoreArgs s args a) (restoreArgs t args b) →
            body.relation (if ok then yes else no) (restoreArgs s args a) (restoreArgs t args b)))
      (order : a.priorityGroupsAt pc = b.priorityGroupsAt pc)
      (pass : Passing a.code[pc]? (shapes source p a pc params) seed)
      (tail : Saved source p workers n a.decl.args.length params (exits p a) ks ls) :
      Saved source p workers n args.length seed permitted
        (⟨⟨a,pc,s⟩,args,parents,y,z⟩::ks)
        (⟨⟨b,pc,t⟩,args,parents,yes,no⟩::ls)

def Ready (source : Scope) (p : Checked) (workers : List Worker) (n : Nat) (f : Frame) (ks ls : List Continuation) (policy : RunPolicy) (mem : Memory) :=
  ∀ seed, Saved source p workers n f.proc.decl.args.length seed (exits p f.proc) ks ls →
    Possible source p f.proc seed f.pc ∧ Along p policy (sites source p f.proc seed) f ks mem

inductive Active (source : Scope) (p : Checked) (workers : List Worker) (n : Nat) :
    Frame → List Continuation → Frame → List Continuation → Prop where
  | pair (body : Body source p workers params a b) (local_ : a.decl.nativeLeaf = none)
      (visited : Reached p a b pc) (matches_ : body.relation pc s t)
      (saved : Saved source p workers n a.decl.args.length params (exits p a) ks ls) :
      Active source p workers n ⟨a,pc,s⟩ ks ⟨b,pc,t⟩ ls

inductive Related (source : Scope) (p : Checked) (workers : List Worker) (n : Nat) (policy : RunPolicy) : Next → Next → Prop where
  | done (same : observed n answer = observed n other) :
      Related source p workers n policy (.stop answer mem) (.stop other mem)
  | later (run : Segment p policy f ks m h hs nextMem) (active : Active source p workers n h hs g ls) :
      Related source p workers n policy (.next f ks m) (.next g ls nextMem)

theorem Related.next (active : Active source p workers n f ks g ls) :
    Related source p workers n policy (.next f ks m) (.next g ls m) := .later .nil active

inductive Steps (source : Scope) (p : Checked) (workers : List Worker) (n : Nat) (policy : RunPolicy) :
    Result Next → Result Next → Prop where
  | error : Steps source p workers n policy (.error msg) (.error other)
  | ok (rel : Related source p workers n policy x y) : Steps source p workers n policy (.ok x) (.ok y)

theorem Active.enter (body : Body source p workers params a b) (local_ : a.decl.nativeLeaf = none)
    (saved : Saved source p workers n a.decl.args.length params (exits p a) ks ls) :
    Active source p workers n (frame a args) ks (frame b args) ls := by
  unfold frame
  rw [←Link.entrySlots_eq body.layout]
  exact .pair body local_ .entry (body.entry _) saved

theorem Saved.unwind_eq (s : Saved source p workers n arity params permitted ks ls) (mem : Memory) :
    Machine.unwindStack ls mem = Machine.unwindStack ks mem := by
  induction s generalizing mem with
  | nil => rfl
  | cons _ _ same _ _ order _ _ ih =>
    simp only [Machine.unwindStack,List.foldl_cons,Continuation.unwinding,Frame.unwinding,
      CheckedProc.prioritiesAt,←order,←same.unwind _]
    exact ih _

def resume (stack : List Continuation) (ok : Bool) (s : Slots) (mem : Memory) : Next :=
  match stack with
  | [] => .stop (.returned ok s) mem
  | k :: ks => .next (k.resume ok s) ks mem

theorem Saved.resume_eq (saved : Saved source p workers n arity params permitted ks ls)
    (reached : permitted ok = true) (equal : PrefixEqual arity s t) (size : s.size = t.size) :
    Related source p workers n policy (resume ks ok s mem) (resume ls ok t mem) := by
  cases saved with
  | nil => exact .done (seen equal)
  | cons body local_ agree visible targets _ _ tail =>
    dsimp only [resume,Continuation.resume]
    obtain ⟨same,visit,wider⟩ := targets ok reached
    rw [same]
    exact .next (.pair body local_ visit (wider (agree.restore visible (equal.parents size _))) tail)

end Vive.Compiler.Optimization
