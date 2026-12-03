-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Join
import Vive.Compiler.ValueABI.Results.Steps
import Vive.Compiler.ValueABI.Validate

/-! The worklist stores at most one abstract state per instruction.
Enqueuing a successor joins it with any existing predecessor. -/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference
abbrev Frontier (entry : Plan) := Array (Option (Bindings entry))

namespace Frontier
variable {entry : Plan} {f : Frontier entry} {s : Site entry}
abbrev Claim := Nat → Slots → Prop

def At (P : Claim) (s : Site entry) := ∀ {w slots}, Known s.bound slots w → P s.pc slots
def Pending (P : Claim) (f : Frontier entry) := ∀ pc b, f[pc]?.join = some b → At P ⟨pc,b⟩

def Pushed (f : Frontier entry) (s : Site entry) :=
  {g : Frontier entry // ∀ P, Pending P g → Pending P f ∧ At P s}

private theorem others (rest : Pending P (f.set! i value))
    (here : ∀ b, f[i]?.join = some b → At P ⟨i,b⟩) : Pending P f := by
  intro j b old
  by_cases same : i = j
  · subst j; exact here b old
  · apply rest j b
    rwa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same]

theorem removed (pick : f[i]?.join = some b) (site : At P ⟨i,b⟩) (rest : Pending P (f.set! i none)) :
    Pending P f := others rest (fun _ h => by cases Option.some.inj (h.symm.trans pick); exact site)

private theorem installed (inside : i < f.size) (h : Pending P (f.set! i (some b))) : At P ⟨i,b⟩ :=
  h i b (by simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside])

private theorem separated (m : Merged a b) (h : At P ⟨i,m.val⟩) : At P ⟨i,a⟩ ∧ At P ⟨i,b⟩ := by
  constructor
  · intro w slots k
    obtain ⟨_,hm⟩ := m.property slots (.inl ⟨w,k⟩)
    exact h hm
  · intro w slots k
    obtain ⟨_,hm⟩ := m.property slots (.inr ⟨w,k⟩)
    exact h hm

def push (f : Frontier entry) (s : Site entry) : Verdict (Pushed f s) :=
  if inside : s.pc < f.size then
    match exists_ : f[s.pc]?.join with
    | none => .ok ⟨f.set! s.pc (some s.bound),fun _ all =>
        ⟨others all (fun _ h => by rw [exists_] at h; cases h),installed inside all⟩⟩
    | some previous =>
      match join? previous s.bound with
      | none => .error ⟨s.pc,"predecessors have different frame sizes"⟩
      | some m => .ok ⟨f.set! s.pc (some m.val),by
          intro _ all
          obtain ⟨old,new⟩ := separated m (installed inside all)
          refine ⟨others all (fun _ h => ?_),new⟩
          cases Option.some.inj (h.symm.trans exists_)
          exact old⟩
  else .error ⟨s.pc,"successor outside the worker"⟩

def Added (f : Frontier entry) (ss : List (Site entry)) :=
  {g : Frontier entry // ∀ P, Pending P g → Pending P f ∧ ∀ s ∈ ss, At P s}

def add (f : Frontier entry) : (ss : List (Site entry)) → Verdict (Added f ss)
  | [] => .ok ⟨f,fun _ h => ⟨h,by simp⟩⟩
  | s::ss => do
    let ⟨inserted,first⟩ ← push f s
    let ⟨next,rest⟩ ← add inserted ss
    return ⟨next,by
      intro _ h
      obtain ⟨start,all⟩ := rest _ h
      obtain ⟨old,current⟩ := first _ start
      exact ⟨old,List.forall_mem_cons.mpr ⟨current,all⟩⟩⟩

def exhausted (P : Claim) (f : Frontier entry) : Verdict (PLift (Pending P f)) :=
  if empty : f.all Option.isNone then .ok ⟨by
    intro pc b hit
    cases found : f[pc]? <;> simp [found] at hit
    obtain ⟨inside,atPC⟩ := Array.getElem?_eq_some_iff.mp found
    have none_ := Array.all_eq_true.mp empty pc inside
    simp [atPC,hit] at none_⟩
  else .error ⟨f.findIdx? Option.isSome,"the result checker requires an invariant at this backedge"⟩

end Frontier
end Vive.Compiler.ValueABI.Results
