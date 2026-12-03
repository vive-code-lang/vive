-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Frontier
import Vive.Compiler.ValueABI.Results.Invariant

/-! Process one segment of the graph in reverse postorder. A
segment ends at a return or the next inductive loop assertion. -/
namespace Vive.Compiler.ValueABI.Results
variable {entry : Plan} {P : Frontier.Claim}

inductive Issue where
  | failure (why : Failure)
  | refine (pc : Nat) (candidate : Invariant)

abbrev Attempt := Except Issue

def Route (P : Frontier.Claim) (s : Site entry) :=
  {next : List (Site entry) // (∀ t ∈ next, Frontier.At P t) → Frontier.At P s}

def Paths (entry : Plan) (P : Frontier.Claim) := (s : Site entry) → Attempt (Route P s)

/-- Follow one predecessor as far as the next actual split or return.
Distinct constructors stay distinct through copies in a shared exit
block. The frontier joins them before another split can multiply paths. -/
private def straight (visit : Paths entry P) :
    Nat → Paths entry P
  | 0,s => .error (.failure ⟨s.pc,"a path revisits an instruction between loop headers"⟩)
  | fuel+1,s => do
    match ← visit s with
    | ⟨[],done⟩ => return ⟨[],done⟩
    | ⟨[next],move⟩ =>
      let ⟨last,proof⟩ ← straight visit fuel next
      return ⟨last,fun all => move (by intro t h; cases List.mem_singleton.mp h; exact proof all)⟩
    | ⟨_::_::_,_⟩ => return ⟨[s],fun h => h s (.head _)⟩

private def extend (route : Paths entry P) (f : Frontier entry) :
    (ss : List (Site entry)) → Attempt {g : Frontier entry //
      Frontier.Pending P g → Frontier.Pending P f ∧ ∀ s ∈ ss, Frontier.At P s}
  | [] => .ok ⟨f,fun h => ⟨h,by simp⟩⟩
  | s::ss => do
    let ⟨last,moved⟩ ← route s
    let ⟨mid,restored⟩ ← (Frontier.add f last).mapError .failure
    let ⟨next,more⟩ ← extend route mid ss
    return ⟨next,fun all =>
      let pair := more all
      let prior := restored P pair.1
      ⟨prior.1,List.forall_mem_cons.mpr ⟨moved prior.2,pair.2⟩⟩⟩

private def sweep (inspect : Paths entry P) (size : Nat) :
    List Nat → (f : Frontier entry) → Attempt (PLift (Frontier.Pending P f))
  | [],f => (Frontier.exhausted _ f).mapError .failure
  | pc::pcs,f =>
    match current : f[pc]?.join with
    | none => sweep inspect size pcs f
    | some vars => do
      let ⟨next,move⟩ ← inspect ⟨pc,vars⟩
      let ⟨todo,recover⟩ ← extend (straight inspect size) (f.set! pc none) next
      let ok ← sweep inspect size pcs todo
      have back := recover ok.down
      return ⟨Frontier.removed current (move back.2) back.1⟩

def traverse (inspect : Paths entry P) (size : Nat) (order : List Nat) (ss : List (Site entry)) :
    Attempt (PLift (∀ t ∈ ss, Frontier.At P t)) := do
  let ⟨f,first⟩ ← extend (straight inspect size) (Array.replicate size none) ss
  let ok ← sweep inspect size order f
  return ⟨(first ok.down).2⟩

end Vive.Compiler.ValueABI.Results
