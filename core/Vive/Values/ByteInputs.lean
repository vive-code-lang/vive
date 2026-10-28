import Vive.Values.RangeFacts

namespace Vive.Values.ByteInputs

/-- Private by-value workers copy the byte-view descriptor, not the memory it
    names. Preserve ordinary pointer passing for all other formals and effects. -/
abbrev Plan := List (String × List Nat)

def contains (plan : Plan) (name : String) (i : Nat) : Bool :=
  (plan.lookup name).any (·.contains i)

private def input (s : Slot) := s.ty.isByteView && s.live && s.loanFrom.isNone

def noWrite (i : Nat) (ok : Bool) (op : Op) :=
  (Range.writtenSlots ok op).any fun changed => !changed.contains i

/-- The byte store changes the storage region. Byte loads write only their
    scalar destination. A forwarded slot needs the callee's same guarantee at
    every matching position, including repeated shared actuals. -/
def retains (plan : Plan) (i : Nat) : Instr → Bool
  | .step (.byteStore ..) .. => true
  | .step (.byteLoad d ..) .. => d != i
  | .step (.call name _ args _) .. =>
    args.zipIdx.all fun (a, j) => a != i || contains plan name j
  | .step op .. => noWrite i true op && noWrite i false op
  | _ => true

private def initial (p : Checked) : Plan := p.procs.map fun proc =>
  (proc.decl.name, proc.decl.args.zipIdx.filterMap fun (s,i) => if input s then some i else none)

private def prune (p : Checked) (plan : Plan) : Plan := p.procs.map fun proc =>
  (proc.decl.name, ((plan.lookup proc.decl.name).getD []).filter fun i => proc.code.all (retains plan i))

/-- A discarded fact cannot return. Stop when the finite set closes under its
    actual call edges. An incomplete proposal falls back to pointer passing. -/
private def settle (p : Checked) : Nat → Plan → Plan
  | 0, _ => []
  | fuel + 1, plan =>
    let next := prune p plan
    if next == plan then plan else settle p fuel next

def build (p : Checked) : Plan :=
  let first := initial p
  let count := (first.map (·.2.length)).sum
  if count = 0 then [] else settle p (count + 1) first

private theorem settled {p : Checked} {n : Nat} {plan : Plan} :
    settle p n plan = [] ∨ prune p (settle p n plan) = settle p n plan := by
  induction n generalizing plan with
  | zero => exact Or.inl rfl
  | succ n ih =>
    simp only [settle]
    split
    next same => exact Or.inr (beq_iff_eq.mp same)
    next => exact ih

/-- This is a checked fact about every instruction, hence every reachable
    instruction. A source call out of the verified set clears its caller. -/
private theorem closed (p : Checked) : build p = [] ∨ prune p (build p) = build p := by
  by_cases empty : ((initial p).map (·.2.length)).sum = 0
  · simp [build,empty]
  · simpa [build,empty] using
      (settled (p := p) (n := ((initial p).map (·.2.length)).sum + 1) (plan := initial p))

private theorem lookup_procs (procs : List CheckedProc) (row : CheckedProc → List Nat) (name : String) :
    ((procs.map fun proc => (proc.decl.name,row proc)).lookup name) =
      (procs.find? (·.decl.name == name)).map row := by
  induction procs with
  | nil => rfl
  | cons a rest ih =>
    by_cases eq : a.decl.name = name
    · simp [List.lookup,List.find?,eq]
    · have left : (name == a.decl.name) = false := by simpa using Ne.symm eq
      have right : (a.decl.name == name) = false := by simpa using eq
      simp [List.lookup,List.find?,left,right,ih]

theorem validated (p : Checked) : ∀ {name j proc}, contains (build p) name j = true →
    p.procs.find? (·.decl.name == name) = some proc → proc.code.all (retains (build p) j) = true := by
  intro name j proc admitted found
  rcases closed p with empty | fixed
  · simp [contains,empty,List.lookup] at admitted
  · have checked : contains (prune p (build p)) name j = true := by rwa [fixed]
    simp [contains,prune,lookup_procs,found,List.contains_iff_mem] at checked
    exact Array.all_eq_true.mpr checked.2

end Vive.Values.ByteInputs
