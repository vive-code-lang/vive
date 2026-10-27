import Vive.Values.Reference.Operations

namespace Vive.Values.Reference.HostPair

/-- The first two formal slots carry the inputs. Slot two will own the table. -/
def incoming (first second : Value) : Slots := #[some first, some second, none]

def resident (first second : Value) : Slots :=
  #[none, none, some (.indexed 2 #[some first, some second])]

/-- An ordinary refused instruction exits before the following transfer. -/
private def next (policy : RunPolicy) (effect : Effect) (op : Op) : Result Effect :=
  if effect.ok then runOp policy effect.slots effect.mem op else pure effect

def make (policy : RunPolicy) (mem : Memory) (first second : Value) : Result Effect := do
  let allocated ← runOp policy (incoming first second) mem (.sinit 2 (.lit 2))
  let one ← next policy allocated (.sput 2 (.lit 0) 0)
  next policy one (.sput 2 (.lit 1) 1)

def holdsTwo (p : RunPolicy) (m : Memory) : Bool :=
  m.held + 2 ≤ p.maxElements && p.denyAttempt != some m.attempts

def charged (m : Memory) (ok : Bool) : Memory :=
  {m with attempts := m.attempts + 1, held := if ok then m.held + 2 else m.held}

/-- For arbitrary Values payloads, reserve is the only possible refusal. On
    success both inputs are vacant and both cells contain the original values
    in order. On refusal both inputs stay live and the table is vacant. Only
    the allocation attempt is counted on refusal. -/
theorem make_outcomes (p : RunPolicy) (m : Memory) (first second : Value) :
    make p m first second = .ok
      (if holdsTwo p m then ⟨true, resident first second, charged m true⟩
       else ⟨false, incoming first second, charged m false⟩) := by
  have allocation : runOp p (incoming first second) m (.sinit 2 (.lit 2)) =
      .ok (if holdsTwo p m then
        ⟨true, #[some first, some second, some (.indexed 0 #[none, none])], charged m true⟩
      else ⟨false, incoming first second, charged m false⟩) := by
    change (if !(holdsTwo p m) then
      .ok ⟨false, incoming first second, charged m (holdsTwo p m)⟩ else
      .ok ⟨true, #[some first, some second, some (.indexed 0 #[none, none])],
        charged m (holdsTwo p m)⟩ : Result Effect) = _
    cases holdsTwo p m <;> rfl
  unfold make
  rw [allocation]
  cases holdsTwo p m <;> rfl

/-- Taking the residents in the opposite order restores the same two owners.
    Releasing the empty table returns its capacity without releasing a payload. -/
theorem into_parts (p : RunPolicy) (m : Memory) (first second : Value) :
    (do let two ← runOp p (resident first second) m (.stake 2 (.lit 1) 1)
        let one ← next p two (.stake 2 (.lit 0) 0)
        next p one (.releaseEmpty 2)) =
      .ok ⟨true, incoming first second, {m with held := m.held - 2}⟩ := by rfl

/-- Two constructors with disjoint formals share only allocator accounting.
    Execute each once in the named order and return both exit bits and frames
    in caller order. -/
def join (leftFirst : Bool) (p : RunPolicy) (m : Memory) (a b c d : Value) :
    Result ((Bool × Slots) × (Bool × Slots) × Memory) := do
  if leftFirst then
    let left ← make p m a b
    let right ← make p left.mem c d
    return ((left.ok, left.slots), (right.ok, right.slots), right.mem)
  else
    let right ← make p m c d
    let left ← make p right.mem a b
    return ((left.ok, left.slots), (right.ok, right.slots), left.mem)

/-- A two-cell budget admits exactly the earlier constructor. Both schedules
    have the same combined success bit and final allocation charge, but custody
    of the four payloads differs. -/
theorem shared_quota (leftFirst : Bool) (a b c d : Value) :
    join leftFirst {maxElements := 2} {} a b c d = .ok
      (if leftFirst then
        ((true, resident a b), (false, incoming c d), {held := 2, attempts := 2})
       else
        ((false, incoming a b), (true, resident c d), {held := 2, attempts := 2})) := by
  cases leftFirst <;> unfold join <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals simp only [make_outcomes]; rfl

/-- A failed replacement leaves the existing resident and the proposed new
    owner in their separate slots. No destructor is run on either value. -/
theorem occupied_keeps_both (p : RunPolicy) (m : Memory) (old other fresh : Value) :
    let slots : Slots := #[some fresh, none, some (.indexed 2 #[some old, some other])]
    runOp p slots m (.sput 2 (.lit 0) 0) = .ok ⟨false, slots, m⟩ := by rfl

end Vive.Values.Reference.HostPair
