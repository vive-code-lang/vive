import Vive.Values.IR

namespace Vive.Values.CounterCycles

structure Key where
  index : Nat
  limit : Arg
  finish : Nat
  deriving DecidableEq

private instance : Hashable Key where
  hash k := hash (k.index, k.finish, match k.limit with
    | .lit n => (false,n) | .reg i => (true,i.toUInt64))

/-- One source lap consists of a strict test, a unit increment and a jump
    to another header. Only the counter changes. -/
structure Leg (p : CheckedProc) (pc : Nat) where
  key : Key
  next : Nat
  stable : key.limit ≠ .reg key.index
  edges : ∃ inc back no, p.code[pc]? = some (.step (.cmp .lt (.reg key.index) key.limit) inc key.finish) ∧
    p.code[inc]? = some (.step (.bin .add key.index (.reg key.index) (.lit 1)) back no) ∧
    p.code[back]? = some (.jump next)

private def leg? (p : CheckedProc) (pc : Nat) : Option (Leg p pc) :=
  match head : p.code[pc]? with
  | some (.step (.cmp .lt (.reg i) limit) inc finish) =>
    match advance : p.code[inc]? with
    | some (.step (.bin .add dst (.reg src) (.lit stride)) back no) =>
      match latch : p.code[back]? with
      | some (.jump next) =>
        if shape : dst = i ∧ src = i ∧ stride = 1 ∧ limit ≠ .reg i then
          some ⟨⟨i,limit,finish⟩,next,shape.2.2.2,
            ⟨inc,back,no,head,by simpa [shape.1,shape.2.1,shape.2.2.1] using advance,latch⟩⟩
        else none
      | _ => none
    | _ => none
  | _ => none

/-- Reject a group if any of its recognized headers jumps outside the group.
    A closed group may have many entries and need not be a natural loop. -/
private def broken? (p : CheckedProc) (pc : Nat) : Option Key := do
  let leg ← leg? p pc
  if (leg? p leg.next).any (fun next => next.key == leg.key) then none else some leg.key

structure Analysis (p : CheckedProc) where
  private mk ::
  private excluded : Std.HashSet Key
  private rejects : ∀ pc k, pc < p.code.size → broken? p pc = some k → excluded.contains k = true

def analyze (p : CheckedProc) : Analysis p :=
  let keys := (List.range p.code.size).filterMap (broken? p)
  ⟨.ofList keys, by
    intro pc k inside broken
    rw [Std.HashSet.contains_ofList,List.contains_iff_mem]
    exact List.mem_filterMap.mpr ⟨pc,List.mem_range.mpr inside,broken⟩⟩

def Analysis.at? (a : Analysis p) (pc : Nat) : Option Key := do
  let leg ← leg? p pc
  if a.excluded.contains leg.key then none else some leg.key

/-- Either edge enters the same finite counter update and the same exit. -/
def Analysis.sameEntry (a : Analysis p) (yes no : Nat) : Bool :=
  (a.at? yes).any fun key => a.at? no == some key

inductive Rewrite where
  | advance (key : Key)
  | jump (target : Nat)

def Analysis.rewrite? (a : Analysis p) (pc : Nat) (op : Op) (yes no : Nat) : Option Rewrite :=
  match op with
  | .cmp .. =>
    if let some key := a.at? pc then some (.advance key)
    else if a.sameEntry yes no then some (.jump yes) else none
  | _ => none

/-- Every selected header has its original three instructions, and their
    successor is selected with exactly the same counter, bound and exit. -/
theorem Analysis.step (a : Analysis p) (chosen : a.at? pc = some k) :
    ∃ leg : Leg p pc, leg.key = k ∧ a.at? leg.next = some k := by
  cases found : leg? p pc with
  | none => simp [Analysis.at?,found] at chosen
  | some leg =>
    by_cases excluded : a.excluded.contains leg.key = true
    · simp [Analysis.at?,found,excluded] at chosen
    · have key : leg.key = k := by simpa [Analysis.at?,found,excluded] using chosen
      refine ⟨leg,key,?_⟩
      obtain ⟨_,_,_,head,_,_⟩ := leg.edges
      have inside := (Array.getElem?_eq_some_iff.mp head).1
      have closed : (leg? p leg.next).any (fun next => next.key == leg.key) = true := by
        by_cases yes : (leg? p leg.next).any (fun next => next.key == leg.key) = true
        · exact yes
        · exact False.elim (excluded (a.rejects pc leg.key inside (by simp [broken?,found,yes])))
      cases next : leg? p leg.next with
      | none => simp [next] at closed
      | some other =>
        have same : other.key = leg.key := by simpa [next] using closed
        rw [← key]
        simp [Analysis.at?,next,same,excluded]

end Vive.Values.CounterCycles
