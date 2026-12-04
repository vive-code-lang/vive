-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Graph

/-!
# Certifying descent around one supplier loop

A proposed rank is measured once at the chosen header. An
abstract state records the relation between its value there
and each current frame. The local proof follows every turn
until it reaches a previously settled instruction or returns
to the header with a strictly smaller rank. The surrounding
call hierarchy supplies normalization at each invoked name.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination (Names)

structure Domain (g : Checked) (q : CheckedProc) where
  State : Type
  rank : Slots → Nat
  start : State
  holds : State → Nat → Slots → Prop
  init : ∀ s, holds start (rank s) s
  next : Nat → State → List (Nat × State)
  step : ∀ {i j a s n t}, holds a n s → Turn g q i s j t → ∃ b, (j,b) ∈ next i a ∧ holds b n t
  done : State → Bool
  less : ∀ {a n t}, done a → holds a n t → rank t < n

variable {g : Checked} {q : CheckedProc}

def Valid (d : Domain g q) (head i : Nat) (a : d.State) :=
  ∀ {s n}, d.holds a n s → (∀ t, d.rank t < n → Stops g q head t) → Stops g q i s

theorem Valid.proved {d : Domain g q} (seen : Valid d head head d.start) (s : Slots) : Stops g q head s :=
  seen (d.init s) (fun t _ => seen.proved t)
termination_by d.rank s

/-- A prefix may establish a strict upper bound on the rank before
    entering the loop. Every backedge then preserves that bound. -/
theorem Valid.below {d : Domain g q} {a : d.State} (proof : Valid d pc pc a)
    (start : ∀ s, d.rank s < limit → d.holds a (d.rank s) s) (s : Slots) (small : d.rank s < limit) :
    Stops g q pc s :=
  proof (start s small) (fun t less => proof.below start t (Nat.lt_trans less small))
termination_by d.rank s

theorem Valid.output {d : Domain g q} {a : d.State} (known : Stable g q i) : Valid d head i a := by
  intro s n _ _
  exact known s

theorem Valid.again {d : Domain g q} {a : d.State} (ok : d.done a) : Valid d head head a :=
  fun proof ih => ih _ (d.less ok proof)

theorem Valid.moves {d : Domain g q} {a : d.State} (calls : Children g q i)
    (next : ∀ x ∈ d.next i a, Valid d head x.1 x.2) : Valid d head i a := by
  intro s n here ih
  apply stops calls
  intro j t step
  obtain ⟨b,listed,later⟩ := d.step here step
  exact next _ listed later ih

def collect {α : Type} {claim : α → Prop} (f : (x : α) → Option (PLift (claim x))) :
    (xs : List α) → Option (PLift (∀ x ∈ xs, claim x))
  | [] => some ⟨by simp⟩
  | x::xs => do
    let ⟨first⟩ ← f x
    let ⟨tail⟩ ← collect f xs
    return ⟨List.forall_mem_cons.mpr ⟨first,tail⟩⟩

private def certify (names : Names (Quiet g)) (seen : Cache g q) (d : Domain g q) (head : Nat) :
    Nat → List Nat → (pc : Nat) → (a : d.State) → Option (PLift (Valid d head pc a))
  | 0,_,_,_ => none
  | fuel+1,path,pc,a => do
    if let some result := seen.get? pc then return ⟨Valid.output result.down⟩
    if path.contains pc then
      if atHead : pc = head ∧ d.done a then return ⟨atHead.1 ▸ Valid.again atHead.2⟩
      return ← none
    let ⟨children⟩ ← (called names q pc).toOption
    let read := certify names seen d head fuel (pc::path)
    let ⟨next⟩ ← collect (fun (x : Nat × d.State) => read x.1 x.2) (d.next pc a)
    return ⟨Valid.moves children next⟩

def head (names : Names (Quiet g)) (seen : Cache g q) (i : Nat) (d : Domain g q) :
    Option (PLift (Stable g q i)) := do
  let ⟨ok⟩ ← certify names seen d i (q.code.size+2) [] i d.start
  return ⟨Valid.proved ok⟩

def headBelow (names : Names (Quiet g)) (seen : Cache g q) (i : Nat) (d : Domain g q) (a : d.State)
    (limit : Nat) (start : ∀ s, d.rank s < limit → d.holds a (d.rank s) s) :
    Option (PLift (∀ s, d.rank s < limit → Stops g q i s)) := do
  let ⟨ok⟩ ← certify names seen d i (q.code.size+2) [] i a
  return ⟨ok.below start⟩

def close (names : Names (Quiet g)) (seen : Cache g q) (pc : Nat) : Option (PLift (Stable g q pc)) := do
  let ⟨neighbors⟩ ← collect seen.get? (edges q pc)
  let ⟨children⟩ ← (called names q pc).toOption
  return ⟨closure children neighbors⟩

abbrev Proposer (g : Checked) (q : CheckedProc) := (seen : Cache g q) → (pc : Nat) → Option (PLift (Stable g q pc))

private def round (names : Names (Quiet g)) (propose : Proposer g q) (seen : Cache g q) (pc : Nat) : Cache g q :=
  if (seen.get? pc).isSome then seen
  else match close names seen pc <|> propose seen pc with
    | some proof => seen.insert pc proof
    | none => seen

def iterate (names : Names (Quiet g)) (propose : Proposer g q) : Nat → Cache g q → Option (PLift (Stable g q 0))
  | 0,seen => seen.get? 0
  | n+1,seen =>
    let result := (List.range q.code.size).reverse.foldl (round names propose) seen
    if result.size = seen.size || (result.get? 0).isSome then result.get? 0 else iterate names propose n result

def loops (propose : Names (Quiet g) → (q : CheckedProc) → Proposer g q) : Rule g := fun names q =>
  match acyclic names q with
  | .ok done => .ok done
  | .error why =>
    match iterate names (propose names q) q.code.size {} with
    | some ok => .ok ok
    | none => .error why

end ViveProofs.Ownership.Termination
