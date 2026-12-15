-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Calls.Runs
import ViveProofs.Parser.Layout.Calls.Statement

/-! A shorthand argument is a supported head followed by its
    maximal contiguous selectors. The list ends at its continuation
    or the row boundary. Commas use the following argument's site. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical.Calls

def slice (ts : Array Token) (i j : Nat) := (ts.extract i j).toList

theorem slice_join (ab : a≤b) (bc : b≤c) : slice ts a b ++ slice ts b c = slice ts a c := by
  simpa only [slice,Nat.min_eq_left ab,Nat.max_eq_right bc,Array.toList_append] using
    congrArg Array.toList (Array.extract_append_extract (as:=ts) (i:=a) (j:=b) (k:=c))

def segment (ts : Array Token) (comma : Bool) (i j : Nat) :=
  (if comma then [ts[i]!.toSite.delimiter ","] else []) ++ slice ts i j

def Atom (ts : Array Token) (i : Nat) :=
  Symbol ts i ∨ ts[i]!.text.front.isDigit ∨ ts[i]!.text = ".." ∨ ts[i]!.text = "::" ∨ Vive.Core.ByteLiterals.quoted ts[i]!.text ∨
    (ts[i]!.text = "&" ∧ i+1 < ts.size ∧ adjacent ts (i+1) ∧ Symbol ts (i+1))

theorem atom_iff : atom ts i ↔ Atom ts i := by simp [atom,Atom,symbol_iff,or_assoc,and_assoc]

inductive Args (ts : Array Token) (limit : Nat) (call : Bool) : Bool → Nat → Nat → List Token → Prop where
  | last : Args ts limit call comma limit limit []
  | boundary (lt : i < limit) (done : (call && suffix ts[i]!.text)) : Args ts limit call comma i i []
  | more (lt : i < limit) (keep : ¬(call && suffix ts[i]!.text) = true) (valid : Atom ts i)
      (run : Run limit (attachedOperand ts call i) (i+1) j) (tail : Args ts limit call true j stop xs) :
      Args ts limit call comma i stop (segment ts comma i j ++ xs)

theorem Args.bounds (h : Args ts limit call comma i j out) : i ≤ j ∧ j ≤ limit := by
  induction h with
  | last => exact ⟨by omega,by omega⟩
  | boundary => exact ⟨by omega,by omega⟩
  | more _ _ _ run _ ih => have := run.start; omega

theorem Args.stop (h : Args ts limit call comma i j out) : j = limit ∨ (call && suffix ts[j]!.text) = true := by
  induction h with
  | last => exact .inl rfl
  | boundary _ end_ => exact .inr end_
  | more _ _ _ _ _ ih => exact ih

private def extend (ts : Array Token) (i j : Nat) (out : Array Token) :=
  (if out.isEmpty then out else out.push (ts[i]!.toSite.delimiter ",")) ++ ts.extract i j

private theorem added : (extend ts i j out).toList = out.toList ++ segment ts (!out.isEmpty) i j := by
  unfold extend segment slice
  cases out.isEmpty <;> simp [List.append_assoc]

private theorem present (step : i < j) (within : j ≤ ts.size) : (extend ts i j out).isEmpty = false := by
  have length : 0 < (extend ts i j out).size := by simp [extend]; omega
  apply Array.isEmpty_eq_false_iff.mpr
  intro no
  simp [no] at length

private theorem decoded (fit : i ≤ limit) (bound : limit ≤ ts.size)
    (ok : arguments ts limit i acc call = some (stop,out)) :
    ∃ xs, Args ts limit call (!acc.isEmpty) i stop xs ∧ out.toList = acc.toList ++ xs := by
  rw [arguments] at ok
  split at ok
  · rename_i current
    dsimp only at ok
    split at ok
    · rename_i mark
      cases ok
      exact ⟨[],.boundary current mark,by simp⟩
    · rename_i no
      split at ok
      · rename_i yes
        let j := through limit (attachedOperand ts call i) (i+1)
        have ran : Run limit (attachedOperand ts call i) (i+1) j := (through_iff current).mp rfl
        have progress := ran.start
        have stop_ := ran.bound
        change arguments ts limit j (extend ts i j acc) call = some _ at ok
        obtain ⟨xs,tail,spelled⟩ := decoded stop_ bound ok
        rw [present progress (by omega)] at tail
        refine ⟨_,.more current no (atom_iff.mp yes) ran tail,?_⟩
        simpa [added,List.append_assoc] using spelled
      · cases ok
  · have eq : i=limit := by omega
    subst i
    cases ok
    exact ⟨[],.last,by simp⟩
termination_by limit-i

private theorem encoded (args : Args ts limit call comma i stop xs) (bound : limit ≤ ts.size)
    (acc : Array Token) (initial : comma = !acc.isEmpty) :
    arguments ts limit i acc call = some (stop,(acc.toList ++ xs).toArray) := by
  induction args generalizing acc with
  | last => rw [arguments,if_neg (by omega)]; simp
  | boundary lt end_ => rw [arguments,if_pos lt]; simp [end_]
  | @more i j stop xs comma lt plain valid run _ ih =>
    rw [arguments,if_pos lt]
    dsimp only
    rw [if_neg plain,if_pos (atom_iff.mpr valid),(through_iff lt).mpr run]
    change arguments ts limit j (extend ts i j acc) call = _
    have nonempty : (extend ts i j acc).isEmpty = false := present run.start (Nat.le_trans run.bound bound)
    rw [ih _ (by simp [nonempty])]
    rw [added,initial,List.append_assoc]

theorem arguments_iff (fit : i ≤ limit) (bound : limit ≤ ts.size) :
    arguments ts limit i acc call = some (stop,out) ↔
      ∃ xs, Args ts limit call (!acc.isEmpty) i stop xs ∧ out.toList = acc.toList ++ xs := by
  refine ⟨decoded fit bound,?_⟩
  rintro ⟨xs,args,h⟩
  rw [encoded args bound acc rfl,←h]

structure Listed (ts : Array Token) (lo hi : Nat) (ins : Insert) : Prop where
  head : ∃ start, Start ts hi lo start ∧ ListHead ts start hi ins.toGroup
  leaf : ins.call → statement ts lo hi = lo → hi+1 < ts.size → ts[hi]!.column ≤ ts[lo]!.column
  args : Args ts ins.limit ins.call false ins.first ins.stop ins.args.toList

theorem Listed.first (h : Listed ts lo hi ins) : ListHead ts (statement ts lo hi) hi ins.toGroup := by
  obtain ⟨start,here,first⟩ := h.head
  rwa [statement_iff.mpr here]

theorem inspect_iff (fit : i ≤ limit) (bound : limit ≤ ts.size) : inspect ts i limit = some ins ↔ Listed ts i limit ins := by
  have head : Start ts limit i (statement ts i limit) := statement_iff.mp rfl
  have here : statement ts i limit ≤ limit := by have := head.bounds; omega
  constructor
  · intro h
    unfold inspect at h
    cases f : group? ts (statement ts i limit) limit with
    | none => simp [f] at h
    | some g =>
      have found := (group_iff here).mp f
      cases got : arguments ts g.limit g.first #[] g.call with
      | none => simp [f,got] at h
      | some pair =>
        obtain ⟨stop,out⟩ := pair
        obtain ⟨xs,args,spelling⟩ :=
          (arguments_iff (Nat.le_of_lt found.bounds.2.1) (Nat.le_trans found.bounds.2.2 bound)).mp got
        have eq : out.toList = xs := spelling
        rw [←eq] at args
        simp [f,got,guard] at h
        split at h
        · rename_i ok
          cases Option.some.inj h
          refine ⟨⟨_,head,found⟩,?_,args⟩
          intro call start live
          change g.call = true at call
          simpa [call,start,Nat.not_le.mpr live] using ok
        · contradiction
  · intro c
    have first := (group_iff here).mpr c.first
    have args := encoded c.args (Nat.le_trans c.first.bounds.2.2 bound) #[] rfl
    simp [inspect,first,args,guard]
    split
    · rfl
    · rename_i denied
      simp at denied
      exact False.elim (Nat.not_le.mpr denied.2 (c.leaf denied.1.1.1 denied.1.1.2 denied.1.2))

private theorem start_arg (args : Args ts limit call comma i j xs) (inside : i < limit)
    (first : (call && suffix ts[i]!.text) = false) : i < j := by
  cases args with
  | last => omega
  | boundary _ end_ => rw [first] at end_; contradiction
  | more _ _ _ run tail => have := run.start; have := tail.bounds.1; omega

theorem Listed.bounds (c : Listed ts lo hi ins) : lo ≤ ins.first ∧ ins.first < ins.stop ∧ ins.stop ≤ hi := by
  obtain ⟨after,inside,limit⟩ := c.first.bounds
  exact ⟨Nat.le_trans (statement_iff.mp rfl).bounds.1 after, start_arg c.args inside c.first.initial,
    Nat.le_trans c.args.bounds.2 limit⟩

end ViveProofs.Parser.Layout.Calls
