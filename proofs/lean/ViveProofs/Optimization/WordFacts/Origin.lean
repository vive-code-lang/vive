-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Guards

/-! Concrete word values acquired at entry, a definition, or a parameter of a control-flow join. -/
namespace ViveProofs.Optimization.WordFacts
open Vive.Core SSA SSA.WordFacts

abbrev Values := SSA.Value → UInt64 → Prop
abbrev Words := Word → UInt64 → Prop
abbrev WordOp := Operation Binding Word

def Reads (values : Values) : Words
  | .use v,x => values v x
  | .literal n,x => x = n
  | .load _,_ => True

/-- All reads in the select happen in one state. Origin evidence spans
    every lap, so relate repeated operands for this instruction alone. -/
def Picked (read : Words) (a b v : Word) (x y z : UInt64) :=
  read v z ∧ (v = a → z = x) ∧ (v = b → z = y)

def Calculates (read : Words) (dst : Nat) (op : WordOp) (z : UInt64) : Prop :=
  match op with
  | .set _ w => read w z
  | .countZeros side _ a => ∃ x, read a x ∧ z = side.count x
  | .scalar _ (.wordOfOctet _) => z ≤ 255
  | .scalar _ (.integer f _ _) => f.transfersToWord true → z ≤ f.src.upper.toNat.toUInt64
  | .divmod q _ a b => ∃ x y, read a x ∧ read b y ∧ 0 < y ∧ z = if dst == q.home then x/y else x%y
  | .bin f _ a b => ∃ x y, read a x ∧ read b y ∧ z = f.eval x y
  | .select f _ a b u v => ∃ x y, read a x ∧ read b y ∧ Picked read a b (if f.eval x y then u else v) x y z
  | .byteLoad _ _ _ l | .octetLoad _ _ _ l => z ≤ l.maxValue
  | _ => True

def Evidence (c : Context) (values : Values) (key : SSA.Value) (x : UInt64) : Prop :=
  match key with
  | .literal n => x = n
  | .input i => ∀ n, c.formals[i]?.join = some n → x = n
  | .param .. => ∀ p, c.params[key]? = some p →
      ∃ e v, (e,v) ∈ p.incoming ∧ values v x ∧ Guarded c e v x
  | .result pc dst true => ∀ op y n, c.p.graph.sites[pc]!.instruction = .step op y n →
      Calculates (Reads values) dst op x
  | _ => True

private theorem reads_mono {a b : Values} (h : ∀ v x, a v x → b v x) (read : Reads a w x) : Reads b w x := by
  cases w <;> first | exact read | exact h _ _ read

theorem calculates_mono {a b : Words} (h : ∀ w x, a w x → b w x)
    (calc_ : Calculates a i op z) : Calculates b i op z := by
  unfold Calculates at *
  split at calc_ <;> first | exact calc_ | exact h _ _ calc_ | skip
  · obtain ⟨x,src,eq⟩ := calc_
    exact ⟨x,h _ _ src,eq⟩
  all_goals
    obtain ⟨x,y,l,r,res⟩ := calc_
    exact ⟨x,y,h _ _ l,h _ _ r,by first | exact res | exact ⟨h _ _ res.1,res.2⟩⟩

theorem evidence_mono {a b : Values} (h : ∀ v x, a v x → b v x)
    (given : Evidence c a v x) : Evidence c b v x := by
  unfold Evidence at *
  split at given <;> try exact given
  · intro par hit
    obtain ⟨e,w,found,src,took⟩ := given par hit
    exact ⟨e,w,found,h _ _ src,took⟩
  · intro op y n at_
    exact calculates_mono (fun _ _ => reads_mono h) (given op y n at_)

/-- A dynamic instance of the definition has this value. The premises
of its defining operation or chosen join edge refer to earlier instances.
A key can have many instances as execution revisits a loop. -/
inductive Origin (c : Context) : Values where
  | produced (previous : Values) (rule : Evidence c previous v x)
      (history : ∀ k u, previous k u → Origin c k u) : Origin c v x

theorem Origin.cause (h : Origin c v x) : Evidence c (Origin c) v x := by
  obtain ⟨_,ev,previous⟩ := h
  exact evidence_mono previous ev

theorem Origin.create (h : Evidence c (Origin c) v x) : Origin c v x :=
  .produced _ h (fun _ _ ev => ev)

def Covers (set : UInt64 → Prop) (fact : Known) := ∀ x, set x → Matches fact x
def Accurate (c : Context) (s : Cache) := ∀ (v : SSA.Value) f, s[v]? = some f → Covers (Origin c v) f

theorem Accurate.empty : Accurate c {} := by simp [Accurate]

theorem Accurate.put (acc : Accurate c s) (fact : Covers (Origin c v) f) : Accurate c (s.insert v f) := by
  intro u t hit
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · rename_i same
    cases beq_iff_eq.mp same
    cases hit
    exact fact
  · exact acc _ _ hit

theorem anything : Covers p {} := fun x _ => unknown x

theorem one : Covers (fun x => x = n) (literal n) := fun _ h => h ▸ exact_value n

theorem narrow : Covers (fun x => x ≤ n) (interval 0 n) := fun _ h => within UInt64.zero_le h

end ViveProofs.Optimization.WordFacts
