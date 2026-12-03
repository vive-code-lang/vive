-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Target

/-! A fresh symbolic input names the next response. Shifting every
    earlier reference preserves its interpretation under the extended
    valuation, including replies captured in nested operands. -/
namespace Vive.Compiler.Correspondence.Lexical
def Inputs.prepend (v : Inputs) (xs : Packet) : Inputs := fun i =>
  if h : i < xs.length then xs[i] else v (i-xs.length)

def Valuation.prepend (v : Valuation) (xs : Packet) : Valuation := ⟨v.words.prepend xs,v.roots⟩

def Term.shift (n : Nat) : Term → Term
  | .lit x => .lit x
  | .input i => .input (n+i)
  | .count side x => .count side (x.shift n)
  | .bin op a b => .bin op (a.shift n) (b.shift n)
  | .quotient rem a b => .quotient rem (a.shift n) (b.shift n)
  | .select r a b x y => .select r (a.shift n) (b.shift n) (x.shift n) (y.shift n)

@[simp] theorem Term.eval_shift (t : Term) (v : Inputs) (ws : Packet) :
    (t.shift ws.length).eval (v.prepend ws) = t.eval v := by
  induction t <;> simp [shift,eval,Inputs.prepend, *]
  split <;> first | omega | (congr 1; omega)

def Terms.shift (n : Nat) (xs : Terms) : Terms := xs.map (Term.shift n)

@[simp] theorem Terms.eval_shift (ts : Terms) (v : Inputs) (ws : Packet) :
    (ts.shift ws.length).eval (v.prepend ws) = ts.eval v := by
  simp [shift,eval,Function.comp_def]

def Measures.shift (ms : Measures) (n : Nat) : Measures := ms.map fun (x,t) => (x,t.shift n)

theorem Measures.shift_valid {ms : Measures} (h : ms.valid v) : (ms.shift ws.length).valid (v.prepend ws) := by
  intro x mem
  obtain ⟨⟨n,t⟩,keep,rfl⟩ := List.mem_map.mp mem
  obtain ⟨d,seen,eq⟩ := h (n,t) keep
  exact ⟨d,seen,by simpa [Valuation.prepend] using eq⟩

def Test.shift (n : Nat) (t : Test) := Test.mk t.relation (t.left.shift n) (t.right.shift n)

theorem Facts.shift {f : Facts} (h : f.holds v) : Tests.hold (f.rules.map (Test.shift ws.length)) (v.prepend ws) := by
  intro t hit
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
  simpa [Test.shift,Test.holds] using h x hx

def Cell.shift (n : Nat) : Cell → Cell
  | .unknown => .unknown
  | .vacant => .vacant
  | .word t => .word (t.shift n)
  | .borrow name k => .borrow name k
  | .piece name x y => .piece name (x.shift n) (y.shift n)
  | .slice name x y => .slice name (x.shift n) (y.shift n)

theorem Cell.shift_holds {c : Cell} (h : c.holds v slot) : (c.shift ws.length).holds (v.prepend ws) slot := by
  cases c <;> simp_all [shift,holds,Valuation.prepend]

structure Journal where
  vars : Scope Terms
  replies : Replies := []

def Journal.resume (j : Journal) (f : Scope → Computation α) (v : Inputs) :=
  (f (j.vars.eval v)).resume (j.replies.values v)

def Terms.fresh (width : Nat) : Terms := (List.range width).map Term.input

@[simp] theorem Terms.eval_fresh (v : Inputs) (ws : Packet) :
    (fresh ws.length).eval (v.prepend ws) = ws := by
  apply List.ext_getElem (by simp [fresh])
  intro i hi hw
  simp [eval,fresh,Term.eval,Inputs.prepend,hw]

def Journal.reply (j : Journal) (width : Option Nat) : Journal :=
  let n := width.getD 0
  ⟨j.vars.mapValues (Terms.shift n),j.replies.map (Option.map (Terms.shift n)) ++ [width.map Terms.fresh]⟩

def Inputs.next (v : Inputs) (r : Option Packet) := v.prepend (r.getD [])

def Valuation.next (v : Valuation) (r : Option Packet) := v.prepend (r.getD [])

@[simp] theorem Journal.vars_reply (j : Journal) (r : Option Packet) :
    (j.reply (r.map List.length)).vars.eval (v.next r) = j.vars.eval v := by
  have : (r.map List.length).getD 0 = (r.getD []).length := by cases r <;> rfl
  simp [reply,Scope.eval,Scope.mapValues,Inputs.next,Function.comp_def,this]

private theorem values_shift (xs : Replies) (ws : Packet) :
    Replies.values (v.prepend ws) (xs.map (Option.map (Terms.shift ws.length))) = Replies.values v xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [Replies.values] at * <;> exact ih

@[simp] theorem Journal.replies_reply (j : Journal) (r : Option Packet) :
    (j.reply (r.map List.length)).replies.values (v.next r) = j.replies.values v ++ [r] := by
  have eq : (r.map List.length).getD 0 = (r.getD []).length := by cases r <;> rfl
  simp only [reply,Replies.values,Inputs.next,List.map_append,List.map_cons,List.map_nil,eq]
  rw [show List.map (Option.map (Terms.eval (v.prepend (r.getD [])))) _ = _ from values_shift j.replies _]
  cases r <;> simp

theorem Journal.respond {j : Journal} (pending : j.resume f v = .ask name args k) (r : Option Packet) :
    (j.reply (r.map List.length)).resume f (v.next r) = k r := by
  simp only [resume,vars_reply,replies_reply,Computation.resume_append]
  rw [show (f (j.vars.eval v)).resume _ = _ from pending]
  simp [Computation.resume]

end Vive.Compiler.Correspondence.Lexical
