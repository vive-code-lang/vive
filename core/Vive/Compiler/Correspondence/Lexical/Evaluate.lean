-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Operators

/-! Evaluate the lexical tree with symbolic inputs. A successful derivation
    determines the value or refusal for every concrete input that takes
    the supplied path. The source evaluation can discard a subtree on
    a known short-circuit edge. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.IR

def Scope.eval (v : Inputs) (vars : Scope Term) : Scope := vars.mapValues (Term.eval v)

private def bind? {x : Inputs → Option UInt64} {k : Inputs → UInt64 → Option UInt64}
    (first : Option (Symbolic f x))
    (next : (t : Term) → Option (Symbolic f fun v => k v (t.eval v))) :
    Option (Symbolic f fun v => (x v).bind (k v)) := do
  match ← first with
  | ⟨none, h⟩ => return ⟨none,fun v hv => by simp [h v hv]⟩
  | ⟨some t,h⟩ =>
    let ⟨u,done⟩ ← next t
    return ⟨u,fun v hv => by simp [h v hv,done v hv]⟩

def selectValue (f : Facts) (p : Test) (yes no : Term) :
    {t : Term // Fact f fun v => t.eval v = if p.holds v then yes.eval v else no.eval v} :=
  match f.decide? p with
  | some ⟨true,h⟩ => ⟨yes,fun v hv => by simp [h v hv]⟩
  | some ⟨false,h⟩ => ⟨no,fun v hv => by simp [h v hv]⟩
  | none => ⟨.choose p yes no,fun _ _ => Term.eval_choose ..⟩

private def compare (f : Facts) (r : WordRelation) (x y : Term) :
    Symbolic f fun v => some (boolWord (r.holds (x.eval v).toNat (y.eval v).toNat)) :=
  let val := selectValue f ⟨r,x,y⟩ (.lit 1) (.lit 0)
  ⟨some val.val, fun v hv => by simp [val.property v hv,Test.holds,Term.eval,boolWord]⟩

def truth? (f : Facts) (t : Term) : Option (Decision f fun v => t.eval v = 1) := do
  let d ← f.decide? ⟨.equal,t,.lit 1⟩
  return d.iff fun _ => by simp [Test.holds,Term.eval,WordRelation.holds,←UInt64.toNat_inj]

private theorem negate (x : UInt64) (small : x.toNat ≤ 1) :
    Bin.xor.eval x 1 = if x = 1 then 0 else 1 := by
  have h : x = 0 ∨ x = 1 := by simp only [←UInt64.toNat_inj,UInt64.reduceToNat]; omega
  rcases h with rfl|rfl <;> decide

private def selectBool (f : Facts) (cond x y : Term) :
    {t : Term // Fact f fun v => t.eval v = if cond.eval v = 1 then x.eval v else y.eval v} :=
  let b := Limits.infer f cond
  if h : x = .lit 0 ∧ y = .lit 1 ∧ b.hi ≤ 1 then
    ⟨.binary .xor cond (.lit 1),fun v hv => by
      have small := Nat.le_trans (b.valid hv).2 h.2.2
      simp [Term.eval,h.1,h.2.1,negate _ small]⟩
  else ⟨.choose ⟨.equal,cond,.lit 1⟩ x y,fun _ _ => by
    simp [Term.eval_choose,Test.holds,WordRelation.holds,Term.eval,←UInt64.toNat_inj]⟩

private def choose? {y n : Inputs → Option UInt64} (f : Facts) (test : Term)
    (yes : Unit → Option (Symbolic f y)) (no : Unit → Option (Symbolic f n)) :
    Option (Symbolic f fun v => if test.eval v = 1 then y v else n v) := do
  match truth? f test with
  | some ⟨true,h⟩ =>
    let ⟨w,hw⟩ ← yes ()
    return ⟨w,fun v hv => by simp [h v hv,hw v hv]⟩
  | some ⟨false,h⟩ =>
    let ⟨w,hw⟩ ← no ()
    return ⟨w,fun v hv => by simp [h v hv,hw v hv]⟩
  | none =>
    match ← yes (), ← no () with
    | ⟨none,hy⟩, ⟨none,hn⟩ =>
      return ⟨none,fun v hv => by simp [hy v hv,hn v hv]⟩
    | ⟨some a,hy⟩, ⟨some b,hn⟩ =>
      let val := selectBool f test a b
      return ⟨some val.val,fun v hv => by
        simp [hy v hv,hn v hv,val.property v hv]
        split <;> rfl⟩
    | _, _ => none

def Scalar.symbolic (f : Facts) (vars : Scope Term) :
    (e : Scalar) → Option (Symbolic f fun v => e.eval (vars.eval v))
  | .lit w => some ⟨some (.lit w),fun _ _ => rfl⟩
  | .var name =>
    some ⟨vars.lookup name,fun _ _ => Scope.lookup_map _ vars name⟩
  | .restrict d arg =>
    bind? (k := fun _ w => if d.contains w then some w else none) (arg.symbolic f vars) (restrict? f d)
  | .binary op a b =>
    bind? (k := fun v x => (b.eval (vars.eval v)).bind fun y => Word.applyWord op false x y)
      (a.symbolic f vars) fun x =>
      bind? (k := fun v y => Word.applyWord op false (x.eval v) y) (b.symbolic f vars) (operator? f op x)
  | .compare r a b =>
    bind? (k := fun v x => (b.eval (vars.eval v)).bind fun y => some (boolWord (r.holds x.toNat y.toNat)))
      (a.symbolic f vars) fun x =>
      bind? (k := fun v y => some (boolWord (r.holds (x.eval v).toNat y.toNat)))
        (b.symbolic f vars) fun y => some (Lexical.compare f r x y)
  | .choose test a b =>
    bind? (k := fun v x => if x = 1 then a.eval (vars.eval v) else b.eval (vars.eval v))
      (test.symbolic f vars) fun t => choose? f t (fun _ => a.symbolic f vars) (fun _ => b.symbolic f vars)

end Vive.Compiler.Correspondence.Lexical
