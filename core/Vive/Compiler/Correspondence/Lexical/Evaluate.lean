-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.ReplayTasks
import Vive.Compiler.Correspondence.Lexical.Signed

/-! Evaluate the lexical tree with symbolic inputs. A successful derivation
    determines the value or refusal for every concrete input that takes
    the supplied path. The source evaluation can discard a subtree on
    a known short-circuit edge. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.IR

def Scope.eval (v : Inputs) (vars : Scope Terms) : Scope := vars.mapValues (Terms.eval v)

def selectValue (f : Facts) (p : Test) (yes no : Term) :
    {t : Term // Fact f fun v => t.eval v = if p.holds v then yes.eval v else no.eval v} :=
  match f.decide? p with
  | some ⟨true,h⟩ => ⟨yes,fun v hv => by simp [h v hv]⟩
  | some ⟨false,h⟩ => ⟨no,fun v hv => by simp [h v hv]⟩
  | none => ⟨.choose p yes no,fun _ _ => Term.eval_choose ..⟩

private def compare (f : Facts) (signed : Bool) (r : WordRelation) (x y : Term) :
    Symbolic f fun v => some (comparison signed r (x.eval v) (y.eval v)) :=
  let val := selectValue f (.ofRelation signed r x y) (.lit 1) (.lit 0)
  ⟨some val.val, fun v hv => by simp [val.property v hv,Term.eval,Test.compares]⟩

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

private def merge (f : Facts) (test : Term) : (a b : Terms) →
    Option {z : Terms // Fact f fun v => z.eval v = if test.eval v = 1 then a.eval v else b.eval v}
  | [],[] => some ⟨[],fun _ _ => by simp⟩
  | x::xs,y::ys => do
    let p := selectBool f test x y
    let q ← merge f test xs ys
    return ⟨p.val::q.val,fun v hv => by
      simp only [Terms.eval,List.map_cons,p.property v hv]
      rw [show List.map _ q.val = _ from q.property v hv]
      split <;> rfl⟩
  | _,_ => none

private def admit (f : Facts) (d : Shape) (t : Terms) :
    Option (Shown.Value f (fun v => .done (if d.contains (t.eval v) then some (t.eval v) else none)) rs) := do
  let b ← d.admits? f t
  match b with
  | ⟨true,p⟩ => some (.finish (some t) fun v hv => by simp [p v hv,optional])
  | ⟨false,p⟩ => some (.finish none fun v hv => by simp [p v hv,optional])

private def propagate? (f : Facts) (p : Propagation) (ts : Terms) :
    Option (Shown.Value f (fun v => p.apply (ts.eval v)) rs) :=
  match ts with
  | [] => some (.finish none fun _ _ => rfl)
  | tag::xs => do
    match ← zero? f tag with
    | ⟨true,h⟩ =>
      return ⟨.done (some (xs.take p.source.width)) rs,fun v hv => by
        simp [Propagation.apply,Terms.eval,h v hv,View.map,optional]⟩
    | ⟨false,h⟩ =>
      match ← truth? f tag with
      | ⟨true,r⟩ =>
        return ⟨.early (p.repack (.lit 1) (.lit 0) xs),fun v hv => by
          simp [Propagation.apply,Terms.eval,h v hv,r v hv,View.map,Packet.pack,Propagation.repack,Term.eval]⟩
      | ⟨false,r⟩ =>
        return ⟨.done none rs,fun v hv => by simp [Propagation.apply,Terms.eval,r v hv,h v hv,View.map,optional]⟩

private def choose? {y n : Inputs → Computation (Option Packet)} (f : Facts) (test : Term)
    (yes : Unit → Option (Shown.Value f y rs)) (no : Unit → Option (Shown.Value f n rs)) :
    Option (Shown.Value f (fun v => if test.eval v = 1 then y v else n v) rs) := do
  match truth? f test with
  | some ⟨true,h⟩ =>
    let ⟨w,hw⟩ ← yes ()
    return ⟨w,fun v hv => by simp [h v hv,hw v hv]⟩
  | some ⟨false,h⟩ =>
    let ⟨w,hw⟩ ← no ()
    return ⟨w,fun v hv => by simp [h v hv,hw v hv]⟩
  | none =>
    match ← yes (), ← no () with
    | ⟨.early a,hy⟩, ⟨.early b,hn⟩ =>
      let val ← merge f test a b
      return ⟨.early val.val,fun v hv => by
        have := val.property v hv
        unfold Terms.eval at this
        by_cases h : test.eval v = 1 <;> simp [h,hy v hv,hn v hv,View.map,this]⟩
    | ⟨.done none a,hy⟩, ⟨.done none b,hn⟩ =>
      if eq : a = b then
        return ⟨.done none b,fun v hv => by by_cases h : test.eval v = 1 <;> simp [h,hy v hv,hn v hv,eq]⟩
      none
    | ⟨.done (some a) left,hy⟩, ⟨.done (some b) right,hn⟩ =>
      if eq : left = right then
        let val ← merge f test a b
        return ⟨.done (some val.val) right,fun v hv => by
          by_cases h : test.eval v = 1 <;> simp [h,hy v hv,hn v hv,eq,View.map,optional,val.property v hv]⟩
      none
    | _, _ => none

private def wordForm? (f : Facts) (op : WordForm) (xs : Terms) :
    Option (Shown.Value f (fun v => .done (op.eval (xs.eval v))) rs) :=
  match op,xs with
  | .count side,[t] => some (.finish (some [.count side t]) (fun _ _ => rfl))
  | .select cmp,[a,b,x,y] =>
    let z := selectValue f (.ofCmp cmp a b) x y
    some (.finish (some [z.val]) (fun v hv => by
      simp [WordForm.eval,Terms.eval,optional,z.property v hv,Test.holds_cmp]))
  | _,_ => none

mutual

def Scalar.symbolicValue (f : Facts) (vars : Scope Terms) (rs : Replies) :
    (e : Scalar) → Option (Shown.Value f (fun v => e.value (vars.eval v)) rs)
  | .lit w => some (.finish (some [.lit w]) fun _ _ => rfl)
  | .var name => some (.finish (vars.lookup name) fun _ _ => Scope.lookup_map _ vars name)
  | .restrict d arg =>
    Shown.thenSome? (k := fun _ w => .done (if d.contains w then some w else none)) (arg.symbolicValue f vars rs)
      fun t _ => admit f d t
  | .binary op a b signed =>
    Shown.thenSome? (k := fun v x => (b.eval (vars.eval v)).thenSome fun y => .done (Packet.atom (operation signed op x y)))
      (Shown.asWord? (a.symbolicValue f vars rs)) fun x rest =>
      Shown.thenSome? (k := fun v y => .done (Packet.atom (operation signed op (x.eval v) y)))
        (Shown.asWord? (b.symbolicValue f vars rest)) fun y _ => (operation? f signed op x y).map Shown.atom
  | .compare r a b signed =>
    Shown.thenSome? (k := fun v x => (b.eval (vars.eval v)).thenSome fun y => .done (some [comparison signed r x y]))
      (Shown.asWord? (a.symbolicValue f vars rs)) fun x rest =>
      Shown.thenSome? (k := fun v y => .done (some [comparison signed r (x.eval v) y]))
        (Shown.asWord? (b.symbolicValue f vars rest)) fun y _ => some (.atom (Lexical.compare f signed r x y))
  | .choose test a b =>
    Shown.thenSome? (k := fun v x => if x = 1 then a.value (vars.eval v) else b.value (vars.eval v))
      (Shown.asWord? (test.symbolicValue f vars rs)) fun t rest =>
      choose? f t (fun _ => a.symbolicValue f vars rest) (fun _ => b.symbolicValue f vars rest)
  | .wordOp op a b =>
    Shown.thenSome? (k := fun v x => (b.eval (vars.eval v)).thenSome fun y => .done (some [op.eval x y]))
      (Shown.asWord? (a.symbolicValue f vars rs)) fun x rest =>
      Shown.thenSome? (k := fun v y => .done (some [op.eval (x.eval v) y]))
        (Shown.asWord? (b.symbolicValue f vars rest)) fun y _ =>
        some (.finish (some [Term.binary op x y]) fun _ _ => by simp [optional,Terms.eval])
  | .isolated args body =>
    Shown.thenSome? (k := fun _ w => body.value [(.actuals,w)]) (args.symbolicValue f vars rs)
      fun w rest => body.symbolicValue f [(.actuals,w)] rest
  | .recover key expr yes no =>
    Shown.bind? (k := fun v w => match w with | none => no.value (vars.eval v) | some t => yes.value ((key,t)::vars.eval v))
      (expr.symbolicValue f vars rs) fun result rest =>
      match result with
      | none => no.symbolicValue f vars rest
      | some xs => yes.symbolicValue f ((key,xs)::vars) rest
  | .queued g n back child =>
    Shown.queue? g n rs (back.symbolicValue f vars ·) (child.symbolicValue f vars ·)
  | .invoke n args =>
    Shown.thenSome? (k := fun _ xs => .ask n xs .done)
      (Scalar.symbols f vars rs args) fun xs rest => some (.ask n xs rest)
  | .form op args =>
    Shown.thenSome? (k := fun _ values => .done (op.eval values)) (Scalar.symbols f vars rs args) fun xs _ => wordForm? f op xs
  | .tuple args => Scalar.symbols f vars rs args
  | .variant tag cap args =>
    Shown.thenSome? (k := fun _ xs => .done (some (Packet.pack cap tag.toUInt64 0 xs)))
      (Scalar.symbols f vars rs args) fun xs _ =>
      some (.finish (some (Packet.pack cap (.lit tag.toUInt64) (.lit 0) xs))
        fun _ _ => by simp [optional,Packet.pack,Terms.eval,Term.eval])
  | .propagate p arg =>
    Shown.thenSome? (k := fun _ x => p.apply x) (arg.symbolicValue f vars rs) fun t _ => propagate? f p t
  | .project p arg =>
    Shown.thenSome? (k := fun _ x => .done (some (p.get x))) (arg.symbolicValue f vars rs)
      fun x _ => some (.finish (some (p.get x)) fun _ _ => by simp [optional,Terms.eval])
  | .update p arg rhs =>
    Shown.thenSome? (k := fun v x => (rhs.value (vars.eval v)).thenSome fun r => .done (some (p.set x r)))
      (arg.symbolicValue f vars rs) fun x rest =>
      Shown.thenSome? (k := fun v r => .done (some (p.set (x.eval v) r))) (rhs.symbolicValue f vars rest)
        fun y _ => some (.finish (some (p.set x y)) fun _ _ => by simp [optional,Terms.eval])
  | .withVar k x b =>
    Shown.thenSome? (k := fun v w => b.value ((k,w)::vars.eval v)) (x.symbolicValue f vars rs)
      fun w rest => b.symbolicValue f ((k,w)::vars) rest
  | .refuse => some (.finish none fun _ _ => rfl)

def Scalar.symbols (f : Facts) (vars : Scope Terms) (rs : Replies) :
    (args : List Scalar) → Option (Shown.Value f (fun v => Scalar.operands (vars.eval v) args) rs)
  | [] => some (.finish (some []) fun _ _ => rfl)
  | a :: args =>
    Shown.thenSome? (k := fun v x => (Scalar.operands (vars.eval v) args).thenSome fun xs => .done (some (x++xs)))
      (a.symbolicValue f vars rs) fun x rest =>
      Shown.thenSome? (k := fun v xs => .done (some (x.eval v ++ xs))) (Scalar.symbols f vars rest args)
        fun xs _ => some (.finish (some (x++xs)) fun _ _ => by simp [optional,Terms.eval])

end

def Scalar.symbolic (f : Facts) (vars : Scope Terms) (rs : Replies) (e : Scalar) :=
  Shown.asWord? (e.symbolicValue f vars rs)

end Vive.Compiler.Correspondence.Lexical
