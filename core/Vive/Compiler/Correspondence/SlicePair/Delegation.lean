-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Semantics

/-! The whole-buffer ranges adapter delegates to the nested form
    with origin zero and the complete resident length. Projecting
    their public replies composes to one logical grant. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference
variable {n : Nat} {x : Input} {oracle : Provider.Oracle σ}

private theorem changeHeader {v w : Option Reference.Value} (h : frame v a y n = frame w a z n) (b : List UInt64) :
    frame v b y n = frame w b z n := by
  simp only [frame,List.cons_append] at h ⊢
  obtain ⟨rfl,cols⟩ := List.cons.inj (List.toArray_inj h)
  rw [List.append_cancel_left cols]

private theorem returned {body : Machine.Stop → Memory → σ → Prop}
    (h : GrantResult body f g (.returned tag slots) m host) :
    ∃ y, g y = slots ∧ body (.returned tag (f y)) m host := by cases h; exact ⟨_,rfl,by assumption⟩

private theorem failed {body : Machine.Stop → Memory → σ → Prop}
    (h : GrantResult body f g (.fault why) m host) : body (.fault why) m host := by cases h; assumption

private theorem flatten {body : Machine.Stop → Memory → σ → Prop} (eq : ∀ y z, g y = g z → h y = h z) :
    GrantResult (GrantResult body f g) g h out m host ↔ GrantResult body f h out m host := by
  constructor
  · intro r; cases r with
    | fault ran => exact .fault (failed ran)
    | returned y ran =>
      obtain ⟨z,same,t⟩ := returned ran
      rw [←eq z y same]
      exact .returned z t
  · intro r; cases r with
    | fault ran => exact .fault (.fault ran)
    | returned y ran => exact .returned y (.returned y ran)

private theorem denied (x : Input) :
    GrantResult (Miss x.direct .rangesChild n ds host) (fun y => y.reply x .ranges n) (fun y => y.out x .ranges n) out m final ↔
      Miss x .ranges n ds host out m final := by
  constructor
  · intro r; cases r with
    | fault miss => obtain ⟨_,_,bad,_⟩ := miss; cases bad
    | returned y miss =>
      obtain ⟨ys,drop,ret,end_⟩ := miss
      obtain ⟨rfl,same⟩ := Machine.Stop.returned.inj ret
      exact ⟨ys,drop,congrArg (Machine.Stop.returned false) (changeHeader same _),end_⟩
  · rintro ⟨ys,drop,rfl,end_⟩
    exact .returned ⟨some x.owner,ys⟩ ⟨ys,drop,rfl,end_⟩

theorem Worker.whole (w : Worker .ranges n p q) (kept : w.preserves)
    (child : Worker .rangesChild n p w.handler) (stable : child.preserves) :
    Invocation p q x (x.args .ranges n) oracle host out m final ↔ Behavior p child.handler x .ranges n oracle host out m final := by
  obtain ⟨grant⟩ := w.grants x (.inl rfl)
  rw [grant.responds kept]
  have same : Invocation p w.handler x (x.dispatch .ranges n) oracle host =
      Behavior p child.handler x.direct .rangesChild n oracle host := by
    funext reply mem h
    exact propext (child.local_ (x:=x.direct) stable (by decide))
  unfold Wrapped
  rw [same]
  unfold Behavior
  have eq := x.delegated
  by_cases ok : x.valid .ranges
  · rw [if_pos ok,if_pos (eq.mpr ok)]
    exact flatten (fun y z h => changeHeader h _)
  · rw [if_neg ok,if_neg (mt eq.mp ok)]
    exact denied x

structure Selected (k : Kind) (n : Nat) (p : Checked) (q : CheckedProc) where
  name : String
  handler : CheckedProc
  found : p.findProc? name = some handler
  ordinary : handler.decl.nativeLeaf = none
  arity : handler.decl.args.length = 1+2*k.roles+n
  windows : handler.decl.childWindows.length = k.roles
  correct : ∀ {σ : Type} (oracle : Provider.Oracle σ) (x : Input) host out m final,
    Invocation p q x (x.args k n) oracle host out m final ↔ Behavior p handler x k n oracle host out m final

private def select (k : Kind) (n : Nat) (p : Checked) (q : CheckedProc) (name : String) (handler : CheckedProc)
    (found : p.findProc? name = some handler) (ordinary : handler.decl.nativeLeaf = none)
    (ok : ∀ {σ : Type} (oracle : Provider.Oracle σ) (x : Input) host out m final,
      Invocation p q x (x.args k n) oracle host out m final ↔ Behavior p handler x k n oracle host out m final) : Option (Selected k n p q) :=
  if h : handler.decl.args.length = 1+2*k.roles+n ∧ handler.decl.childWindows.length = k.roles then some ⟨name,handler,found,ordinary,h.1,h.2,ok⟩ else none

def selected? (p : Checked) (q : CheckedProc) (k : Kind) (n : Nat) : Option (Selected k n p q) := do
  let w ← worker? p q k n
  if ok : w.preserves then
    if h : k = .ranges then
      let c ← worker? p w.handler .rangesChild n
      if s : c.preserves then
        select k n p q c.name c.handler c.found c.ordinary (by subst k; intros; exact w.whole ok c s)
      else none
    else
      select k n p q w.name w.handler w.found w.ordinary (by intros; exact w.local_ ok h)
  else none

end Vive.Compiler.Correspondence.SlicePair
