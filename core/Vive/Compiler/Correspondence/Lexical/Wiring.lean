-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Slices
import Vive.Compiler.Correspondence.Lexical.Geometry

/-! The source signature accounts for each physical input in order.
    A view operand supplies the root descriptor or the child determined
    by the preceding endpoint and length checks. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Borrowed (Actuals Formals)

private def unprojected (ws : List CallWindow) (j : Nat) : Result (PLift (Windows.plain ws j)) :=
  if h : Windows.plain ws j then .ok ⟨h⟩ else .error "unexpected projected argument"

private def projected (ws : List CallWindow) (j : Nat) :
    Result {w // w ∈ ws ∧ w.position = j ∧ ∀ q ∈ ws, q.position = j → q = w} := do
  let some w := ws.find? (·.position == j) | throw "missing projected argument"
  if h : w ∈ ws ∧ w.position = j ∧ ∀ q ∈ ws, q.position = j → q = w then return ⟨w,h⟩
  throw "duplicate projection"

private def projectedHead (s : State) (ws : List CallWindow) (j i : Nat) (k : Medium) (root : String) (lo hi : Term) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → ∃ d actual, d.medium = k ∧ Borrow.Equivalent d actual ∧ Windows.tie slots ws j i (.view actual) ∧
      ∀ rest, Loan.take v.roots ⟨root,true⟩ (lo.eval v::hi.eval v::rest) = some (d,rest))) := do
  match k with
  | .bytes =>
    if plain : Windows.plain ws j then
      let held ← Subregion.present s root i lo hi
      return ⟨fun hv => by
        obtain ⟨b,d,see,part,loc⟩ := held.down hv
        obtain ⟨canonical,sel,related⟩ := part.window
        exact ⟨.bytes canonical,.bytes d,rfl,related,Windows.direct plain loc,by
          simp [Loan.take,see,Nat.not_lt.mpr part.order,Borrow.slice,sel]⟩⟩
    let ⟨w,meta⟩ ← projected ws j
    let head ← s.byteWindow root i lo hi w
    return ⟨fun hv => by
      obtain ⟨b,d,see,le,window_,read,slice⟩ := head.down hv
      exact ⟨.bytes d,_,rfl,.same,Windows.window meta.1 meta.2.1 meta.2.2 read slice,by
        simp [Loan.take,see,Nat.not_lt.mpr le,Borrow.slice,window_]⟩⟩
  | .words =>
    let direct ← unprojected ws j
    let head ← s.wordWindow root i lo hi
    return ⟨fun hv => by
      obtain ⟨p,d,see,le,window_,at_⟩ := head.down hv
      exact ⟨.words d,_,rfl,.same,Windows.direct direct.down at_,by
        simp [Loan.take,see,Nat.not_lt.mpr le,Borrow.slice,window_]⟩⟩

def supplies (s : State) (get : Roots → Packet → Option Actuals) (ws : List CallWindow) (j : Nat)
    (ins : List Nat) (values : Terms) :=
  ∀ {v slots width}, s.Valid v slots width →
    ∃ xs ys, get v.roots (values.eval v) = some xs ∧ Borrowed.EquivalentArgs xs ys ∧ Windows.Chain slots ws j ins ys

private def matchInputs (s : State) (ws : List CallWindow) (j : Nat) :
    (fs : Formals) → (loans : List Loan) → (ins : List Nat) → (ts : Terms) →
    Result (PLift (supplies s (fun ctx values => fs.supply ctx loans values) ws j ins ts))
  | [],[],[],[] => .ok ⟨fun _ => ⟨[],[],rfl,.nil,.nil⟩⟩
  | .word::fs,ls,i::ins,t::ts => do
    let direct ← unprojected ws j
    let ⟨x,read⟩ ← s.bank.operand (.reg i)
    let eq ← s.same x t
    let tail ← matchInputs s ws (j+1) fs ls ins ts
    return ⟨fun {v} {slots} _ hv => by
      obtain ⟨xs,ys,ok,same,chain⟩ := tail.down hv
      have present : slots[i]? = some (some (.word (t.eval v))) := by rw [←eq.down v hv.facts]; exact Bank.value hv.bank read
      refine ⟨.word (t.eval v)::xs,_,?_,.word same,.cons (Windows.direct direct.down present) chain⟩
      change (Formals.supply v.roots fs ls (Terms.eval v ts)).map _ = _
      rw [show Formals.supply _ _ _ _ = _ from ok]; rfl⟩
  | .view n k::fs,⟨root,false⟩::ls,i::ins,ts => do
    if fresh : n ∉ Formals.names fs then
      let direct ← unprojected ws j
      let head ← s.checkPort ⟨root,.ofView k,i⟩
      let tail ← matchInputs s ws (j+1) fs ls ins ts
      return ⟨fun {v} {slots} _ hv => by
        obtain ⟨xs,ys,ok,same,chain⟩ := tail.down hv
        obtain ⟨d,see,kind,at_⟩ := head.down hv
        refine ⟨.view d::xs,_,?_,.view .same same,.cons (Windows.direct direct.down at_) chain⟩
        dsimp only at see kind ok
        simp [Formals.supply,Loan.take,see,kind,fresh,ok]⟩
    throw "repeated view name"
  | .view n k::fs,⟨root,true⟩::ls,i::ins,lo::hi::ts => do
    if fresh : n ∉ Formals.names fs then
      let head ← projectedHead s ws j i (.ofView k) root lo hi
      let tail ← matchInputs s ws (j+1) fs ls ins ts
      return ⟨fun {v} _ _ hv => by
        obtain ⟨xs,ys,ok,same,chain⟩ := tail.down hv
        obtain ⟨d,_,kind,match_,tie_,see⟩ := head.down hv
        refine ⟨.view d::xs,_,?_,.view match_ same,.cons tie_ chain⟩
        simp only [Terms.eval] at ok ⊢
        simp [Formals.supply,see,kind,fresh,ok]⟩
    throw "repeated view name"
  | _,_,_,_ => .error "call argument layouts differ"

def givenAt (s : State) (fs : Formals) (key : Request) (ws : List CallWindow) (ins : List Nat) (ts : Terms) :=
  supplies s (fun ctx values => fs.provide ctx key values) ws 0 ins ts

def State.preflight (s : State) (fs : Formals) (key : Request) (ws : List CallWindow) (ins : List Nat) (ts : Terms) :
    Result (PLift (givenAt s fs key ws ins ts)) :=
  match key with
  | .procedure _ loans => matchInputs s ws 0 fs loans ins ts
  | _ => .error "expected a procedure request"

end Vive.Compiler.Correspondence.Lexical
