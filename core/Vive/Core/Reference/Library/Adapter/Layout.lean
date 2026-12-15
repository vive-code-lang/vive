-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases

/-! A slot layout projects a functional contract to a
    different public frame. The selected worker is checked
    anew against the projected input, exit and output slots. -/
namespace Vive.Core.Reference.Library.Adapter

namespace Layout
inductive Place where
  | vacant
  | input (i : Nat)
  | output (i : Nat)
  | box (place : Place)
  | record (outputs : List Nat)
  | change (place : Place) (path : PlacePath) (borrow : Bool)

def Place.loan (v : Place) := Place.change v {} true
def Place.referent (v : Place) := Place.change v {indirect:=true} false
def Place.field (v : Place) (i : Nat) := Place.change v {fieldsRev:=[i]} false

private def get (v : Option Value) (path : PlacePath) (borrow : Bool) :=
  (readPlace #[v] 0 path).toOption.map (fun x => if borrow then .reference x else x)
private def record (s : Slots) (is : List Nat) := (is.mapM (liveAt s)).toOption.map Value.record
def select (a : Call) : Place → Option Value
  | .vacant => none
  | .input i => a.args[i]!
  | .output i => a.out[i]!
  | .box v => record #[select a v] [0]
  | .record is => record a.out is
  | .change v path loan => get (select a v) path loan

private def changeOp (path : PlacePath) (borrow : Bool) : Op :=
  if borrow then .borrow 0 0 path else .scalar 0 (.project 0 path)
private theorem changed (h : runOp p #[v] m (changeOp path b) = .ok ⟨ok,t,m'⟩) :
    get v path b = t[0]! := by
  unfold get
  cases b <;> cases eq : readPlace #[v] 0 path <;>
    simp only [changeOp,Bool.false_eq_true,↓reduceIte,runOp,scalarResult,eq,
      bind,Except.bind,pure,Except.pure] at h <;> cases h <;> rfl

private theorem moved (s : Slots) (is : List Nat) :
    (is.foldl (fun t i => t.setIfInBounds i none) s).size = s.size := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp [ih]

private theorem packed (hs : 0 < u.size) (h : runOp p u m (.pack 0 is) = .ok ⟨ok,t,m'⟩) :
    record u is = t[0]! := by
  unfold record
  cases found : is.mapM (liveAt u) <;> simp only [runOp,found,bind,Except.bind,pure,Except.pure] at h
  · contradiction
  · cases h
    simp [Except.toOption,getElem!_pos,Array.set!_eq_setIfInBounds,moved,hs]

variable {e : World I W V}
private def choose? (r : Reader e p) (c : Pattern W V) (v : Place) :
    Option {s // ∀ x, select (c.eval (e x)) v=(e x).value s} :=
  match v with
  | .vacant => some ⟨.vacant,fun _ => rfl⟩
  | .input i => some ⟨c.args[i]!,fun x => (e x).read _ _⟩
  | .output i => some ⟨c.out[i]!,fun x => (e x).read _ _⟩
  | .box v => do
    let ⟨s,h⟩ ← choose? r c v
    let f ← r.primitive (.pack 0 [0]) #[s] 0
    return ⟨f.out[0]!,fun x => by
      rw [select,h x,←(e x).read]
      exact packed (by simp) (f.sound x)⟩
  | .record is => do
    if h : 0 < c.out.size then
      let f ← r.primitive (.pack 0 is) c.out 0
      return ⟨f.out[0]!,fun x => by
        rw [select,←(e x).read]
        exact packed (by simpa [Pattern.eval,Env.slots] using h) (f.sound x)⟩
    none
  | .change v path b => do
    let ⟨s,h⟩ ← choose? r c v
    let f ← r.primitive (changeOp path b) #[s] 0
    return ⟨f.out[0]!,fun x => by
      rw [select,h x,←(e x).read]
      exact changed (f.sound x)⟩

def slots (a : Call) (ps : List Place) := (ps.map (select a)).toArray
private def list? (r : Reader e p) (c : Pattern W V) (ps : List Place) :
    Option {t : List (Symbol W V) // ∀ x, ps.map (select (c.eval (e x))) = t.map (e x).value} :=
  match ps with
  | [] => some ⟨[],fun _ => rfl⟩
  | v::vs => do
    let ⟨a,h⟩ ← choose? r c v
    let ⟨l,k⟩ ← list? r c vs
    return ⟨a::l,fun x => by simp only [List.map_cons,h x,k x]⟩
private def pick? (r : Reader e p) (c : Pattern W V) (ps : List Place) :
    Option {t // ∀ x, slots (c.eval (e x)) ps=(e x).slots t} := do
  let ⟨l,h⟩ ← list? r c ps
  return ⟨l.toArray,fun x => by simp only [slots,Env.slots,List.map_toArray,h x]⟩

inductive Status where
  | original
  | tag (v : Place) (value : UInt64)
def Status.get (c : Call) : Status → Bool
  | .original => c.ok
  | .tag v w => match select c v with | some (.word n) => n==w | _ => false
def Status.static? (r : Reader e p) (c : Pattern W V) (s : Status) : Option {b // ∀ x, s.get (c.eval (e x))=b} :=
  match s with
  | .original => some ⟨c.ok,fun _ => rfl⟩
  | .tag v k => do
    let ⟨.word (.lit n),h⟩ ← choose? r c v | none
    return ⟨n==k,fun x => by rw [Status.get,h x]; rfl⟩
end Layout

structure Layout where
  input : List Layout.Place
  status : Layout.Status
  success : List Layout.Place
  refusal : List Layout.Place

def Layout.apply (l : Layout) (x : Call) :=
  let s := l.status.get x
  {x with args := slots x l.input, ok := s, out := slots x (if s then l.success else l.refusal)}
def Layout.template? {e : World I W V} (l : Layout) (r : Reader e p) (c : Pattern W V) :
    Option {t : Pattern W V // ∀ x, t.eval (e x)=l.apply (c.eval (e x))} := do
  let ⟨s,h⟩ ← l.status.static? r c
  let ⟨a,ha⟩ ← pick? r c l.input
  let ⟨b,hb⟩ ← pick? r c (if s then l.success else l.refusal)
  return ⟨⟨a,s,b,c.final⟩,fun x => by simp only [apply,h x,ha x,hb x]; rfl⟩
def Layout.spec (l : Layout) (s : I → Call) := l.apply ∘ s

variable {s : I → Call} [DecidableEq W] [DecidableEq V]
def Family.project? (c : Family s K W V p) (l : Layout) (q : CheckedProc) :
    Option (Implementation (l.spec s) p q) :=
  c.inspect? l.apply (fun k => l.template? (c.reader k) (c.pattern k)) q

def Cases.project? (c : Cases s K W V p) (l : Layout) (q : CheckedProc) :
    Option (Implementation (l.spec s) p q) :=
  c.family.project? l q

end Vive.Core.Reference.Library.Adapter
