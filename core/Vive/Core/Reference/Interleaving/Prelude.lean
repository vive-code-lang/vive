-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Transfers

/-! Derive the dispatch preconditions from the caller's actual setup. -/
namespace Vive.Core.Reference.Interleaving.Entry

inductive Data where
  | scalar (k : Scalar)
  | product (ks : List Scalar)
  deriving DecidableEq, Inhabited

inductive Values : List Scalar → List Value → Prop where
  | nil : Values [] []
  | cons (head : k.accepts v) (tail : Values ks vs) : Values (k :: ks) (v :: vs)

def Data.accepts : Data → Value → Prop
  | .scalar k, x => k.accepts x
  | .product ks, .record vs => Values ks vs
  | _, _ => False

def Data.field : Data → List Nat → Option Scalar
  | .scalar k, [] => some k
  | .product ks, [i] => ks[i]?
  | _, _ => none

theorem Values.select {i : Nat} (vs : Values ks xs) (atIndex : ks[i]? = some k) :
    ∃ v, xs[i]? = some v ∧ Scalar.accepts k v := by
  induction vs generalizing i with
  | nil => simp at atIndex
  | cons first _ ih =>
    cases i with
    | zero => cases atIndex; exact ⟨_,rfl,first⟩
    | succ i => exact ih atIndex

theorem Data.fields {fs : Fields} {d : Data} (valid : d.accepts x)
    (paths : ∀ f ∈ fs, d.field f.1 = some f.2) : Fields.accepts fs x := by
  intro path k read
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp read
  have ty := paths (path,k) (by simp)
  change d.field path = some k at ty
  unfold field at ty
  split at ty
  · cases ty; exact valid
  · cases x <;> try contradiction
    exact Values.select valid ty
  · contradiction

inductive Shape where
  | empty
  | value (d : Data)
  | reference (d : Data)
  deriving Inhabited, DecidableEq

def Shape.holds : Shape → Option Value → Prop
  | .empty, v => v = none
  | .value d, v => ∃ x, v = some x ∧ d.accepts x
  | .reference d, v => ∃ x, v = some (.reference x) ∧ d.accepts x

abbrev Shapes := Array Shape

structure Fit (row : Shapes) (s : Slots) : Prop where
  size : row.size = s.size
  slot : ∀ i : Nat, row[i]!.holds s[i]!

private theorem Fit.put (h : Fit a s) (i : Nat) (ok : shape.holds value) :
    Fit (a.set! i shape) (s.set! i value) := by
  refine ⟨by simp [Array.set!_eq_setIfInBounds,h.size], fun j => ?_⟩
  have old := h.slot j
  simp only [Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds,h.size] at old ⊢
  split <;> try exact old
  split <;> first | exact ok | rfl

def locals (q : CheckedProc) (a : Shapes) := a ++ Array.replicate q.decl.locals.length Shape.empty

theorem Fit.enter (h : Fit a s) (vacant : q.decl.locals.all (·.byteSource.isNone) = true) :
    Fit (locals q a) (entrySlots q s) := by
  rw [entry_vacant_locals ⟨rfl, vacant⟩]
  unfold locals
  refine ⟨by simp [h.size], fun i => ?_⟩
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append,h.size]
  split
  · simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using h.slot i
  · simp only [Array.getElem?_replicate]
    split <;> rfl

def select (a : Shapes) (xs : List Nat) : Shapes := (xs.map (fun i => a[i]!)).toArray

theorem Fit.gather (h : Fit a s) (xs : List Nat) : Fit (select a xs) ((xs.map (fun i => s[i]!)).toArray) := by
  refine ⟨by simp [select], fun j => ?_⟩
  simp only [select,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map]
  cases xs[j]? with
  | none => rfl
  | some i => simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using h.slot i

def Fits (i : Nat) : Shape → Cell → Prop
  | .empty, .empty => True
  | .value (.scalar k), .scalar t => k = t
  | .value (.product [_]), .boxed j => i = j
  | .value _, .owned j => i = j
  | .reference d, .reference j fs => i = j ∧ ∀ f ∈ fs, d.field f.1 = some f.2
  | _, _ => False

instance (i : Nat) (shape cell) : Decidable (Fits i shape cell) := by
  unfold Fits; split <;> infer_instance

private theorem Fits.capture {shape : Shape} {cell : Cell} (h : Fits i shape cell)
    (ok : shape.holds s[i]!) : cell.holds s s[i]! := by
  unfold Fits at h
  split at h
  · exact ok
  · cases h; exact ok
  · cases h
    obtain ⟨v,hv,terms⟩ := ok
    cases v <;> try contradiction
    cases terms with
    | cons _ rest => cases rest; exact ⟨_,hv,rfl⟩
  · cases h; obtain ⟨v,hv,_⟩ := ok; exact ⟨rfl,by rw [hv]; rfl⟩
  · obtain ⟨rfl,paths⟩ := h
    obtain ⟨v,hv,valid⟩ := ok
    exact ⟨_,hv,rfl,Data.fields valid paths⟩
  · contradiction

def Captures (c : Arm p arm) (a : Shapes) : Prop :=
  let formal := inputs p c.proc
  let picked := select a arm.slots
  formal.size = picked.size ∧ ∀ j : Fin picked.size, Fits j.val picked[j.val]! formal[j.val]!

instance (c : Arm p arm) (a : Shapes) : Decidable (Captures c a) := by unfold Captures; infer_instance

theorem Fit.captures {c : Arm p arm} (h : Fit a s) (ok : Captures c a) :
    Realizes (Interleaving.gather s arm) (inputs p c.proc) (Interleaving.gather s arm) := by
  have actual := h.gather arm.slots
  change Fit _ (Interleaving.gather s arm) at actual
  refine ⟨ok.1.trans actual.size, fun i => ?_⟩
  by_cases inside : i < (select a arm.slots).size
  · exact Fits.capture (ok.2 ⟨i,inside⟩) (actual.slot i)
  · rw [getElem!_neg (inputs p c.proc) i (ok.1.symm ▸ inside),
        getElem!_neg (Interleaving.gather s arm) i (actual.size ▸ inside)]
    rfl

theorem Fit.inputs {c : Certificate p q pc} (h : Fit a s) (left : Captures c.left a) (right : Captures c.right a) :
    Inputs c s m := by
  have apart (i : Nat) v : s[i]! ≠ some (.byteView v) := by
    intro byte
    have used := h.slot i
    rw [byte] at used
    cases kind : a[i]! <;> rw [kind] at used
    · contradiction
    · rename_i d
      obtain ⟨x,eq,value⟩ := used
      cases eq
      cases d <;> try contradiction
      cases ‹Scalar› <;> contradiction
    · obtain ⟨x,eq,_⟩ := used; cases eq
  exact Inputs.ofCaller (fun i v held => (apart i v held).elim)
    (fun i _ x _ _ _ held => (apart i x held).elim) (h.captures left) (h.captures right)

private def layout (p : Checked) : Ty → Option Data
  | .named n params => do
    let r ← p.records.find? (·.name == n)
    guard (r.cases.isEmpty && !r.isHostOwned && !r.isHostView)
    return .product (← (r.fieldsAt params).mapM (fun field => Scalar.ofType field.ty))
  | t => (Scalar.ofType t).map .scalar

def signature (p : Checked) (d : Proc) : Option Shapes := do
  let shapes ← d.args.mapM fun slot =>
    if !slot.live then some Shape.empty else
    match slot.ty with
    | .ref t => (layout p t).map .reference
    | t => (layout p t).map .value
  return shapes.toArray

def Arguments (p : Checked) (d : Proc) (s : Slots) : Prop :=
  ∃ a, signature p d = some a ∧ Fit a s

private def Shape.scalar? : Shape → Option Scalar
  | .value (.scalar k) => some k
  | _ => none

private def word (a : Shapes) : Arg → Bool
  | .lit _ => true
  | .reg i => a[i]! == .value (.scalar .word)

private def cleared (a : Shapes) (xs : List Nat) := xs.foldl (fun row i => row.set! i .empty) a

private theorem Fit.clear (h : Fit a s) (xs : List Nat) : Fit (cleared a xs) (moveArgs s xs) := by
  induction xs generalizing a s with
  | nil => exact h
  | cons i xs ih => exact ih (h.put i (shape := .empty) rfl)

private theorem live (h : s[i]! = some v) : liveAt s i = .ok v := by
  simp only [liveAt,← CallInventory.value_eq_join,h]

private theorem Fit.word (h : Fit a s) (valid : word a x) : ∃ v, readArg s x = .ok v := by
  cases x with
  | lit v => exact ⟨v,rfl⟩
  | reg i =>
    have ok := h.slot i
    rw [show a[i]! = _ from eq_of_beq valid] at ok
    obtain ⟨v,found,typed⟩ := ok
    cases v <;> try contradiction
    rename_i n
    exact ⟨n,by simp [readArg,live found,bind,Except.bind,pure,Except.pure]⟩

private theorem Fit.fields {xs : List Nat} (h : Fit a s) (valid : xs.mapM (fun (i : Nat) => a[i]!.scalar?) = some ks) :
    ∃ vs, xs.mapM (liveAt s) = .ok vs ∧ Values ks vs := by
  induction xs generalizing ks with
  | nil => cases valid; exact ⟨[],rfl,.nil⟩
  | cons i xs ih =>
    simp only [List.mapM_cons,bind,Option.bind] at valid
    split at valid <;> try contradiction
    rename_i k head
    dsimp only at valid
    split at valid <;> try contradiction
    rename_i rest tail
    cases valid
    have value := h.slot i
    have held : a[i]! = .value (.scalar k) := by
      unfold Shape.scalar? at head
      split at head <;> cases head
      assumption
    rw [held] at value
    obtain ⟨x,seen,typed⟩ := value
    obtain ⟨vs,ran,ordered⟩ := ih tail
    exact ⟨x::vs,by simp [List.mapM_cons,live seen,ran,bind,Except.bind,pure,Except.pure],.cons typed ordered⟩

/-- Straight-line caller instructions before a first dispatch. Refusable
    conversions keep the unmodified frame on their early exit. -/
inductive Setup (a : Shapes) : Op → Shapes → Bool → Prop where
  | set (arg : word a x) : Setup a (.set d x) (a.set! d (.value (.scalar .word))) false
  | bin (left : word a x) (right : word a y) :
      Setup a (.bin op d x y) (a.set! d (.value (.scalar .word))) false
  | octet (arg : word a x) : Setup a (.scalar d (.octetOfWord x)) (a.set! d (.value (.scalar .octet))) true
  | copy (found : a[i]! = .value (.scalar k)) : Setup a (.scalar d (.copy i)) (a.set! d (.value (.scalar k))) false
  | borrow (found : a[i]! = .value t) : Setup a (.borrow d i ⟨false,[]⟩) (a.set! d (.reference t)) false
  | pack (valid : xs.mapM (fun (i : Nat) => a[i]!.scalar?) = some ks) :
      Setup a (.pack d xs) ((cleared a xs).set! d (.value (.product ks))) false

def setup? (a : Shapes) : (op : Op) → Option {next : Shapes × Bool // Setup a op next.1 next.2}
  | .set d x => if h : word a x then some ⟨(a.set! d (.value (.scalar .word)),false),.set h⟩ else none
  | .bin _ d x y => if h : word a x ∧ word a y then some ⟨(a.set! d (.value (.scalar .word)),false),.bin h.1 h.2⟩ else none
  | .scalar d (.octetOfWord x) => if h : word a x then some ⟨(a.set! d (.value (.scalar .octet)),true),.octet h⟩ else none
  | .scalar d (.copy i) => match h : a[i]! with
    | .value (.scalar k) => some ⟨(a.set! d (.value (.scalar k)),false),.copy h⟩
    | _ => none
  | .borrow d i ⟨false,[]⟩ => match h : a[i]! with
    | .value t => some ⟨(a.set! d (.reference t),false),.borrow h⟩
    | _ => none
  | .pack d xs => match h : xs.mapM (fun (i : Nat) => a[i]!.scalar?) with
    | some ks => some ⟨((cleared a xs).set! d (.value (.product ks)),false),.pack h⟩
    | _ => none
  | _ => none

private theorem target (h : liveAt s i = .ok x) : readPlace s i ⟨false,[]⟩ = .ok x := by
  unfold readPlace
  change ((do let v ← liveAt s i; _) >>= _) = _
  simp [h,bind,Except.bind,pure,Except.pure]
  rfl

theorem Setup.sound (step : Setup row op next refuses) (h : Fit row s) :
    (∃ out, runOp policy s m op = .ok ⟨true,out,m⟩ ∧ Fit next out) ∨
    (refuses = true ∧ runOp policy s m op = .ok ⟨false,s,m⟩) := by
  cases step with
  | set arg =>
    obtain ⟨w,hw⟩ := h.word arg
    exact .inl ⟨_,by simp [runOp,hw,bind,Except.bind,pure,Except.pure] <;> rfl,
      h.put _ ⟨.word w,rfl,True.intro⟩⟩
  | @bin x y op d left right =>
    obtain ⟨u,hu⟩ := h.word left
    obtain ⟨v,hv⟩ := h.word right
    exact .inl ⟨_,by simp [runOp,hu,hv,bind,Except.bind,pure,Except.pure] <;> rfl,
      h.put _ ⟨.word (op.eval u v),rfl,True.intro⟩⟩
  | octet arg =>
    obtain ⟨w,hw⟩ := h.word arg
    by_cases ok : w.toNat < 256
    · exact .inl ⟨_,by simp [runOp,scalarResult,hw,ok,bind,Except.bind,pure,Except.pure] <;> rfl,
        h.put _ ⟨.octet w.toUInt8,rfl,True.intro⟩⟩
    · exact .inr ⟨rfl,by simp [runOp,scalarResult,hw,ok,bind,Except.bind,pure,Except.pure]⟩
  | @copy i _ _ found =>
    have item := h.slot i
    rw [found] at item
    obtain ⟨x,held,ok⟩ := item
    exact .inl ⟨_,by simp [runOp,scalarResult,live held,bind,Except.bind,pure,Except.pure] <;> rfl,h.put _ ⟨x,rfl,ok⟩⟩
  | @borrow i _ _ found =>
    have item := h.slot i
    rw [found] at item
    obtain ⟨x,held,ok⟩ := item
    exact .inl ⟨_,by simp [runOp,target (live held),bind,Except.bind,pure,Except.pure] <;> rfl,h.put _ ⟨x,rfl,ok⟩⟩
  | pack valid =>
    obtain ⟨vs,read,typed⟩ := h.fields valid
    exact .inl ⟨_,by simp [runOp,read,bind,Except.bind,pure,Except.pure] <;> rfl,(h.clear _).put _ ⟨.record vs,rfl,typed⟩⟩

end Vive.Core.Reference.Interleaving.Entry
