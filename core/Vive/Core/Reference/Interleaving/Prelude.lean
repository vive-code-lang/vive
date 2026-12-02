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
  | slice (d : Data)
  | bytes (origin : Nat) (write : Bool)
  | span | owner
  deriving Inhabited, DecidableEq

structure Origin where
  decl : Proc
  slots : Slots

def Origin.valid (o : Origin) (m : Memory) : Prop :=
  Backed o.slots m ∧ Exclusive o.decl o.slots

def Shape.origin? : Shape → Option Nat
  | .bytes i _ => some i
  | _ => none

def Shape.writable (a : Shape) := a matches .bytes _ true

def Shape.holds (o : Origin) : Shape → Option Value → Prop
  | .empty, v => v = none
  | .value d, v => ∃ x, v = some x ∧ d.accepts x
  | .reference d, v => ∃ x, v = some (.reference x) ∧ d.accepts x
  | .slice d, v => ∃ xs lo hi, v = some (.slice xs lo hi) ∧
      ∀ (i : Nat) x, (xs.toSubarray lo hi)[i]? = some x → d.accepts x
  | .bytes i w, v => ∃ x, v = some (.byteView x) ∧ o.slots[i]! = v ∧ (o.decl.slots[i]!.ty == .mutbytes) = w
  | .span, v => ∃ xs, v = some (.span xs)
  | .owner, v => ∃ id xs, v = some (.owner id xs)

abbrev Shapes := Array Shape

structure Fit (o : Origin) (row : Shapes) (s : Slots) : Prop where
  size : row.size = s.size
  slot : ∀ i : Nat, row[i]!.holds o s[i]!

private theorem Fit.put (h : Fit o a s) (i : Nat) (ok : shape.holds o value) :
    Fit o (a.set! i shape) (s.set! i value) := by
  refine ⟨by simp [Array.set!_eq_setIfInBounds,h.size], fun j => ?_⟩
  have old := h.slot j
  simp only [Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds,h.size] at old ⊢
  split <;> try exact old
  split <;> first | exact ok | rfl

private def localShape (a : Shapes) (slot : Slot) :=
  match slot.byteSource with
  | some (.input i) => a[i]!
  | _ => Shape.empty

def initialized (q : CheckedProc) (a : Shapes) := q.decl.locals.all fun slot =>
  match slot.byteSource with
  | some (.input i) => a[i]!.origin?.isSome
  | none => true
  | some (.literal _) => false

def locals (q : CheckedProc) (a : Shapes) := a ++ q.decl.locals.toArray.map (localShape a)

theorem Fit.enter (h : Fit o a s) (valid : initialized q a) :
    Fit o (locals q a) (entrySlots q s) := by
  unfold locals entrySlots
  refine ⟨by simp [h.size], fun i => ?_⟩
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append,h.size]
  split
  · simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using h.slot i
  simp only [Array.getElem?_map,List.getElem?_toArray]
  cases found : q.decl.locals[i-s.size]? with
  | none => rfl
  | some value =>
    change (localShape a value).holds o ((value.byteSource.bind (initialView s)).map Value.byteView)
    have legal := List.all_eq_true.mp valid value (List.mem_of_getElem? found)
    unfold localShape
    cases chosen : value.byteSource with
    | none => rfl
    | some source =>
      cases source with
      | literal _ => simp_all
      | input j =>
        cases ty : a[j]! <;> simp_all [Shape.origin?]
        have shape := h.slot j
        rw [ty] at shape
        obtain ⟨v,hv,original,same⟩ := shape
        simp only [initialView,← CallInventory.value_eq_join,hv,Option.map_some]
        exact ⟨v,rfl,original.trans hv,same⟩

def select (a : Shapes) (xs : List Nat) : Shapes := (xs.map (fun i => a[i]!)).toArray

theorem Fit.gather (h : Fit o a s) (xs : List Nat) : Fit o (select a xs) ((xs.map (fun i => s[i]!)).toArray) := by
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
  | .bytes .., .bytes j _ | .span, .words j | .owner, .words j => i = j
  | .reference d, .reference j fs | .slice d, .slice j fs => i = j ∧ ∀ f ∈ fs, d.field f.1 = some f.2
  | _, _ => False

instance (i : Nat) (shape cell) : Decidable (Fits i shape cell) := by
  unfold Fits; split <;> infer_instance

private theorem Fits.capture {shape : Shape} {cell : Cell} (h : Fits i shape cell)
    (ok : shape.holds o s[i]!) : cell.holds s s[i]! := by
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
  · cases h; obtain ⟨v,hv,_⟩ := ok; exact ⟨v,hv,rfl⟩
  · cases h; exact ⟨rfl,.inl ok⟩
  · cases h; exact ⟨rfl,.inr ok⟩
  · obtain ⟨rfl,paths⟩ := h
    obtain ⟨v,hv,valid⟩ := ok
    exact ⟨_,hv,rfl,Data.fields valid paths⟩
  · obtain ⟨rfl,paths⟩ := h
    obtain ⟨xs,lo,hi,hv,valid⟩ := ok
    exact ⟨xs,lo,hi,hv,rfl,fun i v seen => Data.fields (valid i v seen) paths⟩
  · contradiction

def Captures (c : Arm p arm) (a : Shapes) : Prop :=
  let formal := inputs p c.proc
  let picked := select a arm.slots
  formal.size = picked.size ∧ ∀ j : Fin picked.size, Fits j.val picked[j.val]! formal[j.val]!

instance (c : Arm p arm) (a : Shapes) : Decidable (Captures c a) := by unfold Captures; infer_instance

theorem Fit.captures {c : Arm p arm} (h : Fit o a s) (ok : Captures c a) :
    Realizes (Interleaving.gather s arm) (inputs p c.proc) (Interleaving.gather s arm) := by
  have actual := h.gather arm.slots
  change Fit o _ (Interleaving.gather s arm) at actual
  refine ⟨ok.1.trans actual.size, fun i => ?_⟩
  by_cases inside : i < (select a arm.slots).size
  · exact Fits.capture (ok.2 ⟨i,inside⟩) (actual.slot i)
  · rw [getElem!_neg (inputs p c.proc) i (ok.1.symm ▸ inside),
        getElem!_neg (Interleaving.gather s arm) i (actual.size ▸ inside)]
    rfl

/-- Each exclusive descriptor came from a writable input and occurs
    exactly once. Repeated read-only positions may retain one origin. -/
def Permitted (q : Proc) (row : Shapes) : Prop :=
  ∀ i : Fin row.size, (q.slots[i.val]!.ty == .mutbytes) = true → row[i.val]!.origin?.isSome = true →
    row[i.val]!.writable = true ∧ ∀ j : Fin row.size, i.val ≠ j.val → row[i.val]!.origin? ≠ row[j.val]!.origin?

instance (q row) : Decidable (Permitted q row) := by unfold Permitted; infer_instance

theorem Shape.byte {shape : Shape} (used : shape.holds o (some (.byteView v))) :
    ∃ root w, shape = .bytes root w ∧ o.slots[root]! = some (.byteView v) ∧
      (o.decl.slots[root]!.ty == .mutbytes) = w := by
  cases shape with
  | empty => contradiction
  | value d =>
    obtain ⟨x,eq,value⟩ := used
    cases eq
    cases d <;> try contradiction
    cases ‹Scalar› <;> contradiction
  | reference => obtain ⟨_,eq,_⟩ := used; cases eq
  | slice => obtain ⟨_,_,_,eq,_⟩ := used; cases eq
  | bytes => obtain ⟨_,_,src,permission⟩ := used; exact ⟨_,_,rfl,src,permission⟩
  | span => obtain ⟨_,eq⟩ := used; cases eq
  | owner => obtain ⟨_,_,eq⟩ := used; cases eq

private theorem Fit.origin (h : Fit o a s) (byte : s[i]! = some (.byteView v)) :
    ∃ root w, i < a.size ∧ a[i]! = .bytes root w ∧ o.slots[root]! = some (.byteView v) ∧
      (o.decl.slots[root]!.ty == .mutbytes) = w := by
  have inside : i < a.size := by
    rw [h.size]
    by_cases valid : i < s.size
    · exact valid
    · rw [getElem!_neg s i valid] at byte; contradiction
  have used := h.slot i
  rw [byte] at used
  obtain ⟨_,_,origin⟩ := Shape.byte used
  exact ⟨_,_,inside,origin⟩

theorem Fit.valid (h : Fit o a s) (safe : Origin.valid o m) (allowed : Permitted d a) :
    (Origin.mk d s).valid m := by
  constructor
  · intro i v byte
    obtain ⟨_,_,_,_,parent,_⟩ := h.origin byte
    exact safe.1 _ _ parent
  · intro i j x y neq mutable vx vy
    obtain ⟨l,edit,il,ref,lv,write⟩ := h.origin vx
    obtain ⟨r,_,ir,other,rv,_⟩ := h.origin vy
    obtain ⟨right,alone⟩ := allowed ⟨i,il⟩ mutable (by simp [ref,Shape.origin?])
    have apart : l ≠ r := by
      simpa only [ref,other,Shape.origin?,ne_eq,Option.some.injEq] using alone ⟨j,ir⟩ neq
    have editable : edit = true := by cases edit <;> simp_all [Shape.writable]
    exact safe.2 l r x y apart (write.trans editable) lv rv

theorem Fit.inputs {c : Certificate p q pc} (h : Fit o a s) (safe : Origin.valid o m)
    (allowed : Permitted q.decl a) (left : Captures c.left a) (right : Captures c.right a) :
    Inputs c s m := by
  obtain ⟨fit,apart⟩ := h.valid safe allowed
  exact Inputs.ofCaller fit apart (h.captures left) (h.captures right)

private def layout (p : Checked) : Ty → Option Data
  | .named n params => do
    let r ← p.records.find? (·.name == n)
    guard (r.cases.isEmpty && !r.isHostOwned && !r.isHostView)
    return .product (← (r.fieldsAt params).mapM (fun field => Scalar.ofType field.ty))
  | t => (Scalar.ofType t).map .scalar

def signature (p : Checked) (d : Proc) : Option Shapes := do
  let shapes ← d.args.zipIdx.mapM fun (slot,i) =>
    if !slot.live then some Shape.empty else
    match slot.ty with
    | .ref t => (layout p t).map .reference
    | .slice t => (layout p t).map .slice
    | .bytes => some (.bytes i false)
    | .mutbytes => some (.bytes i true)
    | .span => some .span
    | .owner => some .owner
    | t => (layout p t).map .value
  return shapes.toArray

def Arguments (p : Checked) (d : Proc) (s : Slots) (m : Memory) : Prop :=
  ∃ a, signature p d = some a ∧ Fit ⟨d,s⟩ a s ∧ (Origin.mk d s).valid m

private def Shape.scalar? : Shape → Option Scalar
  | .value (.scalar k) => some k
  | _ => none

def word (a : Shapes) : Arg → Bool
  | .lit _ => true
  | .reg i => a[i]! == .value (.scalar .word)

private def cleared (a : Shapes) (xs : List Nat) := xs.foldl (fun row i => row.set! i .empty) a

private theorem Fit.clear (h : Fit o a s) (xs : List Nat) : Fit o (cleared a xs) (moveArgs s xs) := by
  induction xs generalizing a s with
  | nil => exact h
  | cons i xs ih => exact ih (h.put i (shape := .empty) rfl)

private theorem live (h : s[i]! = some v) : liveAt s i = .ok v := by
  simp only [liveAt,← CallInventory.value_eq_join,h]

theorem Fit.word (h : Fit o a s) (valid : word a x) : ∃ v, readArg s x = .ok v := by
  cases x with
  | lit v => exact ⟨v,rfl⟩
  | reg i =>
    have ok := h.slot i
    rw [show a[i]! = _ from eq_of_beq valid] at ok
    obtain ⟨v,found,typed⟩ := ok
    cases v <;> try contradiction
    rename_i n
    exact ⟨n,by simp [readArg,live found,bind,Except.bind,pure,Except.pure]⟩

private theorem Fit.fields {xs : List Nat} (h : Fit o a s) (valid : xs.mapM (fun (i : Nat) => a[i]!.scalar?) = some ks) :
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
  | length (kind : a[i]! = .bytes j w) : Setup a (.len d i) (a.set! d (.value (.scalar .word))) false
  | octet (arg : word a x) : Setup a (.scalar d (.octetOfWord x)) (a.set! d (.value (.scalar .octet))) true
  | copy (found : a[i]! = .value (.scalar k)) : Setup a (.scalar d (.copy i)) (a.set! d (.value (.scalar k))) false
  | borrow (found : a[i]! = .value t) : Setup a (.borrow d i ⟨false,[]⟩) (a.set! d (.reference t)) false
  | pack (valid : xs.mapM (fun (i : Nat) => a[i]!.scalar?) = some ks) :
      Setup a (.pack d xs) ((cleared a xs).set! d (.value (.product ks))) false

def setup? (a : Shapes) : (op : Op) → Option {next : Shapes × Bool // Setup a op next.1 next.2}
  | .set d x => if h : word a x then some ⟨(a.set! d (.value (.scalar .word)),false),.set h⟩ else none
  | .bin _ d x y => if h : word a x ∧ word a y then some ⟨(a.set! d (.value (.scalar .word)),false),.bin h.1 h.2⟩ else none
  | .len d i => match h : a[i]! with
    | .bytes .. => some ⟨(a.set! d (.value (.scalar .word)),false),.length h⟩
    | _ => none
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

theorem Setup.sound (step : Setup row op next refuses) (h : Fit o row s) :
    (∃ out, runOp policy s m op = .ok ⟨true,out,m⟩ ∧ Fit o next out) ∨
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
  | @length i _ _ _ kind =>
    have cell := h.slot i
    rw [kind] at cell
    obtain ⟨v,hv,_⟩ := cell
    exact .inl ⟨_,by simp [runOp,readLength,live hv,bind,Except.bind,pure,Except.pure] <;> rfl,
      h.put _ ⟨.word v.length.toUInt64,rfl,True.intro⟩⟩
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
