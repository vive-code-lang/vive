-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.DataSlots

namespace Vive.Core.Reference.Interleaving
open scoped Vive.Core.Result

abbrev Edges := List (Bool × Row)

def Cell.slots : DataSlots Cell where
  empty := .empty
  value | .scalar k => .scalar k | .product ts => .product ts
  ref t := .localRef t.readable
  data? := Cell.data?
  fields? := Cell.fields?
  sequence?
    | .words .. => some .words
    | .bytes _ _ n => some (.bytes n)
    | .alias a => some (.bytes a.width)
    | .slice .. => some .slice
    | _ => none
  item? obj ty := some (Cell.item obj ty)
  field c _ n := match c with
    | .bytes i w width => .alias ⟨i,w,width,n⟩
    | .alias j => .alias {j with width := n}
    | _ => .empty
  present := Cell.present

theorem Cell.models (args : Slots) : Cell.slots.Models (fun cell value => cell.holds args value) where
  vacant := rfl
  read := by
    intro c v d seen data
    cases c <;> cases data
    · exact seen
    · obtain ⟨xs,hx,valid⟩ := seen
      exact ⟨_,hx,valid⟩
  write := by
    intro d x valid
    cases d with
    | scalar _ => exact ⟨x,rfl,valid⟩
    | product _ => cases x <;> first | contradiction | exact ⟨_,rfl,valid⟩
  borrow := fun valid => ⟨_,rfl,Entry.Data.canRead valid⟩
  sequence := by
    intro c v t seen data
    cases c <;> cases data
    case words => exact WordHome.readable seen.2
    case bytes => obtain ⟨_,root,loc⟩ := seen; exact ⟨_,loc.trans root⟩
    case alias => obtain ⟨_,_,_,loc,_⟩ := seen; exact ⟨_,loc⟩
    case slice => obtain ⟨_,_,_,root,loc,_⟩ := seen; exact ⟨_,_,_,loc.trans root⟩
  item := fun typed read hit => Option.some.inj hit ▸ readItem typed read
  field := by
    intro c parent child width n op live kind inside _
    cases c <;> cases kind
    case bytes =>
      obtain ⟨_,_,eq⟩ := live
      exact ⟨parent,child,eq.symm,rfl,inside⟩
    case alias =>
      obtain ⟨_,_,root,eq,bound⟩ := live
      cases Value.byteView.inj (Option.some.inj eq)
      exact ⟨_,child,root,rfl,bound.then inside⟩
  target := by
    intro c v t seen hit
    cases c <;> cases hit
    case localRef => exact seen
    case reference => obtain ⟨_,root,loc,ok⟩ := seen; exact ⟨_,loc.trans root,ok⟩
    case derived => obtain ⟨_,_,_,_,_,_,loc,_,ok⟩ := seen; exact ⟨_,loc,ok⟩
  occupied := Cell.occupation

abbrev WordArg := Cell.slots.word

private theorem Realizes.view (h : Realizes args a s) (kind : a[i]!.view? = some j) :
    ∃ parent v, args[j.root]! = some (.byteView parent) ∧ readByteView s i = .ok v ∧
      ByteOrigin.Within (extent j.rootWidth parent) (extent j.width v) := by
  have value := h.slot i
  cases eq : a[i]! <;> rw [eq] at value kind <;> cases kind
  case bytes =>
    obtain ⟨v,root,same⟩ := value
    exact ⟨v,v,root,readByteView_iff.mpr (same.trans root),.refl _⟩
  case alias =>
    obtain ⟨_,_,root,here,inside⟩ := value
    exact ⟨_,_,root,readByteView_iff.mpr here,inside⟩

def Cell.localValue (c : Cell) := c matches .derived .. | .localRef .. | .decoded .. | .alias ..

private theorem Realizes.disposable (h : Realizes args a s) (disposable : a[i]!.localValue = true) :
    ∃ x, liveAt s i = .ok x ∧ Reference.release x m = m := by
  have cell := h.slot i
  cases eq : a[i]! <;> simp [eq,Cell.localValue] at disposable <;> rw [eq] at cell
  case alias =>
    obtain ⟨_,_,_,here,_⟩ := cell
    exact ⟨_,liveAt_iff.mpr here,by simp [Reference.release]⟩
  case decoded =>
    obtain ⟨_,here,_,_,loaded⟩ := cell
    exact ⟨_,liveAt_iff.mpr here,decodedPassive loaded _⟩
  case localRef =>
    obtain ⟨_,hv,_⟩ := cell
    exact ⟨_,liveAt_iff.mpr hv,by simp [Reference.release]⟩
  case derived =>
    obtain ⟨_,_,_,_,_,_,hv,_⟩ := cell
    exact ⟨_,liveAt_iff.mpr hv,by simp [Reference.release]⟩

/-- The store instruction determines both the target slot and the
    multiplier converting its element count to an occupied byte range. -/
inductive StoresTo : Op → Nat → Nat → Prop
  | byte : StoresTo (.byteStore i x y layout) i 1
  | object : StoresTo (.object (.write i x src shape)) i shape.layout.size

inductive Mutation (grants : Row) (args slots : Slots) (m : Memory) : Op → Memory → Prop
  | refl : Mutation grants args slots m op m
  | write {j : Nat} (store : StoresTo op i width) (permission : grants[j]! = .bytes j true size)
      (root : args[j]! = some (.byteView parent)) (target : slots[i]! = some (.byteView view))
      (inside : ByteOrigin.Within (extent size parent) (extent width view))
      (only : Confined (covers (extent width view)) m n) : Mutation grants args slots m op n

theorem Mutation.confined (change : Mutation grants args slots m op n) : Confined (writes grants args) m n := by
  cases change with
  | refl => exact .refl
  | write _ grant root _ inside only => exact only.weaken fun _ _ hit => ⟨_,_,_,grant,root,hit.inside inside⟩

/-- A rule predicts the successor rows and bounds the worker's writes.
    The body checker also accounts for the tokens on every edge. -/
structure Rule (entry a : Row) (op : Op) (edges : Edges) : Prop where
  serial : CallTree.serial op
  sound : ∀ {args s m policy}, Realizes args a s →
    ∃ out row, runOp policy s m op = .ok out ∧ (out.ok,row) ∈ edges ∧
      Realizes args row out.slots ∧ Mutation entry args s m op out.mem

/-- A store uses the width of its target and the write permission
    of the input containing it, including across field projections. -/
private def store? (entry a : Row) (kind : StoresTo op i size)
    (write : ∀ {args s m policy v}, Realizes args a s → readByteView s i = .ok v →
      ∃ ok n, runOp policy s m op = .ok ⟨ok,s,n⟩ ∧ Confined (covers (extent size v)) m n) :
    Option {e // Rule entry a op e} :=
  match view : a[i]!.view? with
  | some j =>
    if right : j.width = size ∧ j.write ∧ entry[j.root]! = .bytes j.root true j.rootWidth then
      some ⟨[(true,a),(false,a)],⟨by cases kind <;> rfl,fun {_ _ m policy} h => by
        obtain ⟨_,_,root,hv,inside⟩ := h.view view
        rw [right.1] at inside
        obtain ⟨b,n,ran,only⟩ := write (policy := policy) (m := m) h hv
        exact ⟨_,a,ran,by cases b <;> simp,h,.write kind right.2.2 root (readByteView_iff.mp hv) inside only⟩⟩⟩
    else none
  | none => none

private def workerRule? (p : Checked) (q : CheckedProc) (entry a : Row) : (op : Op) → Option {e : Edges // Rule entry a op e}
  | .borrowCell d i x =>
    match kind : a[i]! with
    | .slice j fields =>
      if idx : WordArg a x then
        some ⟨[(true,a.set! d (.derived j fields)),(false,a)],⟨rfl,fun {_ s m _} h => by
          have cell := h.slot i
          rw [kind] at cell
          obtain ⟨xs,lo,hi,root,same,elements⟩ := cell
          obtain ⟨n,hn⟩ := ((Cell.models _).scalars h).word idx
          have atSlot := liveAt_iff.mpr (same.trans root)
          cases found : (xs.toSubarray lo hi)[n.toNat]? with
          | none =>
            exact ⟨⟨false,s,m⟩,a,by simp [runOp,hn,atSlot,found],by simp,h,.refl⟩
          | some v =>
            exact ⟨⟨true,_,m⟩,_,by simp [runOp,hn,atSlot,found] <;> rfl,
              List.mem_cons_self,h.put _ ⟨_,_,_,_,v,root,rfl,found,elements _ v found⟩,.refl⟩⟩⟩
      else none
    | _ => none
  | .drop i =>
    if kind : a[i]!.localValue then
      some ⟨[(true,a.set! i .empty)],⟨rfl,fun {_ s m _} h => by
        obtain ⟨_,loc,released⟩ := h.disposable (m := m) kind
        exact ⟨⟨true,_,m⟩,_,by simp [runOp,loc,released] <;> rfl,
          List.mem_cons_self,h.put i rfl,.refl⟩⟩⟩
    else none
  | .unpack i [d] => match kind : a[i]! with
    | .boxed j =>
      some ⟨[(true,(a.set! i .empty).set! d (.payload j))],⟨rfl,fun {_ s m _} h => by
        have cell := h.slot i
        rw [kind] at cell
        obtain ⟨v,root,loc⟩ := cell
        exact ⟨⟨true,_,m⟩,_,by simp [runOp,liveAt_iff.mpr (loc.trans root)] <;> rfl,
          List.mem_cons_self,(h.put i (cell := .empty) rfl).put d ⟨v,root,rfl⟩,.refl⟩⟩⟩
    | _ => none
  | .pack d [i] => match kind : a[i]! with
    | .payload j =>
      some ⟨[(true,(a.set! i .empty).set! d (.boxed j))],⟨rfl,fun {_ s m _} h => by
        have cell := h.slot i
        rw [kind] at cell
        obtain ⟨v,root,loc⟩ := cell
        exact ⟨⟨true,_,m⟩,_,by simp [runOp,liveAt_iff.mpr loc,List.mapM_cons] <;> rfl,
          List.mem_cons_self,(h.put i (cell := .empty) rfl).put d ⟨v,root,root.symm⟩,.refl⟩⟩⟩
    | _ => none
  | .object (.write i x src shape) =>
    let ty := q.decl.slots[src]!.ty
    let kind := FrameOccupancy.Composition.layout p.records ty
    if ok : WordArg a x ∧ a[src]! = Cell.item shape kind ∧ ObjectShape.describes p.records shape ty ∧
        Objects.fits p.records shape kind then
      store? entry a .object (fun h v => by
        obtain ⟨_,hx⟩ := ((Cell.models _).scalars h).word ok.1
        exact writeItem v hx ok.2.2.1 ok.2.2.2 (ok.2.1 ▸ h.slot src))
    else none
  | .byteStore i x y layout =>
    if ok : WordArg a x ∧ WordArg a y then
      store? entry a .byte (fun h v => by
        have nums := (Cell.models _).scalars h
        obtain ⟨_,hx⟩ := nums.word ok.1
        obtain ⟨_,hy⟩ := nums.word ok.2
        exact store v hx hy)
    else none
  | _ => none

def classify (p : Checked) (q : CheckedProc) (entry a : Row) (op : Op) : Option {e : Edges // Rule entry a op e} :=
  match Cell.slots.rule? p q a op with
  | some ⟨e,action⟩ =>
    some ⟨(true,e.1) :: if e.2 then [(false,a)] else [],⟨action.serial,fun {args _ m policy} h => by
      rcases action.sound (policy := policy) (mem := m) (Cell.models args) h with ⟨_,run,next⟩ | ⟨may,run⟩
      · exact ⟨_,_,run,List.mem_cons_self,next,.refl⟩
      · exact ⟨_,a,run,by simp [may],h,.refl⟩⟩⟩
  | none => workerRule? p q entry a op

end Vive.Core.Reference.Interleaving
