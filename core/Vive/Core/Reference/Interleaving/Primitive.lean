-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.DataSlots

namespace Vive.Core.Reference.Interleaving
open scoped Vive.Core.Result

abbrev Edges := List (Bool × Row)

def Cell.slots : DataSlots Cell where
  empty := .empty
  value := .value
  ref := .localRef
  data?
    | .value d => some d
    | .payload _ item => item
    | .boxed _ item => item.map fun d => .product [d]
    | _ => none
  select
    | .localRef d, path => d.field path
    | .reference _ fs, path | .derived _ fs, path => fs.lookup path
    | _, _ => none
  discard c := c matches .value .. | .localRef .. | .derived .. | .subslice .. | .localSlice .. | .alias .. | .localSpan
  whole? c := c.view?.map .alias <|> c.capture?
  span := .localSpan
  subslice | .derived i fs => .subslice i fs | .localRef d => .localSlice d | _ => .empty
  item | .slice i fs | .subslice i fs => .derived i fs | .localSlice d => .localRef d | _ => .empty
  sequence?
    | .localSpan | .words .. => some .words
    | .bytes _ _ n => some (.bytes n)
    | .alias a => some (.bytes a.width)
    | .slice .. | .subslice .. | .localSlice .. => some .slice
    | _ => none
  field c _ n := match c with
    | .bytes i w width => .alias ⟨i,w,width,n⟩
    | .alias j => .alias {j with width := n}
    | _ => .empty
  present := Cell.present

theorem Cell.models (args : Slots) : Cell.slots.Models (fun cell value => cell.holds args value) where
  vacant := rfl
  read := by
    intro c v d seen data
    cases c <;> try contradiction
    case value => cases data; exact seen
    case payload =>
      cases data
      obtain ⟨_,_,here,typed⟩ := seen
      exact ⟨_,here,typed _ rfl⟩
    case boxed i item =>
      cases item <;> cases data
      obtain ⟨x,root,here,typed⟩ := seen
      exact ⟨_,here.trans root,.fields rfl rfl (by simpa using typed _ rfl)⟩
  write := fun valid => ⟨_,rfl,valid⟩
  borrow := fun valid => valid
  discard := by
    intro c v m held ok
    cases c <;> try contradiction
    case value =>
      obtain ⟨x,live,data⟩ := held
      exact ⟨x,live,Entry.Data.release data⟩
    case' derived => obtain ⟨_,_,_,_,_,_,here,_⟩ := held
    case' alias | subslice | localSlice => obtain ⟨_,_,_,here,_⟩ := held
    case' localRef => obtain ⟨_,here,_⟩ := Entry.Data.target held
    case' localSpan => obtain ⟨_,here⟩ := held
    all_goals exact ⟨_,here,by simp [Reference.release]⟩
  whole := by
    intro c v d held kind
    cases c <;> try contradiction
    case words i home => cases home <;> cases kind <;> exact ⟨rfl,held⟩
    all_goals cases kind
    case bytes =>
      obtain ⟨x,root,live⟩ := held
      exact ⟨rfl,x,x,root,live.trans root,.refl _⟩
    case alias | localSpan => exact ⟨rfl,held⟩
  array := fun _ _ _ _ items => ⟨_,_,_,rfl,items⟩
  span := fun xs => ⟨xs,rfl⟩
  sequence := by
    intro c v t seen data
    cases c <;> cases data
    case localSpan => exact .inl seen
    case words => exact WordHome.readable seen.2
    case bytes => obtain ⟨_,root,loc⟩ := seen; exact ⟨_,loc.trans root⟩
    case alias => obtain ⟨_,_,_,loc,_⟩ := seen; exact ⟨_,loc⟩
    case slice =>
      obtain ⟨xs,lo,hi,root,same,each⟩ := seen
      exact ⟨xs,lo,hi,same.trans root,fun j x hit => ⟨xs,lo,hi,j,x,root,rfl,hit,each _ _ hit⟩,
        fun ys a b items => ⟨ys,a,b,rfl,items⟩⟩
    case subslice | localSlice =>
      obtain ⟨xs,lo,hi,loc,each⟩ := seen
      exact ⟨xs,lo,hi,loc,each,fun ys a b items => ⟨ys,a,b,rfl,items⟩⟩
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
    intro c v path t seen hit
    cases c <;> try contradiction
    case localRef => obtain ⟨_,loc,ok⟩ := Entry.Data.target seen; exact ⟨_,loc,Entry.Data.project ok hit⟩
    case reference => obtain ⟨_,root,loc,ok⟩ := seen; exact ⟨_,loc.trans root,ok _ _ hit⟩
    case derived => obtain ⟨_,_,_,_,_,_,loc,_,ok⟩ := seen; exact ⟨_,loc,ok _ _ hit⟩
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
  | .unpack i [d] => match kind : a[i]! with
    | .boxed j item =>
      some ⟨[(true,(a.set! i .empty).set! d (.payload j item))],⟨rfl,fun {_ s m _} h => by
        have cell := h.slot i
        rw [kind] at cell
        obtain ⟨v,root,loc,typed⟩ := cell
        exact ⟨⟨true,_,m⟩,_,by simp [runOp,liveAt_iff.mpr (loc.trans root)] <;> rfl,
          List.mem_cons_self,(h.put i (cell := Cell.empty) rfl).put d (cell := Cell.payload j item) ⟨v,root,rfl,typed⟩,.refl⟩⟩⟩
    | _ => none
  | .pack d [i] => match kind : a[i]! with
    | .payload j item =>
      some ⟨[(true,(a.set! i .empty).set! d (.boxed j item))],⟨rfl,fun {_ s m _} h => by
        have cell := h.slot i
        rw [kind] at cell
        obtain ⟨v,root,loc,typed⟩ := cell
        exact ⟨⟨true,_,m⟩,_,by simp [runOp,liveAt_iff.mpr loc,List.mapM_cons] <;> rfl,
          List.mem_cons_self,(h.put i (cell := Cell.empty) rfl).put d (cell := Cell.boxed j item) ⟨v,root,root.symm,typed⟩,.refl⟩⟩⟩
    | _ => none
  | .object (.write i x src shape) =>
    let d := Entry.Data.item shape
    if ok : WordArg a x ∧ a[src]! = .value d ∧ Objects.StoreLayout p.records shape (Check.slotAt q.decl src).ty then
      store? entry a .object (fun h v => by
        obtain ⟨_,hx⟩ := ((Cell.models _).scalars h).word ok.1
        have cell := h.slot src
        rw [ok.2.1] at cell
        obtain ⟨_,held,data⟩ := cell
        exact writeItem v hx ok.2.2.1 ok.2.2.2 held data)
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
  workerRule? p q entry a op <|> do
    let action ← Cell.slots.rule? p q a op
    -- Report a lost payload at the writing instruction. A self-copy
    -- keeps the token and reads into other slots leave it alone.
    let kept (dst : Nat) :=
      if let .payload i _ := a[dst]! then action.next[dst]!.token == some i else true
    let intact : Bool := match op with
      | .scalar dst _ => kept dst
      | _ => WordInputs.writes (fun ok dst => ok && kept dst) true op
    guard intact
    return ⟨(true,action.next) :: if action.mayRefuse then [(false,a)] else [],⟨action.serial,fun {args _ m policy} h => by
      rcases action.sound (policy := policy) (mem := m) (Cell.models args) h with ⟨_,run,next⟩ | ⟨may,run⟩
      · exact ⟨_,_,run,List.mem_cons_self,next,.refl⟩
      · exact ⟨_,a,run,by simp [may],h,.refl⟩⟩⟩

end Vive.Core.Reference.Interleaving
