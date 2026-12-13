-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.DataSlots
import Vive.Core.Reference.Interleaving.ObjectCells

namespace Vive.Core.Reference.Interleaving

abbrev Edges := List (Bool × Row)

def Cell.slots : DataSlots Cell where
  empty := .empty
  value | .scalar k => .scalar k | .product ts => .product ts
  ref t := .localRef t.readable
  data? := Cell.data?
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
  occupied := Cell.occupation

abbrev WordArg := Cell.slots.word

private theorem read (held : s[i]! = some x) : liveAt s i = .ok x := by
  simp only [liveAt,← CallInventory.value_eq_join,held]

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

theorem readWords_length (cells : (∃ xs, s[i]! = some (.span xs)) ∨ (∃ id xs, s[i]! = some (.owner id xs))) :
    ∃ xs n, readWords s i = .ok xs ∧ readLength s i = .ok n := by
  rcases cells with ⟨xs,hx⟩|⟨_,xs,hx⟩
  · exact ⟨xs,xs.size,by simp [readWords,readLength,read hx,bind,Except.bind,pure,Except.pure]⟩
  · exact ⟨xs.toSubarray,xs.size,by simp [readWords,readLength,read hx,bind,Except.bind,pure,Except.pure]⟩

private theorem Realizes.words (h : Realizes args a s) (kind : a[i]! = .words root home) :
    ∃ xs n, readWords s i = .ok xs ∧ readLength s i = .ok n :=
  readWords_length (WordHome.readable (kind ▸ h.slot i).2)

def hasLength (c : Cell) := c matches .words .. | .bytes .. | .alias .. | .slice ..

private theorem Realizes.length (h : Realizes args a s) (len : hasLength a[i]!) :
    ∃ n, readLength s i = .ok n := by
  cases eq : a[i]! <;> simp [eq,hasLength] at len
  case words => obtain ⟨_,_,_,ok⟩ := h.words eq; exact ⟨_,ok⟩
  case bytes | alias =>
    obtain ⟨_,v,_,ok,_⟩ := h.view (i := i) (by rw [eq]; rfl)
    exact ⟨v.length,by simp [readLength,read (readByteView_iff.mp ok),bind,Except.bind,pure,Except.pure]⟩
  case slice =>
    have cell := h.slot i
    rw [eq] at cell
    obtain ⟨_,lo,hi,hv,same,_⟩ := cell
    exact ⟨hi-lo,by simp [readLength,read (same.trans hv),bind,Except.bind,pure,Except.pure]⟩

private theorem Realizes.target (h : Realizes args a s) (path : a[i]!.fields? = some fields) :
    ∃ v, liveAt s i = .ok (.reference v) ∧ Fields.accepts fields v := by
  have cell := h.slot i
  cases eq : a[i]! <;> rw [eq] at cell path <;> cases path
  case reference =>
    obtain ⟨_,hv,same,ok⟩ := cell
    exact ⟨_,read (same.trans hv),ok⟩
  case derived =>
    obtain ⟨_,_,_,_,_,_,hv,_,ok⟩ := cell
    exact ⟨_,read hv,ok⟩
  case localRef =>
    obtain ⟨_,hv,ok⟩ := cell
    exact ⟨_,read hv,ok⟩

def Cell.projected (c : Cell) (via : Bool) : Option Fields :=
  if via then c.fields? else c.data?.map Entry.Data.readable

def Cell.localValue (c : Cell) := c matches .derived .. | .localRef .. | .decoded .. | .alias ..

private theorem Realizes.disposable (h : Realizes args a s) (disposable : a[i]!.localValue = true) :
    ∃ x, liveAt s i = .ok x ∧ Reference.release x m = m := by
  have cell := h.slot i
  cases eq : a[i]! <;> simp [eq,Cell.localValue] at disposable <;> rw [eq] at cell
  case alias =>
    obtain ⟨_,_,_,here,_⟩ := cell
    exact ⟨_,read here,by simp [Reference.release]⟩
  case decoded =>
    obtain ⟨_,here,_,_,loaded⟩ := cell
    exact ⟨_,read here,decodedPassive loaded _⟩
  case localRef =>
    obtain ⟨_,hv,_⟩ := cell
    exact ⟨_,read hv,by simp [Reference.release]⟩
  case derived =>
    obtain ⟨_,_,_,_,_,_,hv,_⟩ := cell
    exact ⟨_,read hv,by simp [Reference.release]⟩

/-- A rule predicts all possible successor rows. The whole-body check
    verifies token conservation and the declared return at every visited row. -/
inductive Rule (entry a : Row) : Op → Edges → Prop where
  | data (action : Cell.slots.Rule a op e) :
      Rule entry a op ((true,e.1) :: if e.2 then [(false,a)] else [])
  | project (h : a[i]!.projected via = some fields) (readable : fields.lookup path = some k) :
      Rule entry a (.scalar d (.project i ⟨via,path⟩)) [(true,a.set! d (.scalar k))]
  | cell (h : a[i]! = .slice j fields) (idx : WordArg a x) :
      Rule entry a (.borrowCell d i x) [(true,a.set! d (.derived j fields)),(false,a)]
  | release (h : a[i]!.localValue) : Rule entry a (.drop i) [(true,a.set! i .empty)]
  | unpack (h : a[i]! = .boxed j) :
      Rule entry a (.unpack i [d]) [(true,(a.set! i .empty).set! d (.payload j))]
  | pack (h : a[i]! = .payload j) :
      Rule entry a (.pack d [i]) [(true,(a.set! i .empty).set! d (.boxed j))]
  | length (h : hasLength a[i]!) : Rule entry a (.len d i) [(true,a.set! d (.scalar .word))]
  | words (h : a[i]! = .words j home) (idx : WordArg a x) :
      Rule entry a (.load d i x) [(true,a.set! d (.scalar .word)),(false,a)]
  | load (h : a[i]!.view? = some j) (idx : WordArg a x) :
      Rule entry a (.byteLoad d i x l) [(true,a.set! d (.scalar .word)),(false,a)]
  | objects (proj : Projection (WordArg a) op d i parent child) (h : a[i]!.view? = some j)
      (src : max 1 j.width = parent) (dst : 1 ≤ child) :
      Rule entry a op [(true,a.set! d (.alias {j with width := child})),(false,a)]
  | objectRead (h : a[i]!.view? = some j) (width : j.width = shape.layout.size)
      (idx : WordArg a x) (typed : ObjectShape.describes rs shape ty) :
      Rule entry a (.object (.read d i x shape))
        [(true,a.set! d (Cell.item shape (FrameOccupancy.Composition.layout rs ty))),(false,a)]
  | objectWrite (h : a[i]!.view? = some j) (width : j.width = shape.layout.size)
      (edit : j.write) (right : entry[j.root]! = .bytes j.root true j.rootWidth)
      (idx : WordArg a x) (source : a[src]! = Cell.item shape (FrameOccupancy.Composition.layout rs ty))
      (typed : ObjectShape.describes rs shape ty) (fit : Objects.fits rs shape (FrameOccupancy.Composition.layout rs ty)) :
      Rule entry a (.object (.write i x src shape)) [(true,a),(false,a)]
  | store (h : a[i]! = .bytes j true 1) (right : entry[j]! = .bytes j true 1)
      (idx : WordArg a x) (value : WordArg a y) :
      Rule entry a (.byteStore i x y l) [(true,a),(false,a)]

private def focus? (proj : Projection (WordArg a) op d i parent child) :
    Option {edges // Rule entry a op edges} :=
  match kind : a[i]!.view? with
  | some j => if ok : max 1 j.width = parent ∧ 1 ≤ child then some ⟨_,.objects proj kind ok.1 ok.2⟩ else none
  | none => none

private def workerRule? (p : Checked) (q : CheckedProc) (entry a : Row) : (op : Op) → Option {e : Edges // Rule entry a op e}
  | .scalar _ (.project i ⟨via,path⟩) =>
    match h : a[i]!.projected via with
    | some fields =>
      match readable : fields.lookup path with
      | some _ => some ⟨_,.project h readable⟩
      | none => none
    | _ => none
  | .borrowCell _ i x =>
    match h : a[i]! with
    | .slice .. => if idx : WordArg a x then some ⟨_,.cell h idx⟩ else none
    | _ => none
  | .drop i => if h : a[i]!.localValue then some ⟨_,.release h⟩ else none
  | .unpack i [_] => match h : a[i]! with | .boxed _ => some ⟨_,.unpack h⟩ | _ => none
  | .pack _ [i] => match h : a[i]! with | .payload _ => some ⟨_,.pack h⟩ | _ => none
  | .len _ i => if h : hasLength a[i]! then some ⟨_,.length h⟩ else none
  | .load _ i x =>
    match h : a[i]! with
    | .words .. => if idx : WordArg a x then some ⟨_,.words h idx⟩ else none
    | _ => none
  | .byteLoad _ i x _ =>
    match h : a[i]!.view? with
    | some _ => if idx : WordArg a x then some ⟨_,.load h idx⟩ else none
    | _ => none
  | .object (.view _ _ x y _) =>
    if ok : WordArg a x ∧ WordArg a y then focus? (.window ok.1 ok.2) else none
  | .object (.project _ _ x field) =>
    if ok : WordArg a x ∧ field.offset + field.count * field.layout.size ≤ field.parent.layout.size then
      focus? (.field ok.1 ok.2) else none
  | .object (.read d i x shape) =>
    match h : a[i]!.view? with
    | some j =>
      if ready : j.width = shape.layout.size ∧ WordArg a x ∧
          ObjectShape.describes p.records shape q.decl.slots[d]!.ty then
        some ⟨_,.objectRead h ready.1 ready.2.1 ready.2.2⟩ else none
    | none => none
  | .object (.write i x src shape) =>
    match h : a[i]!.view? with
    | some j =>
      let ty := q.decl.slots[src]!.ty
      let kind := FrameOccupancy.Composition.layout p.records ty
      if ok : j.width = shape.layout.size ∧ j.write ∧ entry[j.root]! = .bytes j.root true j.rootWidth ∧ WordArg a x ∧
          a[src]! = Cell.item shape kind ∧ ObjectShape.describes p.records shape ty ∧ Objects.fits p.records shape kind then
        let ⟨width,edit,right,idx,source,typed,fit⟩ := ok
        some ⟨_,.objectWrite h width edit right idx source typed fit⟩
      else none
    | _ => none
  | .byteStore i x y _ =>
    match h : a[i]! with
    | .bytes j true 1 => if ok : entry[j]! = .bytes j true 1 ∧ WordArg a x ∧ WordArg a y then
        some ⟨_,.store h ok.1 ok.2.1 ok.2.2⟩ else none
    | _ => none
  | _ => none

def classify (p : Checked) (q : CheckedProc) (entry a : Row) (op : Op) : Option {e : Edges // Rule entry a op e} :=
  match Cell.slots.rule? a op with
  | some action => some ⟨_,.data action.property⟩
  | none => workerRule? p q entry a op

private theorem target (h : liveAt slots i = .ok (.reference x)) :
    readPlace slots i ⟨true,[]⟩ = .ok x := by
  unfold readPlace
  change ((do let v ← liveAt slots i; _) >>= _) = _
  simp [h,bind,Except.bind,pure,Except.pure]
  rfl

private theorem Realizes.projection (h : Realizes args a s) (kind : a[i]!.projected via = some fields) :
    ∃ v, readPlace s i ⟨via,[]⟩ = .ok v ∧ Fields.accepts fields v := by
  cases via with
  | true =>
    obtain ⟨_,loc,shape⟩ := h.target kind
    exact ⟨_,Interleaving.target loc,shape⟩
  | false =>
    obtain ⟨_,data,rfl⟩ := Option.map_eq_some.mp kind
    obtain ⟨_,loc,shape⟩ := (Cell.models args).read (h.slot i) data
    exact ⟨_,Entry.target (liveAt_iff.mpr loc),Entry.Data.canRead shape⟩

private theorem descend (start : readPlace s i root = .ok v) (accept : Scalar.shaped k path v) :
    ∃ x, readPlace s i (root.extend path.reverse) = .ok x ∧ k.accepts x := by
  induction path generalizing root v with
  | nil => exact ⟨v,start,accept⟩
  | cons j rest ih =>
    cases v <;> try contradiction
    rename_i fields
    obtain ⟨child,atField,sub⟩ := accept
    have next : readPlace s i (root.extend [j]) = .ok child := by
      rw [readPlace_extend,start]
      conv => lhs; whnf
      simp [atField,pure,Except.pure]
    simpa [PlacePath.extend,List.append_assoc] using ih next sub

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

theorem Rule.sound (rule : Rule entry a op edges) (h : Realizes args a s) (held : Backed sizes args m) :
    ∃ out row, runOp policy s m op = .ok out ∧ (out.ok,row) ∈ edges ∧
      Realizes args row out.slots ∧ Mutation entry args s m op out.mem := by
  have unchanged (b : Bool) : (b,a) ∈ [(true,a),(false,a)] := by cases b <;> simp
  have nums := (Cell.models args).scalars h
  cases rule with
  | data action =>
    rcases action.sound (policy := policy) (mem := m) (Cell.models args) h with ⟨_,run,next⟩ | ⟨may,run⟩
    · exact ⟨_,_,run,List.mem_cons_self,next,.refl⟩
    · exact ⟨_,a,run,by simp [may],h,.refl⟩
  | project kind readable =>
    obtain ⟨_,loc,shape⟩ := h.projection kind
    obtain ⟨value,loaded,ok⟩ := descend loc (shape _ _ readable)
    simp only [PlacePath.extend,List.reverse_reverse,List.append_nil] at loaded
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,scalarResult,loaded,bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,h.put _ ⟨value,rfl,ok⟩,.refl⟩
  | @cell i _ _ _ _ kind idx =>
    have cell := h.slot i
    rw [kind] at cell
    obtain ⟨xs,lo,hi,root,same,elements⟩ := cell
    obtain ⟨n,hn⟩ := nums.word idx
    have atSlot := read (same.trans root)
    cases found : (xs.toSubarray lo hi)[n.toNat]? with
    | none =>
      exact ⟨⟨false,s,m⟩,a,by simp [runOp,hn,atSlot,found,bind,Except.bind,pure,Except.pure],by simp,h,.refl⟩
    | some v =>
      exact ⟨⟨true,_,m⟩,_,by simp [runOp,hn,atSlot,found,bind,Except.bind,pure,Except.pure] <;> rfl,
        List.mem_cons_self,h.put _ ⟨_,_,_,_,v,root,rfl,found,elements _ v found⟩,.refl⟩
  | @release i kind =>
    obtain ⟨_,loc,released⟩ := h.disposable (m := m) kind
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,loc,released,bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,h.put i rfl,.refl⟩
  | @unpack i d j kind =>
    have cell := h.slot i
    rw [kind] at cell
    obtain ⟨v,root,loc⟩ := cell
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,read (loc.trans root),bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,(h.put i (cell := .empty) rfl).put d ⟨v,root,rfl⟩,.refl⟩
  | @pack i d j kind =>
    have cell := h.slot i
    rw [kind] at cell
    obtain ⟨v,root,loc⟩ := cell
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,read loc,List.mapM_cons,bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,(h.put i (cell := .empty) rfl).put d ⟨v,root,root.symm⟩,.refl⟩
  | @length i d valid =>
    obtain ⟨n,hn⟩ := h.length valid
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,hn,bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,h.put d ⟨.word n.toUInt64,rfl,True.intro⟩,.refl⟩
  | @words i x d j _ kind idx =>
    obtain ⟨v,_,hv,_⟩ := h.words kind
    obtain ⟨n,hn⟩ := nums.word idx
    cases atIndex : v[n.toNat]? with
    | none => exact ⟨⟨false,s,m⟩,a,by simp [runOp,hv,hn,atIndex,bind,Except.bind,pure,Except.pure],by simp,h,.refl⟩
    | some value => exact ⟨⟨true,_,m⟩,_,by simp [runOp,hv,hn,atIndex,bind,Except.bind,pure,Except.pure] <;> rfl,
        List.mem_cons_self,h.put d ⟨.word value,rfl,True.intro⟩,.refl⟩
  | @load i j x d l kind idx =>
    obtain ⟨_,v,_,hv,_⟩ := h.view kind
    obtain ⟨n,hn⟩ := nums.word idx
    by_cases bad : n.toNat + l.bytes > v.length
    · exact ⟨⟨false,s,m⟩,a,by simp [runOp,hv,hn,bad,bind,Except.bind,pure,Except.pure],by simp,h,.refl⟩
    · exact ⟨⟨true,_,m⟩,_,by simp [runOp,hv,hn,bad,bind,Except.bind,pure,Except.pure] <;> rfl,
        List.mem_cons_self,h.put d ⟨.word (v.wordAt m n.toNat l),rfl,True.intro⟩,.refl⟩
  | @objects op d i parent child j proj kind src dst =>
    obtain ⟨_,_,root,hv,inside⟩ := h.view kind
    rcases proj.run (policy := policy) (m := m) nums.word src dst hv with refusal | ⟨w,done,part,_⟩
    · exact ⟨_,a,refusal,by simp,h,.refl⟩
    exact ⟨_,_,done,List.mem_cons_self,h.put _ ⟨_,w,root,rfl,inside.then part⟩,.refl⟩
  | @objectRead i j x rs shape ty d kind width idx typed =>
    obtain ⟨_,v,_,hv,_⟩ := h.view kind
    obtain ⟨n,hn⟩ := nums.word idx
    by_cases bad : n.toNat ≥ v.length
    · exact ⟨⟨false,s,m⟩,a,by simp [runOp,objectOp,hv,hn,bad,bind,Except.bind,pure,Except.pure],by simp,h,.refl⟩
    cases item : readObject shape m.regions[v.region]! (v.start+n.toNat*shape.layout.size)
    · exact ⟨⟨false,s,m⟩,a,by simp [runOp,objectOp,hv,hn,bad,item,bind,Except.bind,pure,Except.pure],by simp,h,.refl⟩
    · exact ⟨⟨true,_,m⟩,_,by simp [runOp,objectOp,hv,hn,bad,item,bind,Except.bind,pure,Except.pure] <;> rfl,
        List.mem_cons_self,h.put d (readItem typed item),.refl⟩
  | @objectWrite i j x src shape rs ty kind width edit right idx source typed fit =>
    obtain ⟨_,_,root,hv,inside⟩ := h.view kind
    rw [width] at inside
    obtain ⟨_,hx⟩ := nums.word idx
    obtain ⟨_,_,ran,only⟩ := writeItem (policy := policy) (mem := m) hv hx typed fit (source ▸ h.slot src)
    exact ⟨_,a,ran,unchanged _,h,.write .object right root (readByteView_iff.mp hv) inside only⟩
  | @store i j x y l kind right idx val =>
    have actual := h.slot i
    rw [kind] at actual
    obtain ⟨v,desc,same⟩ := actual
    have hv := readByteView_iff.mpr (same.trans desc)
    obtain ⟨_,hx⟩ := nums.word idx
    obtain ⟨_,hy⟩ := nums.word val
    have backed := (extent_contains _ _).backed (held j v desc)
    obtain ⟨ok,n,ran,allowed⟩ := Interleaving.store (policy := policy) (layout := l) hv backed hx hy
    exact ⟨_,a,ran,unchanged _,h,.write .byte right desc (same.trans desc) (.refl _) (by simpa using allowed)⟩

end Vive.Core.Reference.Interleaving
