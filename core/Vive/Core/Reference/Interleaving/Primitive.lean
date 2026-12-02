-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Frame

namespace Vive.Core.Reference.Interleaving

abbrev Edges := List (Bool × Row)

def WordArg (s : Row) : Arg → Prop
  | .lit _ => True
  | .reg i => s[i]! = .scalar .word

instance (s : Row) (a : Arg) : Decidable (WordArg s a) := by
  cases a <;> unfold WordArg <;> infer_instance

private theorem read (held : s[i]! = some x) : liveAt s i = .ok x := by
  simp only [liveAt,← CallInventory.value_eq_join,held]

private theorem Realizes.word (h : Realizes args a s) (valid : WordArg a operand) :
    ∃ n, readArg s operand = .ok n := by
  cases operand with
  | lit n => exact ⟨n,rfl⟩
  | reg i =>
    have value := h.slot i
    rw [show a[i]! = _ from valid] at value
    obtain ⟨v,slot,inside⟩ := value
    cases v <;> try contradiction
    rename_i n
    exact ⟨n,by simp [readArg,read slot,bind,Except.bind,pure,Except.pure]⟩

private theorem Realizes.view (h : Realizes args a s) (kind : a[i]! = .bytes root edit) :
    ∃ v, args[root]! = some (.byteView v) ∧ readByteView s i = .ok v := by
  have value := h.slot i
  rw [kind] at value
  obtain ⟨v,initial,same⟩ := value
  exact ⟨v,initial,by simp [readByteView,read (same.trans initial),bind,Except.bind,pure,Except.pure]⟩

private theorem Realizes.words (h : Realizes args a s) (kind : a[i]! = .words root) :
    ∃ xs n, readWords s i = .ok xs ∧ readLength s i = .ok n := by
  have value := h.slot i
  rw [kind] at value
  rcases value.2 with ⟨xs,hx⟩|⟨_,xs,hx⟩
  · exact ⟨xs,xs.size,by simp [readWords,readLength,read hx,bind,Except.bind,pure,Except.pure]⟩
  · exact ⟨xs.toSubarray,xs.size,by simp [readWords,readLength,read hx,bind,Except.bind,pure,Except.pure]⟩

def hasLength (c : Cell) := c matches .words .. | .bytes .. | .slice ..

private theorem Realizes.length (h : Realizes args a s) (len : hasLength a[i]!) :
    ∃ n, readLength s i = .ok n := by
  cases eq : a[i]! <;> simp [eq,hasLength] at len
  case words => obtain ⟨_,_,_,ok⟩ := h.words eq; exact ⟨_,ok⟩
  case bytes =>
    have cell := h.slot i
    rw [eq] at cell
    obtain ⟨v,hv,same⟩ := cell
    exact ⟨v.length,by simp [readLength,read (same.trans hv),bind,Except.bind,pure,Except.pure]⟩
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

/-- A rule predicts all possible successor rows. The whole-body check
    verifies token conservation and the declared return at every visited row. -/
inductive Rule (entry a : Row) : Op → Edges → Prop where
  | set (h : WordArg a x) : Rule entry a (.set d x) [(true,a.set! d (.scalar .word))]
  | bin (hx : WordArg a x) (hy : WordArg a y) :
      Rule entry a (.bin f d x y) [(true,a.set! d (.scalar .word))]
  | cmp (hx : WordArg a x) (hy : WordArg a y) : Rule entry a (.cmp f x y) [(true,a),(false,a)]
  | copy (h : a[i]! = .scalar k) : Rule entry a (.scalar d (.copy i)) [(true,a.set! d (.scalar k))]
  | project (h : a[i]!.fields? = some fields) (readable : fields.lookup path = some k) :
      Rule entry a (.scalar d (.project i ⟨true,path⟩)) [(true,a.set! d (.scalar k))]
  | cell (h : a[i]! = .slice j fields) (idx : WordArg a x) :
      Rule entry a (.borrowCell d i x) [(true,a.set! d (.derived j fields)),(false,a)]
  | release (h : a[i]! = .derived j fields) : Rule entry a (.drop i) [(true,a.set! i .empty)]
  | expire : Rule entry a (.endLoans xs) [(true,vacate a xs)]
  | widen (h : a[i]! = .scalar .octet) :
      Rule entry a (.scalar d (.wordOfOctet i)) [(true,a.set! d (.scalar .word))]
  | move (h : a[i]!.present = true) :
      Rule entry a (.move i d) [(true,(a.set! i .empty).set! d a[i]!)]
  | clear : Rule entry a (.clear i) [(true,a.set! i .empty)]
  | unpack (h : a[i]! = .boxed j) :
      Rule entry a (.unpack i [d]) [(true,(a.set! i .empty).set! d (.payload j))]
  | pack (h : a[i]! = .payload j) :
      Rule entry a (.pack d [i]) [(true,(a.set! i .empty).set! d (.boxed j))]
  | length (h : hasLength a[i]!) : Rule entry a (.len d i) [(true,a.set! d (.scalar .word))]
  | words (h : a[i]! = .words j) (idx : WordArg a x) :
      Rule entry a (.load d i x) [(true,a.set! d (.scalar .word)),(false,a)]
  | load (h : a[i]! = .bytes j edit) (idx : WordArg a x) :
      Rule entry a (.byteLoad d i x l) [(true,a.set! d (.scalar .word)),(false,a)]
  | store (h : a[i]! = .bytes j true) (right : entry[j]! = .bytes j true)
      (idx : WordArg a x) (value : WordArg a y) :
      Rule entry a (.byteStore i x y l) [(true,a),(false,a)]

def classify (entry a : Row) : (op : Op) → Option {e : Edges // Rule entry a op e}
  | .set _ x => if h : WordArg a x then some ⟨_,.set h⟩ else none
  | .bin _ _ x y => if h : WordArg a x ∧ WordArg a y then some ⟨_,.bin h.1 h.2⟩ else none
  | .cmp _ x y => if h : WordArg a x ∧ WordArg a y then some ⟨_,.cmp h.1 h.2⟩ else none
  | .scalar _ (.copy i) =>
    match h : a[i]! with | .scalar _ => some ⟨_,.copy h⟩ | _ => none
  | .scalar _ (.project i ⟨true,path⟩) =>
    match h : a[i]!.fields? with
    | some fields =>
      match readable : fields.lookup path with
      | some _ => some ⟨_,.project h readable⟩
      | none => none
    | _ => none
  | .borrowCell _ i x =>
    match h : a[i]! with
    | .slice .. => if idx : WordArg a x then some ⟨_,.cell h idx⟩ else none
    | _ => none
  | .drop i => match h : a[i]! with | .derived .. => some ⟨_,.release h⟩ | _ => none
  | .endLoans _ => some ⟨_,.expire⟩
  | .scalar _ (.wordOfOctet i) => if h : a[i]! = .scalar .octet then some ⟨_,.widen h⟩ else none
  | .move i _ => if h : a[i]!.present then some ⟨_,.move h⟩ else none
  | .clear _ => some ⟨_,.clear⟩
  | .unpack i [_] => match h : a[i]! with | .boxed _ => some ⟨_,.unpack h⟩ | _ => none
  | .pack _ [i] => match h : a[i]! with | .payload _ => some ⟨_,.pack h⟩ | _ => none
  | .len _ i => if h : hasLength a[i]! then some ⟨_,.length h⟩ else none
  | .load _ i x =>
    match h : a[i]! with
    | .words .. => if idx : WordArg a x then some ⟨_,.words h idx⟩ else none
    | _ => none
  | .byteLoad _ i x _ =>
    match h : a[i]! with
    | .bytes .. => if idx : WordArg a x then some ⟨_,.load h idx⟩ else none
    | _ => none
  | .byteStore i x y _ =>
    match h : a[i]! with
    | .bytes j true => if ok : entry[j]! = .bytes j true ∧ WordArg a x ∧ WordArg a y then
        some ⟨_,.store h ok.1 ok.2.1 ok.2.2⟩ else none
    | _ => none
  | _ => none

private theorem target (h : liveAt slots i = .ok (.reference x)) :
    readPlace slots i ⟨true,[]⟩ = .ok x := by
  unfold readPlace
  change ((do let v ← liveAt slots i; _) >>= _) = _
  simp [h,bind,Except.bind,pure,Except.pure]
  rfl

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

theorem Rule.sound (rule : Rule entry a op edges) (h : Realizes args a s) (held : Backed args m) :
    ∃ out row, runOp policy s m op = .ok out ∧ (out.ok,row) ∈ edges ∧
      Realizes args row out.slots ∧ Confined (writes entry args) m out.mem := by
  have unchanged (b : Bool) : (b,a) ∈ [(true,a),(false,a)] := by cases b <;> simp
  cases rule with
  | @set x d hx =>
    obtain ⟨w,hw⟩ := h.word hx
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,hw,bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,h.put d ⟨.word w,rfl,True.intro⟩,.refl⟩
  | @bin x y f d hx hy =>
    obtain ⟨u,hu⟩ := h.word hx
    obtain ⟨v,hv⟩ := h.word hy
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,hu,hv,bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,h.put d ⟨.word (f.eval u v),rfl,True.intro⟩,.refl⟩
  | @cmp x y f hx hy =>
    obtain ⟨u,hu⟩ := h.word hx
    obtain ⟨v,hv⟩ := h.word hy
    exact ⟨⟨f.eval u v,s,m⟩,a,by simp [runOp,hu,hv,bind,Except.bind,pure,Except.pure],unchanged _,h,.refl⟩
  | @copy i d k kind =>
    have cell := h.slot i
    rw [kind] at cell
    obtain ⟨v,loc,ok⟩ := cell
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,scalarResult,read loc,bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,h.put d ⟨v,rfl,ok⟩,.refl⟩
  | project kind readable =>
    obtain ⟨_,loc,shape⟩ := h.target kind
    obtain ⟨value,loaded,ok⟩ := descend (target loc) (shape _ _ readable)
    simp only [PlacePath.extend,List.reverse_reverse,List.append_nil] at loaded
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,scalarResult,loaded,bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,h.put _ ⟨value,rfl,ok⟩,.refl⟩
  | @cell i _ _ _ _ kind idx =>
    have cell := h.slot i
    rw [kind] at cell
    obtain ⟨xs,lo,hi,root,same,elements⟩ := cell
    obtain ⟨n,hn⟩ := h.word idx
    have atSlot := read (same.trans root)
    cases found : (xs.toSubarray lo hi)[n.toNat]? with
    | none =>
      exact ⟨⟨false,s,m⟩,a,by simp [runOp,hn,atSlot,found,bind,Except.bind,pure,Except.pure],by simp,h,.refl⟩
    | some v =>
      exact ⟨⟨true,_,m⟩,_,by simp [runOp,hn,atSlot,found,bind,Except.bind,pure,Except.pure] <;> rfl,
        List.mem_cons_self,h.put _ ⟨_,_,_,_,v,root,rfl,found,elements _ v found⟩,.refl⟩
  | @release i j fields kind =>
    obtain ⟨_,loc,_⟩ := h.target (i := i) (fields := fields) (by rw [kind]; rfl)
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,loc,Reference.release,bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,h.put i rfl,.refl⟩
  | expire => exact ⟨_,_,rfl,List.mem_cons_self,h.vacate _,.refl⟩
  | @widen i d kind =>
    have cell := h.slot i
    rw [kind] at cell
    obtain ⟨v,loc,ok⟩ := cell
    cases v <;> try contradiction
    rename_i n
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,scalarResult,read loc,bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,h.put d ⟨.word n.toUInt64,rfl,True.intro⟩,.refl⟩
  | @move i d live =>
    obtain ⟨v,loc⟩ := Option.isSome_iff_exists.mp ((Cell.occupation (h.slot i)).trans live)
    have atInput := h.slot i
    rw [loc] at atInput
    exact ⟨⟨true,_,m⟩,_,by simp [runOp,read loc,bind,Except.bind,pure,Except.pure] <;> rfl,
      List.mem_cons_self,(h.put i (cell := .empty) rfl).put d atInput,.refl⟩
  | @clear i => exact ⟨_,_,rfl,List.mem_cons_self,h.put i rfl,.refl⟩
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
  | @words i x d j kind idx =>
    obtain ⟨v,_,hv,_⟩ := h.words kind
    obtain ⟨n,hn⟩ := h.word idx
    cases atIndex : v[n.toNat]? with
    | none => exact ⟨⟨false,s,m⟩,a,by simp [runOp,hv,hn,atIndex,bind,Except.bind,pure,Except.pure],by simp,h,.refl⟩
    | some value => exact ⟨⟨true,_,m⟩,_,by simp [runOp,hv,hn,atIndex,bind,Except.bind,pure,Except.pure] <;> rfl,
        List.mem_cons_self,h.put d ⟨.word value,rfl,True.intro⟩,.refl⟩
  | @load i x d l j edit kind idx =>
    obtain ⟨v,_,hv⟩ := h.view kind
    obtain ⟨n,hn⟩ := h.word idx
    by_cases bad : n.toNat + l.bytes > v.length
    · exact ⟨⟨false,s,m⟩,a,by simp [runOp,hv,hn,bad,bind,Except.bind,pure,Except.pure],by simp,h,.refl⟩
    · exact ⟨⟨true,_,m⟩,_,by simp [runOp,hv,hn,bad,bind,Except.bind,pure,Except.pure] <;> rfl,
        List.mem_cons_self,h.put d ⟨.word (v.wordAt m n.toNat l),rfl,True.intro⟩,.refl⟩
  | @store i j x y l kind right idx val =>
    obtain ⟨v,desc,hv⟩ := h.view kind
    obtain ⟨_,hx⟩ := h.word idx
    obtain ⟨_,hy⟩ := h.word val
    obtain ⟨ok,n,ran,allowed⟩ := Interleaving.store (policy := policy) (layout := l) hv (held j v desc) hx hy
    exact ⟨_,a,ran,unchanged _,h,allowed.weaken fun _ _ hit => ⟨j,v,right,desc,hit⟩⟩

end Vive.Core.Reference.Interleaving
