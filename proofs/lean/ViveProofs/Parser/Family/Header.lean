-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Counted

/-! Exact syntax and cursor boundary of a static family selection.
    Bound names are distinct, every row has the same width, and
    an index is the row's position in the selected table. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame.Family (Binders)

def noOrdinal (tuple : Bool) (s : Cursor) := tuple || (token s (if (token s).text == "{" then 3 else 1)).text != ","

def Ordinal (tuple joined : Bool) (s : Cursor) (index : Option String) (t : Cursor) :=
  if noOrdinal tuple s then none = index ∧ s = t
  else ∃ name u, Binder joined s name u ∧ (token u).text = "," ∧ some name = index ∧ advance u = t

theorem ordinal_iff : Reads (Frame.Family.index? tuple joined) s index t ↔ Ordinal tuple joined s index t := by
  simp only [Frame.Family.index?,Ordinal,reads_bind,reads_peek,reads_peekAt,reads_pure,reads_ite,
    reads_expect,binder_iff,and_assoc,exists_and_left,exists_eq_left']
  by_cases no : noOrdinal tuple s
  all_goals unfold noOrdinal at no
  all_goals simp only [noOrdinal,no,if_true,if_false] <;> simp

theorem Ordinal.span (h : Ordinal tuple joined s index t) : Span s t := by
  unfold Ordinal at h
  split at h
  · rw [←h.2]; exact .refl
  · obtain ⟨_,_,name,_,_,rfl⟩ := h
    exact name.span.1.trans .advance

def Head (joined : Bool) (s : Cursor) (b : Binders) (t : Cursor) :=
  ∃ u v, Probe true "(" s b.tuple u ∧ Ordinal b.tuple joined u b.index? v ∧
    Parameters b.tuple v b.fields.toList t joined true ∧ b.fresh

theorem head_iff : Reads (Frame.Family.binders joined) s b t ↔ Head joined s b t := by
  have op : ∀ {a b c}, Reads (accept "(") a b c ↔ Probe true "(" a b c := by
    intro a b c; exact probe_iff (enabled:=true)
  have finish (b : Binders) (s t : Cursor) (v : Binders) :
      Reads (do
        unless b.fresh do syntaxError (← peek) "duplicate family parameter"
        return b) s v t ↔ b.fresh ∧ b = v ∧ s = t := by
    by_cases ok : b.fresh <;> simp [ok]
  simp only [Frame.Family.binders,Head,reads_bind,op,ordinal_iff,parameters_iff,finish]
  constructor
  · rintro ⟨_,u,a,_,v,pos,_,_,names,ok,rfl,rfl⟩
    exact ⟨u,v,a,pos,names,ok⟩
  · rintro ⟨u,v,a,pos,names,ok⟩
    exact ⟨b.tuple,u,a,b.index?,v,pos,b.fields,t,names,ok,rfl,rfl⟩

theorem Head.span (h : Head joined s b t) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨u,v,op,ord,p,_⟩ := h
  have rest := op.span.trans ord.span
  exact ⟨rest.trans p.span.1,Nat.lt_of_le_of_lt rest.2 p.span.2⟩

theorem Head.fields (h : Head joined s b t) : 0 < b.fields.size := by
  obtain ⟨_,_,_,_,names,_⟩ := h
  exact List.length_pos_iff.mpr names.nonempty

theorem Head.names (h : Head joined s b t) : (b.names.toList.filter (· != "_")).Nodup ∧ 0 < b.names.size := by
  have pos := h.fields
  obtain ⟨_,_,_,_,p,ok⟩ := h
  cases i : b.index? with
  | none => simpa [Binders.names,i,Frame.Family.boundNames] using And.intro p.distinct pos
  | some key =>
    simp only [Binders.fresh,i,Option.isNone_some,Bool.false_or,CoreSyntax.allDistinct_iff] at ok
    unfold List.Nodup at ok
    rw [List.pairwise_map] at ok
    exact ⟨ok.imp (by intro a b ne eq; exact ne (congrArg _ eq)),by simp [Binders.names,i]; omega⟩

theorem row_position (b : Binders) (picked : row ∈ (b.family rows).rows.toList) :
    ∃ (i : Nat) (live : i < rows.size), row = if b.index?.isSome then #[toString i] ++ rows[i] else rows[i] := by
  unfold Binders.family at picked
  by_cases numbered : b.index?.isSome <;> simp only [numbered,if_true,if_false] at picked ⊢
  · obtain ⟨i,live,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp picked)
    rw [Array.getElem_mapIdx] at eq
    exact ⟨i,by simpa using live,eq.symm⟩
  · obtain ⟨i,live,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp picked)
    exact ⟨i,live,eq.symm⟩

def LoopHead (joined splice : Bool) (s : Cursor) (b : Binders) (t : Cursor) :=
  (token s).text = "static" ∧ (token (advance s)).text = (if splice then "expand" else "for") ∧
    ∃ u, Head joined (advance (advance s)) b u ∧ (token u).text = "in" ∧ advance u = t

theorem LoopHead.span (h : LoopHead joined splice s b t) : Span s t := by
  obtain ⟨_,_,_,head,_,rfl⟩ := h
  exact Span.advance.trans (Span.advance.trans (head.span.1.trans Span.advance))

theorem loopHead_iff : Reads (Frame.Family.loopHead joined splice) s b t ↔ LoopHead joined splice s b t := by
  simp [Frame.Family.loopHead,head_iff,LoopHead,and_assoc,exists_and_left]
  intro _ _
  constructor
  · rintro ⟨_,u,head,mark,next_,rfl⟩; exact ⟨u,head,mark,next_⟩
  · rintro ⟨u,head,mark,next_⟩; exact ⟨b,u,head,mark,next_,rfl⟩

def capture (scope : Option Frame.Family.Scope) (s : Cursor) :=
  scope.any (fun env => env.bindings?.isSome || !env.sites.isEmpty) && (token s).text == "["

def HeaderRows (scope : Option Frame.Family.Scope) (tuple : Bool) (n : Nat) (s : Cursor)
    (rows : Array (Array String)) (t : Cursor) :=
  if capture scope s then Literal n s rows t else SelectRows scope tuple n s rows t

theorem HeaderRows.span (h : HeaderRows scope tuple n s rows t) (positive : 0 < n) : Span s t ∧ s.pos < t.pos := by
  unfold HeaderRows at h
  split at h <;> exact h.span positive

theorem HeaderRows.width (h : HeaderRows scope tuple n s rows t) (positive : 0 < n)
    (present : xs ∈ rows.toList) : xs.size = n := by
  unfold HeaderRows at h
  split at h
  · obtain ⟨_,_,row⟩ := h.row present
    exact row.1
  · exact h.width positive present

theorem HeaderRows.kind (h : HeaderRows scope tuple n s rows t) :
    Counted n s rows t scope ∨ Table scope tuple n s rows t := by
  unfold HeaderRows at h
  split at h
  · exact .inr (.inl h)
  · exact h.imp_right And.right

def Delivered (scope : Option Frame.Family.Scope) (b : Binders) (s t : Cursor)
    (rows : Array (Array String)) (f : Frame.Family) :=
  if capture scope s then
    ∃ cells, ItemLiteral LocatedValue b.fields.size s cells t ∧ rows = cells.map (·.map Prod.fst) ∧ f = b.located cells
  else f = b.catalog scope (token s) rows

theorem Delivered.value (h : Delivered scope b s t rows f) :
    f.names = b.names ∧ f.rows = (b.family rows).rows := by
  unfold Delivered at h
  split at h
  · obtain ⟨_,_,rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  · subst f; exact ⟨rfl,rfl⟩

/-- The shared index retains each named cell’s site, even for repeated keys. -/
theorem literal_site (b : Binders) (rows : Array (Array (String × Frame.CellSite)))
    (row : Array (String × Frame.CellSite)) (selected : rows[i]? = some row)
    (complete : b.fields.size = row.size) (k : String) :
    ((b.located rows).origins i).get? k =
      (Std.HashMap.ofList (b.fields.toList.zip (row.toList.map Prod.snd)))[k]? := by
  simp only [Binders.located,Frame.Family.origins,Frame.RowSites.get?,selected,Option.map_some,Option.bind_some]
  let at_ (i : Nat) := row[i]?.map Prod.snd
  have go (xs : List String) (n : Nat) (enough : n + xs.length ≤ row.size)
      (a : Std.HashMap String Nat) (b : Std.HashMap String Frame.CellSite)
      (h : a[k]?.bind at_ = b[k]?) :
      (a.insertMany (xs.zipIdx n))[k]?.bind at_ =
        (b.insertMany (xs.zip ((row.toList.drop n).map Prod.snd)))[k]? := by
    induction xs generalizing n a b with
    | nil => simpa using h
    | cons name rest ih =>
      have live : n < row.size := by simp at enough; omega
      rw [List.drop_eq_getElem_cons (show n < row.toList.length by simpa using live)]
      simp only [List.zipIdx_cons,Array.getElem_toList,List.map_cons,List.zip_cons_cons,Std.HashMap.insertMany_cons]
      apply ih (n+1) (by simp at enough; omega)
      rw [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_insert]
      split <;> simp_all [at_]
  rw [Vive.Analysis.Indexed.positions_eq,List.map_id]
  change (({} : Std.HashMap String Nat).insertMany b.fields.toList.zipIdx)[k]?.bind at_ =
    (({} : Std.HashMap String Frame.CellSite).insertMany (b.fields.toList.zip (row.toList.map Prod.snd)))[k]?
  simpa [at_] using go b.fields.toList 0 (by simp [complete]) {} {} (by simp)

/-- Only fields of a tracked catalog have its selector's lexical site. -/
theorem catalog_site (scope : Option Frame.Family.Scope) (b : Binders) (first : Token) (rows : Array (Array String))
    (key : String) (i : Nat) :
    ((b.catalog scope first rows).origins i).get? key =
      if scope.any (fun s => s.bindings?.isSome || !s.sites.isEmpty) && Frame.Family.namedSource first.text && b.fields.contains key
      then some {toSite := first.toSite} else none := by
  unfold Frame.Family.Binders.catalog Frame.Family.Scope.tracksSites Frame.Family.origins
  cases scope.any (fun s => s.bindings?.isSome || !s.sites.isEmpty) && Frame.Family.namedSource first.text
  · simp [Frame.RowSites.get?]
  · cases pos : b.index? <;> by_cases mem : key ∈ b.fields <;>
      simp [Frame.RowSites.get?,Frame.Family.Binders.family,Frame.Family.Binders.names,pos,mem]
    exact Ne.symm

theorem delivered_iff (b : Binders) : Reads (b.select scope) s f t ↔
    ∃ rows, HeaderRows scope b.tuple b.fields.size s rows t ∧ Delivered scope b s t rows f := by
  unfold Binders.select Frame.Family.Scope.tracksSites HeaderRows Delivered
  simp only [reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left']
  by_cases yes : capture scope s
  · simp only [capture] at yes
    simp only [capture,yes,↓reduceIte,reads_bind,readLiteral_iff locatedValue_iff,reads_pure]
    constructor
    · rintro ⟨cells,_,items,rfl,rfl⟩
      exact ⟨_,items.values,cells,items,rfl,rfl⟩
    · rintro ⟨_,_,cells,items,_,rfl⟩
      exact ⟨cells,t,items,rfl,rfl⟩
  · simp only [capture] at yes
    simp [capture,yes,selectRows_iff,eq_comm,and_assoc,exists_and_left]

def Header (scope : Option Frame.Family.Scope) (s : Cursor) (f : Frame.Family) (t : Cursor) (splice := false) :=
  (token s).text = "static" ∧ (token (advance s)).text = (if splice then "expand" else "for") ∧
    ∃ b v rows, Head scope.isSome (advance (advance s)) b v ∧ (token v).text = "in" ∧
      HeaderRows scope b.tuple b.fields.size (advance v) rows t ∧ Delivered scope b (advance v) t rows f

theorem header_iff : Reads (Frame.familyHeader scope splice) s f t ↔ Header scope s f t splice := by
  simp only [Frame.familyHeader,reads_bind,loopHead_iff,delivered_iff,Header,LoopHead]
  constructor
  · rintro ⟨b,_,⟨start,loop,v,h,mark,rfl⟩,rows,table,made⟩
    exact ⟨start,loop,b,v,rows,h,mark,table,made⟩
  · rintro ⟨start,loop,b,v,rows,h,mark,table,made⟩
    exact ⟨b,_,⟨start,loop,v,h,mark,rfl⟩,rows,table,made⟩

theorem Header.names (h : Header scope s f t splice) : (f.names.toList.filter (· != "_")).Nodup ∧ 0 < f.names.size := by
  obtain ⟨_,_,_,_,_,head,_,_,made⟩ := h
  rw [made.value.1]
  exact head.names

theorem Header.width (h : Header scope s f t splice) (present : row ∈ f.rows.toList) : row.size = f.names.size := by
  obtain ⟨_,_,b,_,rs,head,_,table,made⟩ := h
  rw [made.value.1]
  rw [made.value.2] at present
  obtain ⟨i,live,rfl⟩ := row_position b present
  have width := table.width head.fields (Array.mem_toList_iff.mpr (Array.getElem_mem live))
  cases val : b.index? <;> simp [Binders.family,Binders.names,val,width]

theorem Header.span (h : Header scope s f t splice) : Span s t ∧ s.pos + 5 ≤ t.pos := by
  obtain ⟨_,_,_,v,_,head,_,tb,_⟩ := h
  obtain ⟨table,lt⟩ := tb.span head.fields
  obtain ⟨names,advance_⟩ := head.span
  refine ⟨(Span.advance.trans .advance).trans (names.trans (Span.advance.trans table)),?_⟩
  change v.pos+1 < t.pos at lt
  change s.pos+1+1 < v.pos at advance_
  omega

end ViveProofs.Parser.Family
