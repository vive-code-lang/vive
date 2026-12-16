-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Projection.Expansion
import ViveProofs.Parser.Family.Composed.Binding
import ViveProofs.CodeColumns.Scope.Members
import Vive.Surface.Frame.Family.Pass

/-! Nested projection preserves an original physical entry for each
    resulting code row. Its value comes from substituting the bound
    environment exactly once, before the optional lexical sort. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.Substitution (instantiate)
open Vive.Surface.Frame.Substitution renaming Bindings → Env
open Vive.Surface.Frame.CodeProjection (indent members memberLine bindMore memberStart? orderedInputs readHeader columnAliases aliasValues
  bindAliases)
open Vive.Surface.Frame.FamilyPass (original)
namespace Projection
open Vive.Surface.Frame.FamilyOutput (InstanceScope RowSelection bindKey)

/-- Each character in a surviving operand maps to its original offset. -/
theorem memberStart_exact (h : memberStart? width pos edits = some moved) (inside : offset < width) :
    edits.reverse.foldl (fun p e => e.original p) (moved+offset) = pos+offset := by
  induction edits generalizing pos with
  | nil => cases Option.some.inj h; rfl
  | cons e rest ih =>
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [memberStart?] at h
    split at h <;> (try split at h) <;> try cases h
    all_goals
      rw [ih h]
      unfold Vive.Surface.Frame.Replacement.original
      split <;> (try split) <;> omega

/-- After ordered inputs, only the projection can move this operand. -/
theorem memberStart_ordered (order : orderedInputs (arg :: rest))
    (fit : pos + width ≤ arg.start + arg.inserted) :
    memberStart? width pos (rest ++ edits) = memberStart? width pos edits := by
  induction rest generalizing arg with
  | nil => rfl
  | cons e rest ih =>
    simp only [orderedInputs,Bool.and_eq_true,decide_eq_true_eq] at order
    rw [List.cons_append,memberStart?,if_pos (Nat.le_trans fit order.1)]
    exact ih order.2 (by omega)

/-- A unique resolved name selects the same value and source as its slot. -/
theorem alias_provider (row : InstanceScope) (aliases : List (String × String))
    (has : (slot,name) ∈ aliases) (only_ : ∀ k, (k,name) ∈ aliases → k = slot)
    (value : row.values[slot]? = some v) (source : row.keys[slot]? = some s) :
    (bindAliases aliases row).values[name]? = some v ∧ (bindAliases aliases row).keys[name]? = some s := by
  unfold bindAliases aliasValues
  obtain ⟨ys,rfl⟩ : ∃ ys : List (String × String), aliases = ys.reverse := ⟨aliases.reverse,by simp⟩
  induction ys with
  | nil => contradiction
  | cons item xs ih =>
    simp only [List.reverse_cons] at has only_ ⊢
    obtain ⟨k,n⟩ := item
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases eq : n = name
    · subst n
      rw [only_ k (by simp), value, source]
      simp [bindKey]
    · have mem : (slot,name) ∈ xs.reverse := by simpa [Ne.symm eq] using has
      obtain ⟨a,b⟩ := ih mem (fun j h => only_ j (List.mem_append_left _ h))
      constructor
      · cases row.values[k]? <;> simpa [Std.HashMap.getElem?_insert,eq,Ne.symm eq] using a
      · cases row.keys[k]? <;> simp only [bindKey]
        all_goals (try split) <;> simpa [bindKey,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,eq,Ne.symm eq] using b

def Preserves (P : Env → Prop) (env : Env) (names : List (String × String)) : Vive.Surface.Frame.FamilyDirective.Action → Prop
  | .binding key value => P (env.insert key value)
  | .rows f _ => ∀ vs ∈ f.rows.toList, P (aliasValues names (env.insertMany (Vive.Surface.Frame.Substitution.columns f.names vs)))

structure Binds (P : Env → Prop) (codes : Vive.Surface.Frame.Codes) (path : String) : Prop where
  render : ∀ grouped env row, P env → P ((Vive.Surface.Frame.CodeProjection.cellBindings grouped env row).getD env)
  extend : ∀ lines r (env : InstanceScope) prev stop d, P env.values →
    Choice (lexicalScope codes env) path lines r env.values prev (some (stop,d)) →
      Preserves P env.values ((columnAliases codes.fragmentSites env.values (readHeader path lines r)).getD []) d

/-- A supplied physical row keeps its substitution. A projected member
    shares cells only with operands from the same source and scope. -/
def Entry (source : ExpandedRow → Prop) (grouped : Bool) (row : ExpandedRow) (margin : Nat) (env : Env)
    (x : ExpandedRow) :=
  let bound := boundRow margin env row
  x = bound ∨ ∃ more : List ExpandedRow, (∀ r ∈ more, source r) ∧ indent row = margin ∧
    ¬Vive.Surface.Frame.FamilyFragment.invokes bound ∧
    ∃ scope sites, x ∈ members grouped bound (more.map (bindMore margin env)) scope sites

theorem Entry.include_ (h : Entry src grouped row margin env x) (all_ : ∀ r, src r → dest r) :
    Entry dest grouped row margin env x := by
  rcases h with eq|⟨more,part,same⟩
  · exact .inl eq
  · exact .inr ⟨more,fun r m => all_ _ (part r m),same⟩

/-- Recording the owner of a projected operand preserves its spelling and column map. -/
structure Recorded (active : Bool) (row out : ExpandedRow) : Prop where
  bare : active = false → out = row
  text : out.text = row.text
  number : out.origin.number = row.origin.number
  changes : out.origin.changes = row.origin.changes

private theorem placed_member (hit : x ∈ placed scope rows) :
    ∃ raw ∈ rows, Recorded scope.source?.isSome raw x := by
  obtain ⟨raw,mem,rfl⟩ := List.mem_map.mp hit
  refine ⟨raw,mem,?_⟩
  unfold InstanceScope.locate
  cases scope.source? with
  | none => exact ⟨fun _ => rfl,rfl,rfl,rfl⟩
  | some entry =>
    obtain ⟨author,lines⟩ := entry
    cases author <;> exact ⟨by simp,rfl,rfl,rfl⟩

def Captured (grouped active : Bool) (before : List ExpandedRow) (P : Env → Prop) (x : ExpandedRow) :=
  ∃ row ∈ before, ∃ env margin, P env ∧ margin ≤ indent row ∧
    ∃ raw, Entry (· ∈ before) grouped row margin env raw ∧ Recorded active raw x

theorem Captured.include_ (h : Captured grouped active xs P r) (all_ : ∀ x ∈ xs, x ∈ ys) :
    Captured grouped active ys P r := by
  obtain ⟨x,mem,env,m,ok,fit,raw,entry,loc⟩ := h
  exact ⟨x,all_ _ mem,env,m,ok,fit,raw,entry.include_ all_,loc⟩

theorem origin (plan : Rows grouped codes path lines sites env prev margin xs ys)
    (ok : Binds P codes path) (valid : P env.values) (hit : x ∈ ys) :
    Captured grouped env.source?.isSome xs P x := by
  let one := fun env prev m xs ys (_ : Rows grouped codes path lines sites env prev m xs ys) =>
    P env.values → x ∈ ys → Captured grouped env.source?.isSome xs P x
  let many := fun env f names m xs vs ys (_ : Copies grouped codes path lines sites env f names m xs vs ys) =>
    (∀ v ∈ vs, P (aliasValues names (env.values.insertMany (Vive.Surface.Frame.Substitution.columns f.names v.1)))) →
    x ∈ ys → Captured grouped env.source?.isSome xs P x
  refine Rows.rec (motive_1:=one) (motive_2:=many) ?_ ?_ ?_ ?_ ?_ ?_ plan valid hit
  · intros; simp [one]
  · intro r m env prev tail body next out aligned _ cut _ ih valid hit
    rcases List.mem_append.mp hit with h|h
    · obtain ⟨raw,h,mark⟩ := placed_member h
      have fromBody (t) (mem : t ∈ body) : t ∈ r::tail :=
        .tail _ (cut.source.symm ▸ List.mem_append_left _ mem)
      have cells : P (rowBindings grouped m env.values r) := ok.render grouped env.values _ valid
      unfold payload at h
      dsimp only at h
      split at h
      next call =>
        rcases List.mem_cons.mp h with eq|part
        · exact ⟨r,.head _,_,m,cells,by omega,raw,.inl eq,mark⟩
        · obtain ⟨line,mem,rfl⟩ := List.mem_map.mp part
          exact ⟨line,fromBody _ mem,_,min m (indent line),cells,Nat.min_le_right ..,_,.inl rfl,mark⟩
      next plain => exact ⟨r,.head _,_,m,cells,by omega,raw,.inr ⟨body,fromBody,aligned,plain,env,codes.fragmentSites,h⟩,mark⟩
    · exact (ih valid h).include_ (fun _ v => .tail _ (cut.source.symm ▸ List.mem_append_right _ v))
  · intro r m env prev stop key value tail out _ sel _ rest valid hit
    exact (rest (ok.extend _ _ _ _ _ _ valid sel) hit).include_ (fun _ m => .tail _ (List.dropWhile_subset _ m))
  · intro r m env prev stop f test first body next names expanded out tail _ sel cut aliases _ _ inner rest valid hit
    rcases List.mem_append.mp hit with h|h
    · have allowed := ok.extend _ _ _ _ _ _ valid sel
      rw [aliases] at allowed
      have rows : ∀ v ∈ f.rows.toList.zipIdx, P (aliasValues names (env.values.insertMany (Vive.Surface.Frame.Substitution.columns f.names v.1))) := by
        rintro ⟨v,j⟩ hit
        obtain ⟨_,_,eq⟩ := List.mem_zipIdx hit
        rw [eq]
        exact allowed _ (List.getElem_mem _)
      exact (inner rows h).include_ (fun _ v => .tail _ (List.dropWhile_subset _ (cut.source.symm ▸ List.mem_append_left _ v)))
    · exact (rest valid h).include_ (fun _ v => .tail _ (List.dropWhile_subset _ (cut.source.symm ▸ List.mem_append_right _ v)))
  · intros; simp [many]
  · intro names m body rows env f tail out values _ _ left right valid hit
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp valid
    rcases List.mem_append.mp hit with h|h
    · have same : ((env.plan f lines).select values.1 values.2).source?.isSome = env.source?.isSome := by
        cases owner : env.source? <;> cases sites : f.sites <;> simp [InstanceScope.plan,owner,sites]
      rw [←same]
      rw [←Composed.row_values (rows := lines) env f values.1 values.2] at one
      exact left one h
    · exact right more h

theorem spelling (hit : Entry src grouped row m env x) :
    let head := boundRow m env row
    x = head ∨ ∃ (cells : List String) (role : Vive.Surface.Frame.RowRole),
      (∃ rows : List ExpandedRow, (∀ r ∈ rows, src r) ∧
        cells ⊆ (memberLine grouped head (rows.map (bindMore m env))).words) ∧
      x = {text := "  " ++ String.intercalate " " cells, origin := {number:=head.origin.number,role}} := by
  rcases hit with eq | ⟨args,more,_,_,scope,sites,made⟩
  · exact .inl eq
  unfold members at made
  split at made
  · exact .inl (List.mem_singleton.mp made)
  obtain ⟨child,mem,rfl⟩ := List.mem_map.mp made
  refine .inr ⟨_,_,⟨args,more,?_⟩,rfl⟩
  split at mem
  · exact (ViveProofs.CodeColumns.Members.origin mem).tokens
  · cases List.mem_singleton.mp mem; exact List.Subset.refl _

def Authored (lines : Array String) (r : ExpandedRow) :=
  ∃ i, ∃ hi : i < lines.size, r = original (i+1) lines[i]

def intro (file : String) (lines : Array String) (pos : Nat) (row : ExpandedRow) :=
  ∃ data out, Intro file ((Vive.Source.catalogWords lines[pos]!.toSubstring).drop 1) (Vive.Source.RowHead.begins lines[pos]!.toSubstring ["pub"]) (pos+1) data out ∧ row ∈ out.toList

private theorem afterHeader (hit : r ∈ content lines pos stop) : pos+1 < r.origin.number := by
  obtain ⟨⟨_,_⟩,mem,eq⟩ := List.mem_filterMap.mp hit
  dsimp only at eq
  split at eq <;> try contradiction
  cases eq
  exact (List.mem_zipIdx mem).1

theorem row_origin (plan : Expansion path lines pos previous fs books index stop ys scope move) (ok : Binds P index.codes path)
    (valid : P scope.values) (m : x ∈ ys) :
    intro path lines pos x ∨
      (∃ n rest first, Schema (content lines pos n) first rest ∧ x = Vive.Surface.Frame.CodeProjection.bindColumns scope first) ∨
      (∃ j, ∃ hj : j < lines.size, pos < j ∧ ∃ env margin, P env ∧
        ∃ raw placed_, Entry (Authored lines) ((Vive.Surface.Frame.CodeProjection.rawHeader lines pos).head? != some "table")
          {text:=lines[j],origin:={number:=j+1}} margin env raw ∧ Recorded scope.source?.isSome raw placed_ ∧
          Piece ((Vive.Surface.Frame.CodeProjection.rawHeader lines pos).head? != some "table") path index.codes placed_ x) := by
  obtain ⟨n,schema,rest,expanded,entries,head,_,live,_,slice,_,_,_,rows,order,title,rfl⟩ := plan
  rw [List.mem_append] at m
  rcases m with pre|data
  · exact .inl ⟨_,_,title,pre⟩
  have parts : x = Vive.Surface.Frame.CodeProjection.bindColumns scope schema ∨ x ∈ entries.toList := by
    unfold dataRows at data
    by_cases layout : (layoutAt lines pos).isSome
    · rw [if_pos layout] at data
      exact .inr data
    · rw [if_neg layout,Array.toList_append,List.mem_append] at data
      rcases data with hd|entry
      · left
        unfold headerRows at hd
        split at hd <;> simp at hd; exact hd
      · exact .inr entry
  rcases parts with eq | entry
  · exact .inr (.inl ⟨n,rest,schema,slice,eq⟩)
  · have here : x ∈ expanded := by
      split at order
      · exact order.1.mem_iff.mp entry
      · rwa [order] at entry
    obtain ⟨raw,prepared,rows,spliced,rfl⟩ := rows
    obtain ⟨old,before,derived⟩ := materialized spliced here
    obtain ⟨r,found,env,margin,env_,_,before_,eq,mark⟩ := origin rows ok valid before
    obtain ⟨i,hi,rfl⟩ := member (slice.candidate found)
    have after_ : pos < i := Nat.lt_of_succ_lt_succ (afterHeader (slice.candidate found))
    exact .inr (.inr ⟨i,hi,after_,env,_,env_,before_,old,eq.include_ (fun _ hit => member (slice.candidate hit)),mark,derived⟩)

theorem intro_site (h : intro path lines pos row) : row.origin = {number:=pos+1} := by
  obtain ⟨data,rs,title,mem⟩ := h
  unfold Intro at title
  split at title
  · obtain ⟨_,_,rfl⟩ := title
    rw [Array.toList_map] at mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  · rw [title] at mem
    cases List.mem_singleton.mp mem
    rfl

end Projection

end ViveProofs.Parser.Family
