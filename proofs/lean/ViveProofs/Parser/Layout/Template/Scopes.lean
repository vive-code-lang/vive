-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Template.Binding

namespace ViveProofs.Parser.Layout.Template
open Vive.Surface
open Frame.RowBinding (remember InnerRows)

private theorem inserted (env : Frame.Substitution.Bindings) (cells : List (String × String)) (k : String) :
    (env.insertMany cells)[k]? = ((({} : Frame.Substitution.Bindings).insertMany cells)[k]? <|> env[k]?) := by
  simp only [Vive.Analysis.insertMany_foldl]
  rw [←List.reverse_reverse cells]
  generalize cells.reverse = xs
  induction xs with
  | nil => simp
  | cons cell rest ih =>
    obtain ⟨name, value⟩ := cell
    rw [List.reverse_cons,List.foldl_append,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,Std.HashMap.getElem?_insert,ih]
    split <;> simp_all

/-- A nearer row shadows the same lexical name in the outer row. -/
theorem column (parent : Frame.RowBinding.Context) (f : Frame.Family) (row : Array String × Nat) (k : String) :
    (Frame.RowBinding.columns (some parent) f row).1[k]? =
      ((Frame.Substitution.environment f.names row.1)[k]? <|> parent.env[k]?) := by
  simp only [Frame.RowBinding.columns,Frame.Substitution.environment,Frame.Substitution.addColumns]
  rw [inserted]

/-- Each inner column keeps its own cell, including an absent one.
    Every other name still resolves in the enclosing selection. -/
theorem nested_site (parent : Frame.RowBinding.Context) (f : Frame.Family) (row : Array String × Nat) (k : String) :
    (Frame.RowBinding.columns (some parent) f row).2.get? k =
      if parent.sites.isNone || f.names.contains k then (f.origins row.2).get? k else parent.sites.get? k := by
  simp only [Frame.RowBinding.columns, Frame.Family.nestedSites]
  cases parent.sites with
  | none => simp
  | some previous =>
    cases sites : f.sites with
    | common site index =>
      cases site with
      | some here =>
        by_cases bound : k ∈ f.names <;> simp [Frame.Family.origins, sites, Frame.RowSites.get?, bound]
      | none =>
        simp [Frame.Family.origins, sites, Frame.RowSites.get?]
        split
        · rename_i clear
          by_cases bound : k ∈ f.names
          · obtain ⟨i,h,rfl⟩ := Array.getElem_of_mem bound
            simp [clear i h]
          · simp [bound]
        · change (if f.names.contains k then none else previous k) = _
          simp
    | cells columns rows covers =>
      rw [covers k]
      simp only [Frame.Family.origins, sites, Frame.RowSites.get?]
      cases rows[row.2]? <;> cases slot : columns[k]? <;> simp [slot]

private theorem recorded (saved : InnerRows) (shape : saved = #[] ∨ saved.size = n) (live : i < n) :
    let next := remember saved n i t stack env
    (next = #[] ∨ next.size = n) ∧ ∀ k,
      next[k]?.join = if i = k ∧ (!stack.isEmpty && t.text == "static") then some env else saved[k]?.join := by
  unfold remember
  dsimp only
  split
  · rename_i nested
    rcases shape with rfl | size
    · simp only [show (#[] : InnerRows).isEmpty = true from rfl, ↓reduceIte, Array.set!_eq_setIfInBounds]
      refine ⟨.inr (by simp),?_⟩
      intro k
      by_cases eq : i = k
      · subst k
        simp [nested,live]
      · simp [Array.getElem?_setIfInBounds,eq,Array.getElem?_replicate]
    · have full : saved.isEmpty = false := by simp [Array.isEmpty,size,show n ≠ 0 by omega]
      simp only [full,Bool.false_eq_true,↓reduceIte,Array.set!_eq_setIfInBounds]
      refine ⟨.inr (by simp [size]),?_⟩
      intro k
      by_cases eq : i = k
      · subst k
        simp [nested,size,live]
      · simp [Array.getElem?_setIfInBounds,eq]
  · rename_i ordinary
    refine ⟨shape,?_⟩
    intro k
    simp [ordinary]

private def marked (sources : Frame.RowBinding.Lexical) (sites : Frame.RowSites)
    (env : Frame.Substitution.Bindings) (ts : Array Token) (k : Nat) :=
  !(scopes sources env ts k).isEmpty && (resolvedCopy sources sites env ts k ts[k]!).text == "static"

private theorem stored (sources : Frame.RowBinding.Lexical) (sites : Frame.RowSites)
    (env : Frame.Substitution.Bindings) (ts : Array Token) (i : Nat) (out : Array Token)
    (saved : InnerRows) (shape : saved = #[] ∨ saved.size = ts.size) (at_ : k < ts.size) :
    (Frame.RowBinding.walk ts env i (scopes sources env ts i) out sites sources saved).2[k]?.join =
      if i ≤ k ∧ marked sources sites env ts k then some (bindingsAt sources env ts k) else saved[k]?.join := by
  rw [Frame.RowBinding.walk]
  split
  · rename_i live
    dsimp only
    have view := plain_view sources (bindingsAt sources env ts i) ts[i]
    rw [bindings_eq live,view.1,view.2,descend_eq live]
    rw [emitted_eq live]
    let t := resolvedCopy sources sites env ts i ts[i]
    obtain ⟨ok,write⟩ := recorded (stack:=scopes sources env ts i) (t:=t) (env:=bindingsAt sources env ts i) saved shape live
    rw [stored _ _ _ _ _ _ _ ok at_,write]
    rcases (show i < k ∨ i = k ∨ k < i by omega) with before | rfl | after
    · simp [show i ≤ k by omega,show i+1 ≤ k by omega,show i ≠ k by omega]
    · rw [if_neg (show ¬(i+1 ≤ i ∧ marked sources sites env ts i) by omega)]
      have same : marked sources sites env ts i = (!(scopes sources env ts i).isEmpty && t.text == "static") := by
        unfold marked
        rw [getElem!_pos ts i live]
      simp only [←same,Nat.le_refl,true_and]
    · simp [show ¬ i ≤ k by omega,show ¬ i+1 ≤ k by omega,show i ≠ k by omega]
  · rename_i done
    simp [show ¬i ≤ k by omega]
termination_by ts.size-i

/-- A nested directive reads exactly the environment at its original
    token, including any worker whose formal shadows a selected column. -/
theorem nested (parent f row) (raw : Array Token) (sources) (fit : i < raw.size)
    (keyword : (Frame.RowBinding.apply parent f row raw sources).1[i]!.text = "static") :
    let env := (Frame.RowBinding.columns parent f row).1
    let scope := {sources with cells := (Frame.RowBinding.columns parent f row).2}
    ((Frame.RowBinding.apply parent f row raw sources).2.inside i).env =
      bindingsAt scope env raw i := by
  intro env scope
  let ts := raw
  have live : i < ts.size := by simpa [ts] using fit
  let sites := (Frame.RowBinding.columns parent f row).2
  let bound := Frame.RowBinding.walk ts env 0 [] (Array.mkEmpty ts.size) sites scope
  change bound.1[i]!.text = "static" at keyword
  change bound.2[i]?.join.getD env = bindingsAt scope env ts i
  have model : bound.1 = (ts.toList.mapIdx (resolvedCopy scope sites env ts)).toArray := by
    apply Array.toList_inj.mp
    simpa [scopes,bound] using walk_eq scope sites env ts 0 (Array.mkEmpty ts.size) #[]
  have written : (resolvedCopy scope sites env ts i ts[i]!).text = "static" := by
    rw [model] at keyword
    simpa [getElem!_pos,live] using keyword
  have saved := stored scope sites env ts 0 (Array.mkEmpty ts.size) #[] (.inl rfl) live
  change bound.2[i]?.join = _ at saved
  rw [saved]
  by_cases clear : (scopes scope env ts i).isEmpty
  · simp [marked,clear,bindingsAt,live,point,Frame.RowBinding.bindings]
  · simp [marked,clear,written]


open Frame.RowBinding

/-- Location and interpolation choose the same lexical binding. -/
theorem hole_binding (env : Frame.Substitution.Bindings) (key : String) (braced : key.front = '{') :
    env[cellKey key]?.map (Frame.Substitution.spelling embedded) =
      Frame.Substitution.interpolation env ((key.drop 1).takeWhile (· != '}')) embedded := by
  simp [cellKey,braced,Frame.Substitution.interpolation]

/-- A selector receives names written in its own fragment and in
    the operands other fragments supplied to that invocation. -/
def receives (row : Frame.RowOrigin) (id : String × Nat) : Bool :=
  row.statement? == some id || row.fragment.any fun f =>
    f.keys.toList.any fun (_,key) => key.modules.any fun (_,m) => m.inputs?.any (·.definition == id)

private theorem any_key (f : Frame.LocalRow) (p : Frame.LocalKey → Bool) :
    (f.keys.fold (init:=false) fun found _ x => found || p x) =
        f.keys.toList.any (fun x => p x.2) := by
  rw [Std.HashMap.fold_eq_foldl_toList]
  have go (xs : List (String × Frame.LocalKey)) (b : Bool) :
      xs.foldl (fun found x => found || p x.2) b = (b || xs.any (fun x => p x.2)) := by
    induction xs generalizing b with
    | nil => simp
    | cons x xs ih => simp [ih,Bool.or_assoc]
  simpa using go f.keys.toList false

/-- For a name with a supplying fragment, only the innermost header
    selecting that name decides whether it belongs to this row. -/
theorem visible_header (scope : Lexical) {id : String × Nat}
    (first : scope.headers.find? (·.1.contains key) = some (names,line))
    (header : scope.rows[line-1]? = some row) :
    visible scope.rows scope.headers id key = receives row id := by
  unfold visible receives
  simp only [first,header,Id.run]
  by_cases own : row.statement? = some id
  · simp [own]
  · simp [own,any_key]

theorem lexical_header (scope : Lexical) (t : Token)
    (supplier : (Frame.ownerAt? scope.rows t.toSite).bind (·.inputs?) = some s)
    (first : scope.headers.find? (·.1.contains key) = some (names,line))
    (header : scope.rows[line-1]? = some row) :
    scope.free t key = (scope.precedes t row.statement? || !receives row s.definition) := by
  simp only [Lexical.free,Lexical.foreign,Lexical.before,first]
  simp [supplier,header,visible_header scope first header]

theorem earlier_input (scope : Lexical) (t : Token) {id : String × Nat}
    (first : scope.headers.find? (·.1.contains key) = some (names,line))
    (header : scope.rows[line-1]? = some row)
    (site : row.statement? = some id) (input : scope.rows[t.sourceLine-1]? = some r)
    (read : (id,.selected) ∈ (operand r t).uses r) :
    scope.free t key = true := by
  simp only [Lexical.free,Lexical.before,first,Lexical.precedes,header,Option.bind,site,input,
    Option.any_some,Bool.or_eq_true]
  exact .inl (List.any_eq_true.mpr ⟨(id,.selected),read,by simp⟩)

/-- At the same binding, a forwarded operand and a written operand
    with the same marks and supplier see the same columns. -/
theorem operand_visibility (scope : Lexical) (a b : Token) (row : Frame.RowOrigin)
    (first : scope.rows[a.sourceLine-1]? = some row)
    (second : scope.rows[b.sourceLine-1]? = some row)
    (origin : operand row a = operand row b)
    (supplier : ((Frame.ownerAt? scope.rows a.toSite).bind (·.inputs?)).map (·.definition) =
      ((Frame.ownerAt? scope.rows b.toSite).bind (·.inputs?)).map (·.definition)) :
    scope.free a key = scope.free b key := by
  have foreign : scope.foreign a key = scope.foreign b key := by
    unfold Lexical.foreign
    cases ha : (Frame.ownerAt? scope.rows a.toSite).bind (·.inputs?) <;>
      cases hb : (Frame.ownerAt? scope.rows b.toSite).bind (·.inputs?) <;>
      simp [ha, hb] at supplier ⊢ <;> rw [supplier]
  simp only [Lexical.free,Lexical.before,foreign,Lexical.precedes,Option.any_some,first,second,origin]

/-- A selected operand keeps the entire token and its site when the
    later column belongs to a different input. -/
theorem earlier_operand (scope : Lexical) (t : Token)
    (first : scope.headers.find? (·.1.contains key) = some (names,line))
    (header : scope.rows[line-1]? = some row) (earlier : scope.precedes t row.statement?)
    (name : (t.role = .ordinary ∧ t.text.contains '{' = false ∧ Frame.Family.operandKey t.text = key) ∨
      ((∃ s, t.role = .spelling s) ∨ (∃ s w, t.role = .privateWord s w)) ∧
        firstKey (envAt scope env ts i) t scope = key ∨
      ∃ m, t.role = .composed [(0,m)] ∧ m.width = t.text.length ∧ t.text.contains '{' = false ∧
        firstKey (envAt scope env ts i) t scope = key) :
    resolvedCopy scope sites env ts i t = t := by
  have active : scope.headers.isEmpty = false := by
    cases hs : scope.headers <;> simp_all
  have before : scope.before t key := by
    simp only [Lexical.before,first]
    simp [header,earlier]
  have free : scope.free t key := by simp [Lexical.free,before]
  have literal : scope.literal (envAt scope env ts i) ts i t := by
    rcases name with ⟨role,bare,rfl⟩ | ⟨⟨s,role⟩ | ⟨s,w,role⟩,rfl⟩ | ⟨m,role,width,bare,rfl⟩
    · simp [Lexical.literal,active,role,bare,free]
    · simp [Lexical.literal,active,role,before]
    · simp [Lexical.literal,active,role,before]
    · simp [Lexical.literal,active,role,width,bare,before,free]
  simp only [resolvedCopy,literal,↓reduceIte]

/-- Neither a literal nor a whole supplied syntax name can acquire a
    cell or its site from another fragment's ambient row. -/
theorem helper_literal (scope : Lexical) (t : Token)
    (supplier : (Frame.ownerAt? scope.rows t.toSite).bind (·.inputs?) = some s)
    (first : scope.headers.find? (·.1.contains key) = some (names,line))
    (header : scope.rows[line-1]? = some row) (foreign : receives row s.definition = false)
    (name : (t.role = .ordinary ∧ t.text.contains '{' = false ∧ Frame.Family.operandKey t.text = key) ∨
      ∃ m, t.role = .composed [(0,m)] ∧ m.width = t.text.length ∧ t.text.contains '{' = false ∧ Frame.privateName t.text = false ∧
        firstKey (envAt scope env ts i) t scope = key) :
    resolvedCopy scope sites env ts i t = t := by
  have guard_ := lexical_header scope t supplier first header
  simp [foreign] at guard_
  have active : scope.headers.isEmpty = false := by
    cases h : scope.headers <;> simp_all
  have literal : scope.literal (envAt scope env ts i) ts i t := by
    rcases name with ⟨role,bare,rfl⟩ | ⟨m,role,width,noHole,bare,rfl⟩
    · simp [Lexical.literal,active,role,bare,guard_]
    · simp [Lexical.literal,active,role,bare,noHole,width,guard_]
  simp only [resolvedCopy,literal,↓reduceIte]

/-- A hole cannot select a foreign column without an input from that
    invocation. Other spellings can still have a local binding. -/
theorem helper_hole (scope : Lexical) (t : Token)
    (supplier : (Frame.ownerAt? scope.rows t.toSite).bind (·.inputs?) = some s)
    (first : scope.headers.find? (·.1.contains key) = some (names,line))
    (header : scope.rows[line-1]? = some row) (foreign : receives row s.definition = false)
    (unfilled : scope.suppliedColumn s key = false)
    (hole : Frame.Family.bracedName t.text)
    (column_ : cellKey t.text = key) (present : env.contains key) :
    let bare := Frame.Family.unbraced key
    (scope.columns env t)[key]? = none ∧
      (bare ≠ key → scope.free t bare = false → (scope.columns env t)[bare]? = env[bare]?) := by
  have hidden := (visible_header scope first header).trans foreign
  have active : scope.headers.isEmpty = false := by
    cases h : scope.headers <;> simp_all
  have denied : scope.unsupplied t key := by
    simp [Lexical.unsupplied,supplier,hidden,unfilled]
  have start : t.text.front = '{' := by
    simp only [Frame.Family.bracedName,Frame.Family.inBraces,Bool.and_eq_true,beq_iff_eq] at hole
    exact hole.1.1
  intro bare
  have view : scope.columns env t = env.erase key := by
    have public_ : ('{' == Vive.Identifier.privatePrefix.front) = false := by decide
    simp [Lexical.columns,active,hole,column_,start,present,denied,public_]
  rw [view]
  refine ⟨by simp,?_⟩
  intro distinct _
  simp [Std.HashMap.getElem?_erase,Ne.symm distinct]

end ViveProofs.Parser.Layout.Template
