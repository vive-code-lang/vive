-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Template.Binding

namespace ViveProofs.Parser.Layout.Template
open Vive.Surface
open Frame.RowBinding (remember InnerRows)

open Frame Frame.RowBinding in
/-- An issued address reads the value and site of the same source
    column, including when multiple slots share a target. -/
theorem issued_column (env : Substitution.Bindings) (sites : RowSites) (slots : List (String × String))
    (chosen : slots.lookup name = some key) (cell : env[key]? = some value) :
    let result := bindSlots env sites slots
    result.1[name]? = some value ∧ result.2.get? name = sites.get? key := by
  have used : slots.isEmpty = false := by cases slots <;> simp_all
  simp only [bindSlots,used,Bool.false_eq_true,↓reduceIte]
  constructor
  · clear used
    induction slots with
    | nil => simp at chosen
    | cons slot rest ih =>
      obtain ⟨target,source⟩ := slot
      simp only [List.lookup_cons,List.foldr_cons,Std.HashMap.getElem?_insert] at *
      rw [BEq.comm (a := target)]
      split at chosen <;> simp_all [Std.HashMap.getElem!_eq_get!_getElem?]
  · cases sites <;> simp [RowSites.get?,chosen]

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

private theorem inherited (env : Frame.Substitution.Bindings) (holes : List String) (names : Array String) (k : String) :
    (holes.foldl (fun env h => if names.contains (Frame.Family.unbraced h) then env.erase h else env) env)[k]? =
      if k ∈ holes ∧ names.contains (Frame.Family.unbraced k) then none else env[k]? := by
  induction holes generalizing env with
  | nil => simp
  | cons h rest ih =>
    rw [List.foldl_cons,ih]
    by_cases same : k = h
    · subst h
      by_cases here : Frame.Family.unbraced k ∈ names <;> simp [here]
    · by_cases here : Frame.Family.unbraced h ∈ names <;>
        simp [here,same,Ne.symm same,Std.HashMap.getElem?_erase]

/-- Inner cells take priority over inherited bindings. A new bare
    column also clears the worker fallback for its name. -/
theorem column (parent : Frame.RowBinding.Context) (f : Frame.Family) (row : Array String × Nat) (k : String) :
    (Frame.RowBinding.columns (some parent) f row).1[k]? =
      ((Frame.Substitution.environment f.names row.1)[k]? <|>
       if k ∈ parent.fallback ∧ f.names.contains (Frame.Family.unbraced k) then none else parent.env[k]?) := by
  simp only [Frame.RowBinding.columns,Frame.Substitution.environment,Frame.Substitution.addColumns]
  rw [inserted,inherited]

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
    let env := (Frame.RowBinding.Lexical.boundColumns sources parent f row).1
    let scope := {sources with cells := (Frame.RowBinding.Lexical.boundColumns sources parent f row).2}
    ((Frame.RowBinding.apply parent f row raw sources).2.inside i).env =
      bindingsAt scope env (Frame.RowBinding.prepared env raw scope) i := by
  intro env scope
  let ts := Frame.RowBinding.prepared env raw scope
  have live : i < ts.size := by simpa [ts] using fit
  let sites := (Frame.RowBinding.Lexical.boundColumns sources parent f row).2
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

/-- The whole binder takes precedence. Otherwise location and interpolation
    choose the same leading hole, even with only its protected spelling. -/
theorem hole_binding (env : Frame.Substitution.Bindings) (key : String) (braced : key.front = '{') :
    env[cellKey env key]?.map (Frame.Substitution.spelling embedded) =
      (env[key]?.map (Frame.Substitution.spelling embedded) <|>
        Frame.Substitution.interpolation env ((key.dropWhile (· == '{')).takeWhile (· != '}')) embedded) := by
  simp only [cellKey,braced,beq_self_eq_true,Bool.true_and,Frame.Substitution.interpolation,
    Frame.Family.explicit?,Std.HashMap.contains_eq_isSome_getElem?]
  generalize (key.dropWhile (· == '{')).takeWhile (· != '}') = name
  cases whole : env[key]? <;> cases hole : env["{" ++ name ++ "}"]? <;> cases bare : env[name]? <;> simp_all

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
    scope.free t key =
      (scope.sibling t 0 key || scope.precedes t row.statement? && !scope.namesColumn t line key ||
        !receives row s.definition) := by
  simp only [Lexical.free,Lexical.foreign,Lexical.before,first]
  simp [supplier,header,visible_header scope first header]

/-- A use of the very input that supplies the nearest column can
    override an earlier selection of that input. -/
theorem declared_column (scope : Lexical) (t : Token) {id : String × Nat}
    (first : scope.headers.find? (·.1.contains key) = some (names,line))
    (binder : scope.rows[line-1]?.bind (·.statement?) = some id)
    (slot : (scope.supplied.lookup line).bind (·.lookup key) = some name)
    (written : scope.rows[t.sourceLine-1]? = some r)
    (same : r.statement? = some id) (use : operand r t = .bound name entry 0) :
    scope.before t key = false := by
  simp only [Lexical.before,first]
  simp [Lexical.namesColumn,Lexical.namesInput,slot,written,binder,same,use,Id.run]

theorem earlier_input (scope : Lexical) (t : Token) {id : String × Nat}
    (first : scope.headers.find? (·.1.contains key) = some (names,line))
    (header : scope.rows[line-1]? = some row)
    (site : row.statement? = some id) (input : scope.rows[t.sourceLine-1]? = some r)
    (read : (id,slot) ∈ (operand r t).parameters r)
    (distinct : scope.namesColumn t line key = false) :
    scope.free t key = true := by
  simp only [Lexical.free,Lexical.foreign,Lexical.before,first]
  have found : ((operand r t).parameters r).any (fun arg => arg.1 == id) = true :=
    List.any_eq_true.mpr ⟨(id,slot),read,by simp⟩
  simp [Lexical.precedes,header,site,input,found,distinct]

/-- At the same binding, a forwarded operand and a written operand
    with the same marks and supplier see the same columns. -/
theorem operand_visibility (scope : Lexical) (a b : Token) (row : Frame.RowOrigin)
    (first : scope.rows[a.sourceLine-1]? = some row)
    (second : scope.rows[b.sourceLine-1]? = some row)
    (origin : operand row a = operand row b) (marks : a.role = b.role)
    (supplier : ((Frame.ownerAt? scope.rows a.toSite).bind (·.inputs?)).map (·.definition) =
      ((Frame.ownerAt? scope.rows b.toSite).bind (·.inputs?)).map (·.definition)) :
    scope.free a key i = scope.free b key i := by
  have names : scope.namesInput a = scope.namesInput b := by
    funext site slot
    simp only [Lexical.namesInput, first, second, origin]
  have foreign : scope.foreign a key = scope.foreign b key := by
    unfold Lexical.foreign
    cases ha : (Frame.ownerAt? scope.rows a.toSite).bind (·.inputs?) <;>
      cases hb : (Frame.ownerAt? scope.rows b.toSite).bind (·.inputs?) <;>
      simp [ha, hb] at supplier ⊢ <;> rw [supplier]
  simp only [Lexical.free, Lexical.sibling, Lexical.before, foreign,
    Lexical.precedes, Lexical.namesColumn, Option.any_some, first, second, names, origin, marks]

private theorem frozen_worker (scope : Lexical)
    (stay : scope.before t (cellKey env (firstKey env t scope)) || scope.foreign t (cellKey env (firstKey env t scope))) :
    scope.workerColumn live env ts i t (.composed [(0,m)]) bound = bound := by
  cases live <;> simp [Lexical.workerColumn,Id.run,stay]

/-- A selected operand keeps the entire token and its site when the
    later column belongs to a different input. -/
theorem earlier_operand (scope : Lexical) (t : Token)
    (first : scope.headers.find? (·.1.contains key) = some (names,line))
    (header : scope.rows[line-1]? = some row) (earlier : scope.precedes t row.statement?)
    (distinct : scope.namesColumn t line key = false)
    (name : (t.role = .ordinary ∧ t.text.contains '{' = false ∧ t.text = key) ∨
      ((∃ s, t.role = .spelling s) ∨ (∃ s w, t.role = .privateWord s w)) ∧
        firstKey (envAt scope env ts i) t scope = key ∨
      ∃ m, t.role = .composed [(0,m)] ∧ m.width = t.text.length ∧ t.text.contains '{' = false ∧
        cellKey (envAt scope env ts i) (firstKey (envAt scope env ts i) t scope) = key) :
    resolvedCopy scope sites env ts i t = t := by
  have active : scope.headers.isEmpty = false := by
    cases hs : scope.headers <;> simp_all
  have before : scope.before t key := by
    simp only [Lexical.before,first]
    simp [header,earlier,distinct]
  have free : scope.free t key := by simp [Lexical.free,before]
  have literal : scope.literal (envAt scope env ts i) ts i t := by
    rcases name with ⟨role,bare,rfl⟩ | ⟨⟨s,role⟩ | ⟨s,w,role⟩,rfl⟩ | ⟨m,role,width,bare,rfl⟩
    · simp [Lexical.literal,active,role,bare,free]
    · simp [Lexical.literal,active,role,before]
    · simp [Lexical.literal,active,role,before]
    · simp [Lexical.literal,active,role,width,bare,before,free]
  simp only [resolvedCopy,locatedCopy,literal,↓reduceIte]
  rcases name with ⟨role,_,_⟩ | ⟨⟨_,role⟩ | ⟨_,_,role⟩,_⟩ | ⟨m,role,_,_,addr⟩
  · rw [role]; rfl
  · rw [role]; rfl
  · rw [role]; rfl
  · rw [role]; apply frozen_worker
    simp [addr,before]

/-- Neither a literal nor a whole supplied syntax name can acquire a
    cell or its site from another fragment's ambient row. -/
theorem helper_literal (scope : Lexical) (t : Token)
    (supplier : (Frame.ownerAt? scope.rows t.toSite).bind (·.inputs?) = some s)
    (first : scope.headers.find? (·.1.contains key) = some (names,line))
    (header : scope.rows[line-1]? = some row) (foreign : receives row s.definition = false)
    (name : (t.role = .ordinary ∧ t.text.contains '{' = false ∧ t.text = key) ∨
      ∃ m, t.role = .composed [(0,m)] ∧ m.width = t.text.length ∧ t.text.contains '{' = false ∧ Frame.privateName t.text = false ∧
        cellKey (envAt scope env ts i) (firstKey (envAt scope env ts i) t scope) = key) :
    resolvedCopy scope sites env ts i t = t := by
  have guard_ := lexical_header scope t supplier first header
  simp [foreign] at guard_
  have active : scope.headers.isEmpty = false := by
    cases h : scope.headers <;> simp_all
  have literal : scope.literal (envAt scope env ts i) ts i t := by
    rcases name with ⟨role,bare,rfl⟩ | ⟨m,role,width,noHole,bare,rfl⟩
    · simp [Lexical.literal,active,role,bare,guard_]
    · simp [Lexical.literal,active,role,bare,noHole,width,guard_]
  have outside : scope.foreign t key := by
    simp [Lexical.foreign,supplier,visible_header scope first header,foreign]
  simp only [resolvedCopy,locatedCopy,literal,↓reduceIte]
  rcases name with ⟨role,_,_⟩ | ⟨m,role,_,_,_,addr⟩
  · rw [role]; rfl
  · rw [role]; apply frozen_worker
    simp [addr,outside]

/-- A hole cannot select a foreign column without an input from that
    invocation. Other spellings can still have a local binding. -/
theorem helper_hole (scope : Lexical) (t : Token)
    (supplier : (Frame.ownerAt? scope.rows t.toSite).bind (·.inputs?) = some s)
    (first : scope.headers.find? (·.1.contains key) = some (names,line))
    (header : scope.rows[line-1]? = some row) (foreign : receives row s.definition = false)
    (unfilled : scope.suppliedColumn s key = false)
    (hole : Frame.Family.bracedName t.text)
    (column_ : cellKey env t.text = key) (present : env.contains key) :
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
  let quote := "`" ++ bare ++ "`"
  have view : scope.columns env t =
      if bare != key && env.contains bare && !scope.free t bare then env.erase key
      else
        let kept := (env.erase key).erase bare
        if kept.contains quote && scope.free t quote then kept.erase quote else kept := by
    have public_ : ('{' == Vive.Identifier.privatePrefix.front) = false := by decide
    simp [Lexical.columns,active,hole,column_,start,present,denied,quote,bare,public_]
  rw [view]
  split
  · refine ⟨by simp,?_⟩
    intro distinct _
    simp [Std.HashMap.getElem?_erase,Ne.symm distinct]
  · rename_i missing
    have absent (distinct : bare ≠ key) (local_ : scope.free t bare = false) :
        env[bare]? = none := by
      simpa [distinct,local_,Std.HashMap.contains_eq_isSome_getElem?] using missing
    simp only
    split <;> refine ⟨by simp [Std.HashMap.getElem?_erase],?_⟩ <;>
      intro distinct local_ <;> simp [Std.HashMap.getElem?_erase,absent distinct local_]

end ViveProofs.Parser.Layout.Template
