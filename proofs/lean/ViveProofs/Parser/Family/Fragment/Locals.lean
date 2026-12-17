-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Forwarding
import ViveProofs.Parser.Layout.Marks
import ViveProofs.Parser.Family.Fragment.Resolve
import ViveProofs.Text.Join
import ViveProofs.Parser.Family.Grammar.Private
import ViveProofs.Wire.Decimal

/-! The physical root position and the nested source line numbers identify
    an invocation. Its local names follow their declaration order. -/
namespace ViveProofs.Parser.Family.Fragment
open Vive.Surface.Frame
open DeclarationFamily (Use)
open FamilyFragment (Active)

def localValue (first : Nat) (active : Active) (i : Nat) :=
  privateStem ++ String.intercalate "_" ((first :: active.root :: active.parents.map Prod.snd).map toString) ++ "_" ++ toString i

def LocalBinding (u : Use) (first : Nat) (active : Active) (key value : String) (keys : LocalKeys) :=
  ∃ i name, (name,i) ∈ u.privateKeys.toList.zipIdx ∧
    let addr := localValue first active i
    let spelling? := if active.statements then some (Family.unbraced name) else none
    (key = name ∧ value = addr ∧
      keys[key]? = some {marks := [(0,{width := addr.length,spelling?})],declared := active.statements}) ∨
    (active.statements = false ∧ key = "{" ++ Family.unbraced name ++ "}" ∧ value = "{" ++ addr ++ "}" ∧
      keys[key]? = some {marks := [(1,{width := addr.length})]})

/-- A new binding addresses a declared local. Its marker covers the
    complete identifier, with any projection braces kept outside it. -/
theorem scoped_binding {u : Use} (bound : (u.scoped first active).bindings[key]? = some v) :
    u.bindings[key]? = some v ∨ LocalBinding u first active key v (u.scoped first active).keys := by
  let issued := fun (pair : Substitution.Bindings × LocalKeys) =>
    pair.1[key]? = some v → u.bindings[key]? = some v ∨ LocalBinding u first active key v pair.2
  have put {env : Substitution.Bindings} {keys : LocalKeys} {name value mark} (known : issued (env,keys))
      (added : LocalBinding u first active name value (keys.insert name mark)) :
      issued (env.insert name value, keys.insert name mark) := by
    intro hit
    rw [Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i same
      cases beq_iff_eq.mp same
      cases Option.some.inj hit
      exact .inr added
    · rename_i different
      simpa only [LocalBinding,Std.HashMap.getElem?_insert,if_neg different] using known hit
  have original : issued (u.bindings,u.keys) := .inl
  revert bound
  unfold Use.scoped
  dsimp only
  split
  · exact original
  · simp only [Vive.Analysis.Indexed.foldlArray,Vive.Analysis.Indexed.foldlArrayM,←List.foldl_eq_foldlM]
    refine List.foldlRecOn (motive := issued) _ _ original ?_
    rintro ⟨env,keys⟩ earlier ⟨label,i⟩ hit
    let value := localValue first active i
    let spelling? := if active.statements then some (Family.unbraced label) else none
    let added := keys.insert label {marks := [(0,{width := value.length,spelling?})],declared := active.statements}
    have raw : issued (env.insert label value,added) := put earlier ⟨i,label,hit,.inl ⟨rfl,rfl,by simp [value,spelling?]⟩⟩
    let hole := "{" ++ Family.unbraced label ++ "}"
    change issued (if active.statements then (env.insert label value,added) else
      if hole != label && u.bindings.contains hole then (env.insert label value,added) else
      ((env.insert label value).insert hole ("{" ++ value ++ "}"),added.insert hole {marks:= [(1,{width:=value.length})]}))
    split
    · exact raw
    · rename_i projection
      split
      · exact raw
      apply put raw
      exact ⟨i,label,hit,.inr ⟨by simpa using projection,rfl,rfl,by simp [value,hole]⟩⟩

private theorem delimiter (n : Nat) : '_' ∉ (toString n).toList := by
  intro h
  have := (Wire.Numeral.rendered n).digits _ h
  contradiction

private theorem decoded (xs : List Nat) (live : xs ≠ []) (i : Nat) :
    ((String.intercalate "_" (xs.map toString) ++ "_" ++ toString i).splitOn "_").filterMap String.toNat? =
      xs.concat i := by
  have parts : Text.Delimited '_' (String.intercalate "_" (xs.map toString)).toList (xs.map toString) := by
    refine Text.Delimited.separate (by simpa using live) ?_
    intro _ hit
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hit
    exact delimiter n
  have scan := parts.snoc (delimiter i)
  have cut : (String.intercalate "_" (xs.map toString) ++ "_" ++ toString i).splitOn "_" =
      (xs.concat i).map toString := by
    apply (Text.splitOn_iff _ '_').mpr
    simpa [List.concat_eq_append, String.toList, String.singleton] using scan
  have read_ (n : Nat) := (Wire.Numeral.rendered n).parse
  rw [cut]
  simp [List.filterMap_map,Function.comp_def,read_]

theorem localValue_address (eq : localValue first active i = localValue second other j) :
    first = second ∧ active.root = other.root ∧ active.parents.map Prod.snd = other.parents.map Prod.snd ∧ i = j := by
  let tail_ (ns : List Nat) (i : Nat) := String.intercalate "_" (ns.map toString) ++ "_" ++ toString i
  have same : tail_ (first :: active.root :: active.parents.map Prod.snd) i = tail_ (second :: other.root :: other.parents.map Prod.snd) j := by
    unfold localValue at eq
    simp only [String.append_assoc] at eq
    apply String.ext
    unfold tail_
    simp only [String.append_assoc]
    exact List.append_cancel_left (congrArg String.toList eq)
  have parts := congrArg (fun s : String => (s.splitOn "_").filterMap String.toNat?) same
  dsimp only [tail_] at parts
  rw [decoded _ (by simp),decoded _ (by simp)] at parts
  obtain ⟨src,ord⟩ := List.concat_inj.mp parts
  obtain ⟨current,rest⟩ := List.cons.inj src
  exact ⟨current,(List.cons.inj rest).1,(List.cons.inj rest).2,ord⟩

private theorem suffix_number (name : String) (n : Nat) :
    ((name ++ ("_" ++ toString n)).splitOn "_").getLast!.toNat? = some n := by
  obtain ⟨parts,h⟩ := Text.Delimited.total name.toList '_'
  have cut : (name ++ ("_" ++ toString n)).splitOn "_" = parts ++ [toString n] := by
    apply (Text.splitOn_iff _ '_').mpr
    simpa [String.toList,String.singleton,List.concat_eq_append] using h.snoc (delimiter n)
  rw [cut]
  simp [List.getLast?_append, (Wire.Numeral.rendered n).parse]

theorem unusedSuffix_fresh (used : List String) (hit : literal ∈ used) :
    name ++ FamilyFragment.unusedSuffix used ≠ literal := by
  let number := fun (s : String) => (s.splitOn "_").getLast!.toNat?.getD 0
  let reserve := fun k s => max k (number s + 1)
  let next := used.foldl reserve 0
  have bounded : number literal < next := by
    obtain ⟨front,rest,split⟩ := List.append_of_mem hit
    dsimp only [next]
    rw [split,List.foldl_append,List.foldl_cons]
    apply List.foldlRecOn (motive := (number literal < ·))
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)
    · intro k lt cell _
      exact Nat.lt_of_lt_of_le lt (Nat.le_max_left ..)
  change name ++ ("_" ++ toString next) ≠ literal
  intro same
  rw [←same] at bounded
  dsimp only [number] at bounded
  rw [suffix_number] at bounded
  exact Nat.lt_irrefl _ bounded

/-- Adding the suffix to an address preserves its invocation and slot. -/
theorem unusedSuffix_address
    (same : localValue first active i ++ FamilyFragment.unusedSuffix left =
      localValue second other j ++ FamilyFragment.unusedSuffix right) :
    first = second ∧ active.root = other.root ∧ active.parents.map Prod.snd = other.parents.map Prod.snd ∧ i = j := by
  unfold FamilyFragment.unusedSuffix at same
  have number := congrArg (fun s : String => (s.splitOn "_").getLast!.toNat?) same
  simp only [suffix_number,Option.some.injEq] at number
  rw [number] at same
  apply localValue_address
  exact String.ext (List.append_cancel_right (congrArg String.toList same))

private theorem dropStem (text : String) : (privateStem ++ text).drop privateStem.length = text := by
  apply String.ext
  rw [Text.drop_eq]
  change List.drop privateStem.data.length (privateStem.data ++ text.data) = _
  simp

private theorem numeric_path (ns : List Nat) : 'i' ∉ (String.intercalate "_" (ns.map toString)).toList := by
  induction ns with
  | nil => decide
  | cons n rest ih =>
    have clean : 'i' ∉ (toString n).toList := by
      intro h
      have := (Wire.Numeral.rendered n).digits _ h
      contradiction
    cases rest with
    | nil => exact clean
    | cons k ks =>
      rw [List.map_cons,Text.intercalate_cons _ _ _ (by simp)]
      change 'i' ∉ (toString n).toList ++ ['_'] ++ _
      simp; exact ⟨clean,ih⟩

private theorem cut_address (ns : List Nat) (i : Nat) (suffix : String) :
    let addr := String.intercalate "_" (ns.map toString) ++ "_" ++ toString i
    (addr ++ "i" ++ suffix).toList.takeWhile (· != 'i') = addr.toList := by
  intro addr
  rw [String.append_assoc]
  change List.takeWhile _ (addr.toList ++ 'i' :: suffix.toList) = _
  rw [List.takeWhile_append_of_pos]
  · simp
  intro c mem
  rw [bne_iff_ne]
  rintro rfl
  have clean := numeric_path [i]
  change 'i' ∉ (toString i).toList at clean
  change 'i' ∈ (String.intercalate "_" (ns.map toString)).toList ++ ['_'] ++ (toString i).toList at mem
  simp at mem; exact mem.elim (numeric_path ns) clean

/-- An interpolation preserves the whole invocation address, local
    ordinal and suffix, even if the suffix begins with a decimal digit. -/
theorem privateIndexed_address
    (eq : privateSymbol (localValue first active i) ++ left = privateSymbol (localValue second other j) ++ right) :
    first = second ∧ active.root = other.root ∧ active.parents.map Prod.snd = other.parents.map Prod.snd ∧ i = j ∧ left = right := by
  let addr (ns : List Nat) (k : Nat) := String.intercalate "_" (ns.map toString) ++ "_" ++ toString k
  let xs := first :: active.root :: active.parents.map Prod.snd
  let ys := second :: other.root :: other.parents.map Prod.snd
  have same : addr xs i ++ "i" ++ left = addr ys j ++ "i" ++ right := by
    simp only [privateSymbol,localValue,String.append_assoc,dropStem] at eq
    simp only [addr,String.append_assoc]
    apply String.ext
    exact List.append_cancel_left (congrArg String.toList eq)
  have cut := congrArg (fun s : String => s.toList.takeWhile (· != 'i')) same
  dsimp only [addr] at cut
  rw [cut_address xs i left,cut_address ys j right] at cut
  have root : addr xs i = addr ys j := String.ext cut
  have local_ : localValue first active i = localValue second other j := by
    simpa [localValue,addr,xs,ys,String.append_assoc] using congrArg (privateStem ++ ·) root
  obtain ⟨a,b,c,d⟩ := localValue_address local_
  rw [local_] at eq
  exact ⟨a,b,c,d,String.ext (List.append_cancel_left (congrArg String.toList eq))⟩

theorem privateSymbol_address (eq : privateSymbol (localValue first active i) = privateSymbol (localValue second other j)) :
    first = second ∧ active.root = other.root ∧ active.parents.map Prod.snd = other.parents.map Prod.snd ∧ i = j := by
  obtain ⟨a,b,c,d,_⟩ := privateIndexed_address (congrArg (· ++ "") eq)
  exact ⟨a,b,c,d⟩

theorem selected_address {u : Use} (hit : (u.scoped first active).privateRoots.selected? = some cmd) :
    cmd.address = privateSymbol (localValue first active u.privateKeys.size) := by
  unfold Use.scoped at hit
  dsimp only at hit
  split at hit
  · contradiction
  · split at hit
    simp only [PrivateRoots.issue,Option.map_eq_some'] at hit
    obtain ⟨_,_,rfl⟩ := hit
    rfl

/-- Even a generated name extending a fixed slot cannot address the
    private locals declared by a later selection. -/
theorem selected_disjoint {u : Use} (hit : (u.scoped first active).privateRoots.selected? = some cmd)
    (fixed : i < u.privateKeys.size) :
    privateSymbol (localValue first active i) ++ left ≠ cmd.address ++ right := by
  rw [selected_address hit]
  intro eq
  exact (Nat.ne_of_lt fixed) (privateIndexed_address eq).2.2.2.1

private theorem tagged (a b : Bool) (x y l r : String)
    (eq : toString x.length ++ ((if a then "Q" else "N") ++ (x ++ l)) =
          toString y.length ++ ((if b then "Q" else "N") ++ (y ++ r))) :
    a = b ∧ x = y ∧ l = r := by
  have cut (n : Nat) (tag : Bool) (text : String) :
      (toString n ++ ((if tag then "Q" else "N") ++ text)).toList.takeWhile Char.isDigit =
        (toString n).toList := by
    change List.takeWhile _ ((toString n).toList ++ _) = _
    rw [List.takeWhile_append_of_pos]
    · cases tag <;> exact List.append_nil _
    · exact (Wire.Numeral.rendered n).digits
  have lengths := congrArg (fun s : String => s.toList.takeWhile Char.isDigit) eq
  dsimp only at lengths
  rw [cut,cut] at lengths
  have size := congrArg String.toNat? (String.ext lengths)
  rw [(Wire.Numeral.rendered x.length).parse,(Wire.Numeral.rendered y.length).parse] at size
  have h := Option.some.inj size
  rw [h] at eq
  have tagged := List.append_cancel_left (congrArg String.toList eq)
  have sign : a = b := by
    have first := congrArg List.head? tagged
    cases a <;> cases b
    · rfl
    · change some 'N' = some 'Q' at first
      contradiction
    · change some 'Q' = some 'N' at first
      contradiction
    · rfl
  subst b
  have body := List.append_cancel_left tagged
  obtain ⟨name,suffix⟩ := List.append_inj body h
  exact ⟨rfl,String.ext name,String.ext suffix⟩

/-- A generated suffix cannot change a selected root, its spelling
    class, or the invocation and ordinal that own it. -/
theorem delayed_address
    (eq : RowBinding.delayedSymbol (privateSymbol (localValue first active i)) x ++ left =
          RowBinding.delayedSymbol (privateSymbol (localValue second other j)) y ++ right) :
    first = second ∧ active.root = other.root ∧ active.parents.map Prod.snd = other.parents.map Prod.snd ∧
    i = j ∧ (x.front == '`') = (y.front == '`') ∧ Vive.Source.memberName x = Vive.Source.memberName y ∧ left = right := by
  simp only [RowBinding.delayedSymbol,String.append_assoc] at eq
  obtain ⟨h₁,h₂,h₃,h₄,names⟩ := privateIndexed_address eq
  exact ⟨h₁,h₂,h₃,h₄,tagged _ _ _ _ _ _ names⟩

/-- An explicit interpolation may select a protected parameter. -/
def Registered (key name : String) :=
  key = name ∨ key = "{" ++ name ++ "}" ∨ key = "`" ++ name ++ "`" ∨
    ∃ bare, key = "{" ++ bare ++ "}" ∧ name = "`" ++ bare ++ "`"

private theorem lookup {keys : LocalKeys} (hit : keys.find? key = some entry) :
    ∃ name, keys[name]? = some entry ∧ Registered key name := by
  cases eq : keys[key]? with
  | some _ =>
    simp [LocalKeys.find?,eq] at hit
    exact ⟨key,by simpa [hit] using eq,.inl rfl⟩
  | none =>
    simp [LocalKeys.find?,eq,guard,Option.bind_eq_some] at hit
    have text := ViveProofs.Text.enclosed key hit.1.1
    have read := hit.2
    by_cases h : key.front = '{' ∧ key.back = '}'
    · rw [h.1,h.2] at text
      simp [h.1,Vive.Surface.Frame.Family.explicit?] at read
      cases plain : keys[Vive.Identifier.inside key]? with
      | some v =>
        simp [plain] at read
        exact ⟨_,by simpa [read] using plain,.inr (.inl text)⟩
      | none =>
        simp [plain] at read
        exact ⟨_,read,.inr (.inr (.inr ⟨_,text,rfl⟩))⟩
    · obtain ⟨l,r⟩ := hit.1.2 (fun l r => h ⟨l,r⟩)
      rw [l,r] at text
      simp [l] at read
      exact ⟨_,read,.inr (.inr (.inl text))⟩

private theorem shifted_marks (xs acc : LocalMarks) (n : Nat) :
    xs.foldl (fun out (i,m) => (n+i,m)::out) acc =
      (xs.map fun (i,m) => (n+i,m)).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [ih]

private def pieceSite (r : RowOrigin) (col n : Nat) (p : Nat × LocalMark) :=
  if p.1 == 0 then none else (r.owner? (col+p.1)).map (n+p.1,·)

private def pieceScopes (r : RowOrigin) (col n : Nat) (p : Nat × LocalMark) :=
  let ids := (r.token (col+p.1)).uses r
  if p.1 == 0 || ids.isEmpty then none else some (n+p.1,ids)

private theorem shifted_holes (parts : LocalMarks) (r : RowOrigin) (col n : Nat) (key : LocalKey) :
    (parts.foldl (init:=key) fun k (x : Nat × LocalMark) =>
      {k with holes := (n+x.1,x.2)::k.holes,
              parameters :=
                let scopes := if x.1 == 0 then [] else (r.token (col+x.1)).uses r
                if scopes.isEmpty then k.parameters else (n+x.1,scopes)::k.parameters
              modules := if x.1 == 0 then k.modules else
                match r.owner? (col+x.1) with
                | none => k.modules
                | some site => (n+x.1,site) :: k.modules}) =
    {key with holes := (parts.map fun (i,m) => (n+i,m)).reverse ++ key.holes,
              modules := (parts.filterMap (pieceSite r col n)).reverse ++ key.modules,
              parameters := (parts.filterMap (pieceScopes r col n)).reverse ++ key.parameters} := by
  induction parts generalizing key with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨i,m⟩
    rw [List.foldl_cons,ih]
    by_cases first : i = 0 <;> cases h : r.owner? (col+i) <;>
      cases q : (r.token (col+i)).uses r <;>
        simp [pieceSite,pieceScopes,List.filterMap_cons,first,h,q]

/-- Defaults and annotations retain earlier selections. A braced name or
    a whole input alias also records the slot. -/
theorem parameter_scope {row : RowOrigin} {id : String × Nat} (site : row.statement? = some id)
    (parameter : row.role.isParameter = true) (read : row.token column = .bound key entry i) :
    let slot? := if key.front == '{' || (i == 0 && row.fragment.any (·.source == key))
      then some key else none
    (row.token column).uses row = (id,.selected slot?) :: (row.joinNotes key i ++ (entry.bind fun k => k.parameters.lookup i).getD []) := by
  simp [read,TokenOrigin.uses,Id.run,RowOrigin.selected,parameter,site]

/-- A body forwards the input it used and retains all previous selections. -/
theorem supplied_scope {row : RowOrigin} {id : String × Nat} {e : LocalKey}
    (site : row.statement? = some id) (input : e.declared = false ∨ Family.inBraces key)
    (whole : row.selected key (some e) 0 = false)
    (read : row.token col = .bound key (some e) 0) :
    (row.token col).uses row = (id,.supplied key) :: (row.joinNotes key 0 ++ (e.parameters.lookup 0).getD []) := by
  simp [read, TokenOrigin.uses, LocalKey.suppliesName, Id.run, site, whole, input]

/-- Putting an annotation after the formal name preserves each
    operand selection at its new column. -/
theorem annotation_input (name : String) (inputs : FamilyFragment.Inputs)
    (v : DeclarationFamily.Capture) (typed : v.binding = .value (some ty)) (col : Nat) :
    (FamilyFragment.bindingHead name inputs v).2.parameters.lookup
      ((Family.unbraced name).length+1+col) = (inputs.annotation ty.val).2.parameters.lookup col := by
  simp only [FamilyFragment.bindingHead,typed]
  generalize (inputs.annotation ty.val).2.parameters = history
  induction history with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i,m⟩
    have shift (n : Nat) : (n+col == n+i) = (col == i) :=
      Bool.eq_iff_iff.mpr (by simp)
    simp [List.lookup,shift,ih]

/-- Extending a name preserves the order and content of all selected and supplied roles. -/
theorem operand_roles (source : TokenOrigin) (r : RowOrigin) (col : Nat) :
    let roles := fun (xs : List ((String × Nat) × OperandUse)) =>
      xs.filter fun x => !(x.2 matches .assembly)
    roles (source.operandUses r col) = roles (source.uses r) := by
  unfold TokenOrigin.operandUses
  dsimp only
  split <;> rfl

/-- The first part supplies the token's module. Each private root,
    supplied piece and interior module retains its relative column. -/
theorem token_roles (path : String) (key : LocalKey) (r : RowOrigin) (t : Vive.Surface.Token) (n : Nat) :
    let parts := r.holesAt t.column t.text (r.token t.column)
    let next := DeclarationFamily.tokenOrigin path key r t n
    next.marks = ((r.privateMarks t.column t.text).map fun (i,m) => (n+i,m)).reverse ++ key.marks ∧
    next.holes = (parts.map fun (i,m) => (n+i,m)).reverse ++ key.holes ∧
    next.parameters = (parts.filterMap (pieceScopes r t.column n)).reverse ++
      (let scopes := (r.token t.column).operandUses r t.column
       let extra := (r.inputOffsets (r.token t.column) t.column t.text.length).filterMap fun i =>
         if (parts.lookup i).isSome then none else
         let earlier := (r.token (t.column+i)).uses r
         if earlier.isEmpty then none else some (n+i,earlier)
       extra.reverse ++ if scopes.isEmpty then key.parameters else (n,scopes)::key.parameters) ∧
    next.modules = ((if t.text == ".." then r.rangeOwner? path t.column else r.owner? t.column).toList.map
      (n,·)) ++ ((parts.filterMap (pieceSite r t.column n)).reverse ++ key.modules) := by
  unfold DeclarationFamily.tokenOrigin
  dsimp only
  have site : (r.token t.column).owner? (if t.text == ".." then r.rangeSite? path else r.literal?) =
      (if t.text == ".." then r.rangeOwner? path t.column else r.owner? t.column) := by
    split <;> rfl
  rw [site,shifted_marks]
  erw [shifted_holes _ r t.column n]
  cases (r.token t.column).workers r t.column <;>
    cases (if t.text == ".." then r.rangeOwner? path t.column else r.owner? t.column) <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- A marked root comes from the stated key in the authored row at
    exactly one of its registered offsets and widths. The first edits
    translate its position back across any later indentation changes. -/
theorem marked_origin {row : RowOrigin} (scope : row.fragment = some source)
    (hit : row.mark? col = some mark) :
    ∃ before e after_, row.changes = before ++ e :: after_ ∧
      let x := before.foldl (fun n edit => edit.original n) (col-1)
      let j := after_.foldl (fun n edit => edit.original n) e.start
      let key := (source.source.drop j).take e.removed
      e.start ≤ x ∧ x < e.start + e.inserted ∧
      ∃ name entry pinned, source.keys[name]? = some entry ∧
        Registered key name ∧
        (x-e.start,pinned) ∈ entry.marks ∧
        mark = (if entry.declared then row.deferMark key (pinned.atKey key (some source)) else pinned) := by
  unfold RowOrigin.mark? RowOrigin.token TokenOrigin.locate at hit
  rw [scope,Layout.Marks.map_lookup (TokenOrigin.mark? row)] at hit
  obtain ⟨before,e,after_,edits,lo,hi,hit⟩ := Layout.Marks.replaced hit
  simp only [TokenOrigin.mark?,scope,sourceSlice,Text.window_eq] at hit
  obtain ⟨entry,at_,chosen⟩ := Option.bind_eq_some.mp hit
  obtain ⟨pinned,found,rfl⟩ := Option.map_eq_some.mp chosen
  obtain ⟨name,registered,key⟩ := lookup at_
  obtain ⟨u,v,eq,_⟩ := List.lookup_eq_some_iff.mp found
  exact ⟨before,e,after_,edits,lo,hi,name,entry,pinned,registered,key,by simp [eq],rfl⟩

/-- A helper keeps the earlier site. A new pending selection belongs
    to a written hole with no input at that spelling. -/
theorem deferred_origin (row : RowOrigin) (hole : String) (mark : LocalMark) :
    let made := row.deferMark hole mark
    let name := Family.unbraced hole
    made = mark ∨ ∃ plan, row.privateRoots.selected? = some plan ∧
      mark.pending? = none ∧ mark.spelling?.isSome ∧ Family.inBraces hole ∧
      !row.caller.contains name ∧ made = {mark with pending? := some (.delayed plan.address name)} := by
  unfold RowOrigin.deferMark
  split
  · rename_i p chosen
    split
    · rename_i live
      simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at live
      exact .inr ⟨p,chosen,live.1.1.1,live.1.1.2,live.1.2,live.2,rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- A colon after a private root can introduce its type or label an
    operand. The label keeps the authored spelling and the place stays private. -/
theorem private_label (t : Vive.Surface.Token) (name : String) :
    let decl := Logical.markedName t [(0,{width := t.text.length, spelling? := some name})]
    decl.placeKey.text = privateSymbol t.text ∧ decl.operandName.text = name := by
  have hidden : Vive.Identifier.privateName (privateSymbol t.text) := by
    apply (privateName_iff _).mpr
    apply (Text.startsWith_iff ..).mpr
    exact ⟨(t.text.drop privateStem.length ++ "i").toList, by simp [privateSymbol,String.append_assoc]⟩
  have last : (privateSymbol t.text).back = 'i' := by
    let stem := (Vive.Identifier.privatePrefix ++ t.text.drop privateStem.length).toList
    have tail : Text.Suffix (privateSymbol t.text) (Text.width stem) ['i'] := ⟨stem,rfl,rfl⟩
    rw [String.back,String.endPos,←tail.tail.empty,tail.prev,tail.char]
  by_cases word : Logical.contextual name <;>
    simp [Logical.markedName,Logical.suppliedParts,RowBinding.interpolated,LocalMark.word?,LocalMark.token,Id.run,word,Vive.Surface.Token.placeKey,
      Vive.Surface.Token.operandName,Vive.Surface.Token.privateSpelling?,hidden,last]

/-- An inferred index keeps the module, instance and captured inputs
    associated with that token in the supplied path. -/
theorem index_scope (start : ModuleSite) (p : Vive.Surface.SourcePart) (input : StatementInput)
    (has : argumentOwner? start p = some owner) (roles : owner.roles? = some scope)
    (selected : scope.find? input.key = some input) (i : Nat) :
    argumentOwner? start (input.part p i) = input.owner? i := by
  cases at_ : input.owner? i <;> cases joined : input.assembly? i <;>
    simp [SuppliedInput.part,at_,joined,argumentOwner?,has,roles,selected]

/-- A complete receiver keeps its lexical supplier if the selection
    leaves it at the range, including a path the operand reader replays. -/
theorem forwarded_receiver (calls : Callables) (label t : Vive.Surface.Token) (input : StatementInput)
    (start : ModuleSite) (has : argumentOwner? start t.part = some owner)
    (roles : owner.roles? = some scope) (selected : scope.find? input.key = some input)
    (whole : input.assembly? 0 = none)
    (kept : let place := {t with part := .argument t.part input.key 0}
      ((calls.copyRole label place).toSite == place.toSite) = true) :
    argumentOwner? start (calls.copyInput label t input).part = input.owner? 0 := by
  have part_if (p : Prop) [Decidable p] (a b : Vive.Surface.Token) :
      (if p then a else b).part = (if p then a.part else b.part) := by split <;> rfl
  simp [Callables.copyInput, Id.run, whole, kept, part_if, index_scope start t.part input has roles selected]

@[simp] theorem marked_input_place (t : Vive.Surface.Token) (marks holes : LocalMarks) :
    (Logical.markedInput t marks holes).placeKey.text = (Logical.markedName t marks).placeKey.text := by
  unfold Logical.markedInput Logical.withParts
  dsimp only [Id.run]
  repeat' first | rfl | split | contradiction

/-- Replaying a complete selection at the range gives it the same
    spelling and role as the component at its written location. -/
theorem forwarded_component (a b : Vive.Surface.Token) (m : LocalMark)
    (plain : a.role = .ordinary) (same : a.text = b.text) (width : m.width = b.text.length)
    (written : Logical.suppliedParts sites b = [(0,m)]) :
    let copied := Logical.markedInput a [] [(0,m)]
    let given := Logical.markedName b [] sites
    copied.text = given.text ∧ copied.role = given.role := by
  have empty : Logical.suppliedParts #[] a = [] := by simp [Logical.suppliedParts, plain, Id.run]
  simp [Logical.markedInput, Logical.markedName, Logical.suppliedHole, Vive.Surface.Token.placeKey,
    Logical.withParts, Logical.tokenParts, plain, written, same, ←width, empty, Id.run]

/-- A whole private input forwarded without a surrounding copy
    uses its physical place even when the formal spells a keyword. -/
theorem forwarded_private (calls : Callables) (inputs : StatementInputs) (label : Vive.Surface.Token)
    (plain : label.role = .ordinary) (worker : calls.workerInput inputs.definition label.text = false)
    (key : inputs.find? (DeclarationFamily.placeKey label.text) =
      some ⟨raw,[(0,{width := raw.length,spelling? := some name})],slot,suppliers,holes,[],parameters⟩)
    (owner : ((suppliers 0).bind (·.inputs?)).map (·.definition) = none) :
    (calls.inputRole? inputs label).map (·.place.text) = some (privateSymbol raw) := by
  have place := (private_label {label with text := raw, role := .forwarded} name).1
  have missing : calls.workerBinding? (.statement inputs.definition) label.text = none := by
    cases found : calls.workerBinding? (.statement inputs.definition) label.text
    · rfl
    · simp [Callables.workerInput,Callables.workerSlot?,found] at worker
  simp [Callables.inputRole?,missing,SuppliedInput.supplier?,Callables.copyInput,SuppliedInput.operand,Callables.copyRole,Id.run,DeclarationFamily.supplied?,worker,key,owner,plain,place]

/-- A statement word assembled from a private prefix retains both
    its grammatical spelling and the physical identity of the place. -/
theorem composed_keyword (t : Vive.Surface.Token) (width : Nat) (name : String)
    (partial_ : width ≠ t.text.length) (word : Logical.contextual (name ++ t.text.drop width)) :
    let marks := [(0,{width,spelling? := some name})]
    let token := Logical.markedName t marks
    token.text = name ++ t.text.drop width ∧
      token.placeKey.text = (RowBinding.compose t marks id fun _ _ k => (privateSymbol k,true)).text := by
  simp [Logical.markedName,LocalMark.word?,Logical.withParts,Logical.suppliedParts,Id.run,partial_,word,Vive.Surface.Token.placeKey]

/-- A newly bound worker role belongs to exactly the statement scopes
    that wrote its row and supplied its header. -/
theorem worker_role (calls : Callables) (site : Vive.Surface.Site) (inputs : StatementInputs) (name slot : String) :
    let roles := calls.workerFormals.insert name ((calls.workerScopes site).map (·,WorkerSlot.mk slot site.line))
    ({calls with workerFormals := roles} : Callables).workerInput inputs.definition name ↔
      (calls.bodySites[site.line-1]?.bind (·.statement?)) = some inputs.definition ∨
      ((calls.fragment? site).map (·.definition)) = some inputs.definition := by
  let owner := WorkerOwner.statement inputs.definition
  have contains (xs : List WorkerOwner) :
      ((xs.map (·,WorkerSlot.mk slot site.line)).lookup owner).isSome ↔ owner ∈ xs := by
    simp only [List.lookup_isSome_iff, List.mem_map, beq_iff_eq]
    constructor
    · rintro ⟨_, ⟨_, member, rfl⟩, rfl⟩
      exact member
    · intro member
      exact ⟨(owner,WorkerSlot.mk slot site.line),⟨_,member,rfl⟩,rfl⟩
  have owned : owner ∈ calls.workerScopes site ↔ inputs.definition ∈ calls.workerOwners site := by
    simp only [Callables.workerScopes,owner]
    split <;> try split
    all_goals simp
  have mapped (v : Option WorkerSlot) : (v.map (·.place)).isSome = v.isSome := by cases v <;> rfl
  simp only [Callables.workerInput,Callables.workerSlot?,Callables.workerBinding?,mapped,
    Std.HashMap.getElem?_insert_self,Option.some_bind]
  rw [contains,owned]
  simp only [Callables.workerOwners]
  split
  · rename_i same; simp [beq_iff_eq.mp same]
  · simp

/-- A reference used to grant a role covers the whole supplied operand. -/
theorem whole_worker {k : LocalKey} (hit : ref ∈ k.wholeWorkers text) :
    ref.offset = 0 ∧ ref.width = text.length := by
  simp [LocalKey.wholeWorkers] at hit
  exact hit.2

/-- Without a static copy, only a public slot with a private alias
    bound at the same worker can select a different place. -/
theorem worker_place (calls : Callables) (inputs : StatementInputs) (label : Vive.Surface.Token)
    (plain : label.role = .ordinary)
    (binds : calls.workerBinding? (.statement inputs.definition) label.text = some slot) :
    let captured := (DeclarationFamily.roleAlias? inputs.find? label.text).bind
      (calls.workerBinding? (.statement inputs.definition))
    (calls.inputRole? inputs label).map (·.place.text) = some (match captured with
      | some c => if slot.place = label.text ∧ c.line = slot.line then c.place else slot.place
      | none => slot.place) := by
  have picked (slot : WorkerSlot) (alias? : Option String) :
      (calls.workerPlace label label.text slot alias?).place.text = slot.place := by
    cases label with
    | mk site name role width continuation =>
      cases plain
      rfl
  simp only [Callables.inputRole?,binds]
  cases alias : DeclarationFamily.roleAlias? inputs.find? label.text with
  | none => simp [picked]
  | some name =>
    by_cases same : name = label.text
    · subst name
      simp [binds,picked]
    cases found : calls.workerBinding? (.statement inputs.definition) name with
    | none => simp [found,picked]
    | some c =>
      by_cases public_ : slot.place = label.text <;>
        by_cases here : c.line = slot.line <;> simp [same,found,picked,public_,here,Option.filter]

/-- A changed spelling still requires a private mark at the input. -/
theorem private_name {tokens : Array Vive.Surface.Token} {i : Nat} (at_ : tokens[i]? = some input)
    (out : (Logical.privateTokens sites tokens)[i]? = some result) (changed : result.text ≠ input.text) :
    ∃ mark, Layout.Marks.Marked sites input mark ∧ result = Logical.markedName input mark sites := by
  obtain ⟨t,here,selected⟩ := Layout.Marks.item.mp out
  cases Option.some.inj (here.symm.trans at_)
  rcases selected with ⟨w,seen,eq⟩ | ⟨_,eq⟩
  · exact ⟨w,seen,eq.symm⟩
  · exact (changed (eq ▸ Layout.Marks.supplied_text)).elim

theorem private_token {tokens : Array Vive.Surface.Token} {i : Nat} (at_ : tokens[i]? = some input)
    (out : (Logical.privateTokens sites tokens)[i]? = some result) (changed : result ≠ input) :
    (∃ mark, Layout.Marks.Marked sites input mark ∧ result = Logical.markedName input mark sites) ∨
    (Logical.suppliedParts sites input ≠ [] ∧ result = {input with role := .composed (Logical.suppliedParts sites input)}) := by
  obtain ⟨t,here,selected⟩ := Layout.Marks.item.mp out
  cases Option.some.inj (here.symm.trans at_)
  rcases selected with ⟨w,seen,eq⟩ | ⟨_,eq⟩
  · exact .inl ⟨w,seen,eq.symm⟩
  · rw [←eq] at changed ⊢
    exact .inr (Layout.Marks.supplied_mark changed)

end ViveProofs.Parser.Family.Fragment
