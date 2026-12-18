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
  ∃ i, (key,i) ∈ u.privateKeys.toList.zipIdx ∧
    let addr := localValue first active i
    let spelling? := some key
    value = addr ∧ keys[key]? = some
      {marks := [(0,{width := addr.length,spelling?})],declared := true,generatedPrefix := u.family.locals.prefixes.contains key}

/-- A new binding addresses one declared local and marks the entire identifier. -/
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
    apply put earlier
    exact ⟨i,hit,rfl,by simp [localValue,DeclarationFamily.Active.address]⟩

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

private def pieceSite (r : RowOrigin) (col n : Nat) (p : Nat × LocalMark) :=
  if p.1 == 0 then none else (r.owner? (col+p.1)).map (n+p.1,·)

private def pieceScopes (r : RowOrigin) (col n : Nat) (p : Nat × LocalMark) :=
  let ids := (r.token (col+p.1)).uses r
  if p.1 == 0 || ids.isEmpty then none else some (n+p.1,ids)

private theorem shifted_marks (parts : LocalMarks) (r : RowOrigin) (col n : Nat) (key : LocalKey) :
    (parts.foldl (init:=key) fun k (p : Nat × LocalMark) =>
      {k with marks := (n+p.1,p.2)::k.marks,
              modules := if p.1 == 0 then k.modules else
                match r.owner? (col+p.1) with
                | none => k.modules
                | some site => (n+p.1,site) :: k.modules}) =
    {key with marks := (parts.map fun (i,m) => (n+i,m)).reverse ++ key.marks,
              modules := (parts.filterMap (pieceSite r col n)).reverse ++ key.modules} := by
  induction parts generalizing key with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨i,m⟩
    rw [List.foldl_cons,ih]
    by_cases first : i = 0 <;> cases h : r.owner? (col+i) <;>
      simp [pieceSite,List.filterMap_cons,first,h]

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

/-- A parameter keeps its issuing scope and earlier selections in order. -/
theorem parameter_scope {row : RowOrigin} {id : String × Nat} (site : row.statement? = some id)
    (parameter : row.role.isParameter = true) (read : row.token column = .bound key entry i) :
    (row.token column).uses row = (id,.selected) ::
      (row.joinNotes key i ++ (entry.bind fun k => k.parameters.lookup i).getD []) := by
  simp [read,TokenOrigin.uses,Id.run,RowOrigin.selected,parameter,site]

/-- A body forwards the input it used and retains all previous selections. -/
theorem supplied_scope {row : RowOrigin} {id : String × Nat} {e : LocalKey}
    (site : row.statement? = some id) (input : e.declared = false ∨ Family.inBraces key)
    (whole : row.selected key (some e) 0 = false)
    (read : row.token col = .bound key (some e) 0) :
    (row.token col).uses row = (id,.supplied key) ::
      (row.joinNotes key 0 ++ (e.parameters.lookup 0).getD []) := by
  simp [read,TokenOrigin.uses,Id.run,LocalKey.suppliesName,site,whole,input]

/-- Putting an annotation after the formal name preserves each
    operand selection at its new column. -/
theorem annotation_input (name : String) (inputs : FamilyFragment.Inputs)
    (v : DeclarationFamily.Capture) (typed : v.binding = .value (some ty)) (col : Nat) :
    (FamilyFragment.bindingHead name inputs v).2.parameters.lookup
      ((Family.unbraced name).length+1+col) = (inputs.annotation ty.val).2.parameters.lookup col := by
  simp only [FamilyFragment.bindingHead,typed,FamilyFragment.introducer,String.empty_append]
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

/-- A supplied token keeps its restriction on grammatical use. Each
    component and its module retain their position in the operand. -/
theorem token_roles (path : String) (key : LocalKey) (r : RowOrigin) (t : Vive.Surface.Token)
    (n : Nat) (index := false) :
    let parts := r.holesAt t.column t.text (r.token t.column)
    let written := t.lexical && r.lexical t
    let next := DeclarationFamily.tokenOrigin path key r t n index
    next.syntaxOffsets = (if written && !index then key.syntaxOffsets else (n,written)::key.syntaxOffsets) ∧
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
      (n,·)) ++ ((parts.filterMap (pieceSite r t.column n)).reverse ++
        (((r.privateMarks t.column t.text).filterMap (pieceSite r t.column n)).reverse ++ key.modules)) := by
  unfold DeclarationFamily.tokenOrigin
  dsimp only
  have site : (r.token t.column).owner? (if t.text == ".." then r.rangeSite? path else r.literal?) =
      (if t.text == ".." then r.rangeOwner? path t.column else r.owner? t.column) := by
    split <;> rfl
  rw [site]
  erw [shifted_marks _ r t.column n]
  erw [shifted_holes _ r t.column n]
  dsimp only [Id.run,bind,pure]
  cases (if t.text == ".." then r.rangeOwner? path t.column else r.owner? t.column) <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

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
      ∃ entry, source.keys[slotName key]? = some entry ∧
        let shift := (Family.inBraces key && (row.caller[slotName key]?).any entry.projected).toNat
        shift ≤ x-e.start ∧ (x-e.start-shift,mark) ∈ entry.marks := by
  unfold RowOrigin.mark? RowOrigin.token TokenOrigin.locate at hit
  rw [scope,Layout.Marks.map_lookup (TokenOrigin.mark? row)] at hit
  obtain ⟨before,e,after_,edits,lo,hi,hit⟩ := Layout.Marks.replaced hit
  simp only [TokenOrigin.mark?,scope,sourceSlice,Text.window_eq] at hit
  obtain ⟨entry,at_,chosen⟩ := Option.bind_eq_some.mp hit
  split at chosen
  · cases chosen
  rename_i valid
  obtain ⟨u,v,eq,_⟩ := List.lookup_eq_some_iff.mp chosen
  exact ⟨before,e,after_,edits,lo,hi,entry,at_,Nat.le_of_not_gt valid,by simp [eq]⟩

/-- A colon after a private root can introduce its type or label an
    operand. The label keeps the authored spelling and the place stays private. -/
theorem private_label (t : Vive.Surface.Token) (name : String) (sites : Array RowOrigin) :
    let decl := Logical.markedName t [(0,{width := t.text.length, spelling? := some name})] sites
    decl.placeKey.text = privateSymbol t.text ∧ decl.operandName.text = name := by
  have hidden : Vive.Identifier.privateName (privateSymbol t.text) := by
    apply (privateName_iff _).mpr
    apply (Text.startsWith_iff ..).mpr
    exact ⟨(t.text.drop privateStem.length ++ "i").toList, by simp [privateSymbol,String.append_assoc]⟩
  have last : (privateSymbol t.text).back = 'i' := by
    let stem := (Vive.Identifier.privatePrefix ++ t.text.drop privateStem.length).toList
    have tail : Text.Suffix (privateSymbol t.text) (Text.width stem) ['i'] := ⟨stem,rfl,rfl⟩
    rw [String.back,String.endPos,←tail.tail.empty,tail.prev,tail.char]
  by_cases word : Logical.contextual name && (Logical.suppliedParts sites t).isEmpty <;>
    simp [Logical.markedName,LocalMark.word?,LocalMark.token,Id.run,word,Vive.Surface.Token.placeKey,
      Vive.Surface.Token.operandName,Vive.Surface.Token.privateSpelling?,hidden,last]

/-- An inferred index keeps the module, instance and captured inputs
    associated with that token in the supplied path. -/
theorem index_scope (start : ModuleSite) (p : Vive.Surface.SourcePart) (input : StatementInput)
    (has : argumentOwner? start p = some owner) (roles : owner.roles? = some scope)
    (selected : scope.find? input.key = some input) (i : Nat) :
    argumentOwner? start (input.part p i) = input.owner? i := by
  unfold SuppliedInput.part
  split
  · simp [argumentOwner?,has,roles,selected]
  · rename_i missing
    cases at_ : input.owner? i <;> simp_all [argumentOwner?]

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

/-- A whole private input keeps its place under ordinary forwarding.
    Only a grant for the supplied operand can replace that place. -/
theorem forwarded_private (calls : Callables) (inputs : StatementInputs) (label : Vive.Surface.Token)
    (plain : label.role = .ordinary) (worker : calls.workerInput inputs.definition label.text = false)
    (input : StatementInput) (key : inputs.find? (Family.bindingName label.text) = some input)
    (marks : input.marks = [(0,{width := input.text.length,spelling? := some name})])
    (pending : input.workers = []) (owner : input.supplier? = none) :
    (calls.inputRole? inputs label).map (·.place.text) =
      some ((calls.suppliedSlot? (input.operand label) input).elim (privateSymbol input.text) (·.place)) := by
  have place := (private_label {label with text := input.text, role := .forwarded} name #[]).1
  have missing : calls.workerBinding? (.statement inputs.definition) label.text = none := by
    cases found : calls.workerBinding? (.statement inputs.definition) label.text
    · rfl
    · simp [Callables.workerInput,Callables.workerSlot?,found] at worker
  simp only [Callables.inputRole?,missing,key]
  cases supplied : calls.suppliedSlot? (input.operand label) input with
  | some slot => simp [supplied,Callables.workerPlace,plain]
  | none =>
    simp [supplied,pending,owner,Callables.copyInput,marks,plain,Id.run]
    simpa [SuppliedInput.operand,marks] using place

/-- A statement word assembled from a private prefix retains both
    its grammatical spelling and the physical identity of the place. -/
theorem composed_keyword (t : Vive.Surface.Token) (width : Nat) (name : String)
    (partial_ : width ≠ t.text.length) (word : Logical.contextual (name ++ t.text.drop width)) :
    let marks := [(0,{width,spelling? := some name})]
    let token := Logical.markedName t marks
    token.text = name ++ t.text.drop width ∧
      token.placeKey.text = (RowBinding.compose t marks id fun _ _ k => (privateSymbol k,true)).text := by
  simp [Logical.markedName,LocalMark.word?,Logical.withParts,Logical.suppliedParts,Id.run,partial_,word,Vive.Surface.Token.placeKey]

/-- A lexical worker introduces a role only for the fragment that wrote it. -/
theorem worker_role (calls : Callables) (site : Vive.Surface.Site) (inputs : StatementInputs) (name slot : String) :
    let roles := calls.workerFormals.insert name ((calls.workerScope? site).toList.map (·,WorkerSlot.mk slot site.line))
    ({calls with workerFormals := roles} : Callables).workerInput inputs.definition name ↔
      calls.workerOwner? site = some inputs.definition := by
  simp only [Callables.workerOwner?,Callables.workerScope?,Callables.workerInput,
    Callables.workerSlot?,Callables.workerBinding?,Std.HashMap.getElem?_insert_self,Option.some_bind]
  cases calls.bodySites[site.line-1]? with
  | none => simp
  | some row =>
    cases owner : row.statement? with
    | none => cases empty : row.caller.isEmpty <;> simp [owner,empty,guard,Alternative.failure]
    | some d =>
      by_cases h : d = inputs.definition
      · simp [owner,h]
      · simp [owner,h,Ne.symm h]

/-- Explicit and omitted arguments can use a worker grant through a
    relay only if the recorded path contains its supplying input. -/
theorem worker_relay (roles : List (WorkerOwner × WorkerSlot)) (uses : List ((String × Nat) × OperandUse)) :
    Callables.workerRelay? roles uses = none ↔ ∀ site key,
      (site,.supplied key) ∈ uses → roles.lookup (.operand site (slotName key) 0) = none := by
  rw [Callables.workerRelay?,List.findSome?_eq_none_iff]
  constructor
  · intro h site key member
    exact h (site,.supplied key) member
  · rintro h ⟨site,role⟩ member
    cases role <;> try rfl
    exact h _ _ member

/-- A sole worker grant cannot redirect a sibling operand or a forwarded
    use from a different input, even under the same public label. -/
theorem independent_operand (calls : Callables) (t : Vive.Surface.Token) (held : Std.HashSet String)
    (id : String × Nat) (key : String) (offset : Nat) (slot : WorkerSlot)
    (label : calls.workerFormals[(if t.role matches .spelling _ | .composed _ then t.operandName else t).unquoted.text]? =
      some [(.operand id key offset,slot)])
    (other : calls.workerOperand? t ≠ some (.operand id key offset))
    (relay : ∀ row input, calls.bodySites[t.sourceLine-1]? = some row →
      (id,.supplied input) ∈ (row.token t.sourceColumn).uses row → slotName input ≠ key ∨ offset ≠ 0) :
    calls.workerToken t held = t := by
  let grant := WorkerOwner.operand id key offset
  have miss (a : WorkerOwner) (h : a ≠ grant) : [(grant,slot)].lookup a = none := by
    simp [List.lookup,beq_eq_false_iff_ne.mpr h]
  have lexical : ((calls.fragment? t.toSite).bind fun a =>
      [(grant,slot)].lookup (.statement a.definition)) = none := by
    cases calls.fragment? t.toSite with
    | none => rfl
    | some a => exact miss (.statement a.definition) (by simp [grant])
  have direct : ((calls.workerOperand? t).bind fun owner => [(grant,slot)].lookup owner) = none := by
    cases sel : calls.workerOperand? t with
    | none => rfl
    | some owner => exact miss _ (by simpa [sel,grant] using other)
  have supply : calls.workerSupply? t [(grant,slot)] = none := by
    simp only [Callables.workerSupply?,direct]
    cases found : calls.bodySites[t.sourceLine-1]? with
    | none => rfl
    | some row =>
      apply (worker_relay ..).mpr
      intro site input member
      apply miss
      intro same
      obtain ⟨rfl,name,off⟩ := WorkerOwner.operand.inj same
      exact (relay row input found member).elim (· name) (· off.symm)
  dsimp only [grant] at lexical supply
  simp only [Callables.workerToken,Id.run]
  erw [label]
  simp [lexical,supply]

/-- Equivalent spellings of one lexical input give the same worker
    grants, including their offsets, widths and defining sites. -/
theorem worker_spellings (same : slotName left = slotName right) :
    (TokenOrigin.bound left carrier i).workers row col =
      (TokenOrigin.bound right carrier i).workers row col := by
  simp only [TokenOrigin.workers,same]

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
    | mk site name role width continuation lexical =>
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
    ∃ mark, Layout.Marks.Marked sites input mark ∧ result = Logical.markedName (Layout.Marks.issued sites input) mark sites := by
  obtain ⟨t,here,selected⟩ := Layout.Marks.item.mp out
  cases Option.some.inj (here.symm.trans at_)
  rcases selected with ⟨w,seen,eq⟩ | ⟨_,eq⟩
  · exact ⟨w,seen,eq.symm⟩
  · simp [←eq] at changed

theorem private_token {tokens : Array Vive.Surface.Token} {i : Nat} (at_ : tokens[i]? = some input)
    (out : (Logical.privateTokens sites tokens)[i]? = some result) (changed : result ≠ Layout.Marks.issued sites input) :
    (∃ mark, Layout.Marks.Marked sites input mark ∧ result = Logical.markedName (Layout.Marks.issued sites input) mark sites) ∨
    (let issued := Layout.Marks.issued sites input
     (Logical.suppliedParts sites issued ≠ [] ∨ Layout.Marks.AssembledQuote sites issued) ∧
       result = {issued with role := .composed (Logical.suppliedParts sites issued)}) := by
  obtain ⟨t,here,selected⟩ := Layout.Marks.item.mp out
  cases Option.some.inj (here.symm.trans at_)
  rcases selected with ⟨w,seen,eq⟩ | ⟨_,eq⟩
  · exact .inl ⟨w,seen,eq.symm⟩
  · rw [←eq] at changed ⊢
    exact .inr (Layout.Marks.supplied_mark changed)

end ViveProofs.Parser.Family.Fragment
