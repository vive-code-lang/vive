-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Replace.Reader
import ViveProofs.Parser.Family.Lines.Lookup
import ViveProofs.Parser.Family.Lines.Staged
import ViveProofs.Parser.Family.Projection.Origin
import ViveProofs.Parser.Family.Composed.Binding

/-! A static code projection preserves physical lines, including
    previously declared fields and optional lookup synthesis. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Source (Line)
namespace Projection
open Parser.Family.Projection (Binds intro row_origin)
open Diagnostics.Substitution (output)

private theorem projectedBindings grouped env row (ok : Environment env) :
    Environment ((Vive.Surface.Frame.CodeProjection.cellBindings grouped env row).getD env) := by
  unfold Vive.Surface.Frame.CodeProjection.cellBindings
  split
  · exact ok
  · rw [Std.HashMap.fold_eq_foldl_toList]
    generalize env.toList = xs
    let add (cells : Option Vive.Surface.Frame.Substitution.Bindings) (p : String × String) :=
      match Vive.Surface.Frame.primitiveCell? p.2 with
      | none => cells
      | some n => some ((cells.getD env).insert p.1 (toString n))
    have fold (cells) (valid : Environment (cells.getD env)) :
        Environment ((xs.foldl add cells).getD env) := by
      induction xs generalizing cells with
      | nil => exact valid
      | cons p xs ih =>
        rw [List.foldl_cons]
        apply ih
        unfold add
        split
        · exact valid
        · exact valid.insert _ (integer _)
    exact fold none ok

private theorem copied (names) (ok : Environment env) :
    Environment (Vive.Surface.Frame.CodeProjection.aliasValues names env) := by
  unfold Vive.Surface.Frame.CodeProjection.aliasValues
  suffices ∀ acc, Environment acc → Environment
      (names.foldl (fun acc (key,name) => (env[key]?).elim acc (acc.insert name)) acc) from this env ok
  induction names with
  | nil => exact fun _ h => h
  | cons p _ ih =>
    intro acc valid
    obtain ⟨key,name⟩ := p
    rw [List.foldl_cons]
    apply ih
    cases h : env[key]? with
    | none => simpa [h] using valid
    | some v => simpa [h] using valid.insert name (ok key v h)

private theorem binds (books : Books codes) : Binds Environment codes path := by
  refine ⟨projectedBindings, ?_⟩
  intro lines r env prev stop d ok step
  have lexical : Books (Parser.Family.Projection.lexicalScope codes env) := by
    unfold Parser.Family.Projection.lexicalScope
    split <;> exact books
  cases step with
  | loop _ capture use_ =>
    intro vs hit
    exact copied _ (selectedColumns _ (selected use_ capture.2.1 lexical ok vs hit) ok)
  | staged _ use_ =>
    have valid := directiveValues use_ ok (by intro xs eq; cases eq; exact lexical)
    cases d with
    | binding key value => exact many (xs:= [(key,value)]) ok (List.forall_mem_cons.mpr ⟨valid,by simp⟩)
    | rows _ _ => exact fun vs hit => copied _ (selectedColumns _ (valid vs hit) ok)

theorem lookupHeader {first : ExpandedRow} {body : Array ExpandedRow} (clean : Single first.text) :
    Written (Lookup.block path ((#[first] ++ body).map (·.text)) 0).header.words := by
  have front (x : String) (xs : Array String) : (#[x] ++ xs)[0]! = x := by
    rw [getElem!_pos _ _ (by simp; omega),Array.getElem_append_left (by simp)]; rfl
  simpa [Lookup.block,front,Vive.Source.Line.words,Vive.Source.Instruction.words] using namedMacro (catalogTokens clean)

private theorem title {row : ExpandedRow} (input : Written lines.toList) (h : intro path lines pos row) : Single row.text := by
  obtain ⟨data,rs,title_,mem⟩ := h
  let ws := (Vive.Source.catalogWords lines[pos]!.toSubstring).drop 1
  have rest : Written ws := fun _ m => catalogWords (input.at_ pos) _ (List.mem_of_mem_drop m)
  have kept : Written (Vive.Surface.Frame.CodeProjection.published ws
      (Vive.Source.RowHead.begins lines[pos]!.toSubstring ["pub"])) := by
    unfold Vive.Surface.Frame.CodeProjection.published
    have raw : Written (if ws.head? == some "table" then "static" :: ws.dropLast else ws) := by
      split
      · exact List.forall_mem_cons.mpr ⟨by decide, fun _ h => rest _ (List.dropLast_subset _ h)⟩
      · exact rest
    dsimp only
    split
    · exact List.forall_mem_cons.mpr ⟨by decide,raw⟩
    · exact raw
  have head := kept.join (by decide : Single " ")
  unfold Parser.Family.Projection.Intro at title_
  split at title_
  · obtain ⟨labels,plan,rfl⟩ := title_
    have intro_ : Written labels.toList := lookup plan (lookupHeader head)
    rw [Array.toList_map] at mem
    obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
    exact intro_ _ hit
  · rw [title_] at mem
    cases List.mem_singleton.mp mem
    exact head

private theorem schema {row : ExpandedRow} (input : Written lines.toList)
    (h : Parser.Family.Projection.Schema (Parser.Family.Projection.content lines pos stop) row rest) :
    Single row.text := by
  obtain ⟨head,rows,src,fields⟩ := h
  have original (r : ExpandedRow) (hit : r ∈ head :: rows) : Single r.text := by
    obtain ⟨i,hi,rfl⟩ := Parser.Family.Projection.member (src.symm ▸ hit)
    exact input _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have header := original _ (.head rows)
  split at fields
  · rw [fields.1]
    apply Single.append (Single.append header (by decide : Single " "))
    apply Written.join _ (by decide : Single " ")
    intro word hit
    obtain ⟨r,in_,token⟩ := List.mem_flatMap.mp hit
    exact words (original r (.tail _ (List.takeWhile_subset _ in_))) word token
  · rwa [fields.1]

private theorem tupleParts (h : OutputRows rows) :
    Written (Vive.Surface.Frame.CodeProjection.tupleParts rows) := by
  induction rows with
  | nil => simp [Vive.Surface.Frame.CodeProjection.tupleParts,Written]
  | cons r rs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp h
    have src : Single r.text.trimLeft := by
      unfold Single
      rw [Text.trimLeft]
      exact fun m => one (List.dropWhile_subset _ m)
    rw [Vive.Surface.Frame.CodeProjection.tupleParts]
    split
    · exact List.forall_mem_cons.mpr ⟨src,ih rest⟩
    split
    · exact List.forall_mem_cons.mpr ⟨src,by simp⟩
    · refine List.forall_mem_cons.mpr ⟨?_,ih rest⟩
      unfold Single
      rw [take_eq]
      exact fun m => src (List.mem_of_mem_take m)

open Vive.Surface.Frame.CodeProjection (memberText) in
private theorem memberText_single (r : ExpandedRow) (h : Single r.text) :
    Single (memberText r) := by
  simp only [memberText,List.forIn_eq_foldlM,Id.run,pure_bind]
  split <;> try exact h
  simp only [bind,pure,Functor.map,←List.foldl_eq_foldlM]
  have both {c : Prop} [Decidable c] {s : String} (clean : Single s) :
      Single (if c then r.text else s) := by split <;> assumption
  apply both
  refine Single.append ?_ (Single.extract h _ _)
  apply List.foldlRecOn (motive := fun v : ForInStep (MProd _ (MProd _ (MProd _ (MProd _ String)))) =>
    Single v.value.snd.snd.snd.snd)
  · exact (by decide : Single "")
  intro x hx a _
  cases x with
  | done => exact hx
  | yield =>
    dsimp only
    repeat' first | exact hx | split
    all_goals exact Single.append (Single.append hx (Single.extract h _ _)) (integer _)

private theorem leaf {r : ExpandedRow} (raw : Single text) (valid : Environment env)
    (entry : Parser.Family.Projection.Entry src grouped {text,origin} k env r)
    (others : ∀ a, src a → Single a.text) : Single r.text := by
  have one (r : ExpandedRow) (n) (src : Single r.text) :
      Single (Vive.Surface.Frame.Substitution.instantiate r.origin r.text n env "  ").text := by
    unfold Single
    simp only [String.toList,output]
    exact ordinary src (by decide : Single "  ") valid
  rcases Parser.Family.Projection.spelling entry with rfl | ⟨cells,_,sub,rfl⟩
  · exact one _ k raw
  · obtain ⟨args,scope,sub⟩ := sub
    let hd := Parser.Family.Projection.boundRow k env {text,origin}
    let tail := args.map (Vive.Surface.Frame.CodeProjection.bindMore k env)
    have rows : OutputRows (hd :: tail) := by
      refine List.forall_mem_cons.mpr ⟨one _ k raw,?_⟩
      intro r mem
      obtain ⟨x,at_,rfl⟩ := List.mem_map.mp mem
      exact one x _ (others _ (scope _ at_))
    have ws : Written (Vive.Surface.Frame.CodeProjection.memberLine grouped hd tail).words := by
      unfold Vive.Surface.Frame.CodeProjection.memberLine
      split
      · apply assigned_row
        intro w hit
        obtain ⟨a,mem,word⟩ := List.mem_flatMap.mp hit
        exact words (memberText_single a (rows a mem)) w word
      · exact tupleParts rows
    have kept : Written cells := fun w mem => ws w (sub mem)
    exact Single.append (by decide) (kept.join (by decide))

private theorem concat (h : Written xs) (init : Single s) : Single (xs.foldl (· ++ ·) s) := by
  induction xs generalizing s with
  | nil => exact init
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp h
    exact ih rest (init.append head)

/-- Source attributes are decoded bytes. Every byte of a spliced column
    is encoded before it is inserted into another physical row. -/
private theorem rendered {token : String} (book : Book group) (attrs : group.attributes = some a)
    (h : Parser.Family.Projection.Rendered a d key token) : Single token := by
  obtain ⟨_,_,_,rfl,_⟩ := book.cells _ attrs
  obtain ⟨_,_,parts,_,_,_,values,rfl⟩ := h
  have valid : Written parts := by
    intro hex hit
    obtain ⟨_,_,_,_,data,_,rfl⟩ := values.member hit
    exact encoded data
  exact token_line (concat valid (by decide : Single ""))

private theorem part (known : Books codes) (raw : Single x)
    (h : Parser.Family.Projection.Part codes x y) : Single y := by
  unfold Parser.Family.Projection.Part at h
  split at h
  · obtain ⟨_,_,_,_,_,_,ref,attrs,_,body⟩ := h
    exact rendered (known.1 _ _ ref) attrs body
  · split at h
    · exact h ▸ raw
    · split at h
      · exact h ▸ raw
      · split at h
        · obtain ⟨_,_,_,_,ref,_,attrs,_,body⟩ := h
          exact rendered (known.1 _ _ ref) attrs body
        · exact h ▸ raw

private theorem nextPiece_books {scope : Vive.Surface.Frame.Codes} (known : Books scope)
    (sites : List Vive.Surface.Frame.ByteOperand) (token : String) :
    Books (Vive.Surface.Frame.CodeProjection.nextPiece scope sites token).1 := by
  cases sites with
  | nil => exact known
  | cons key tail =>
    simp only [Vive.Surface.Frame.CodeProjection.nextPiece]
    split
    · change Books ((scope.labelReader key.owner? none key.family).getD scope)
      unfold Vive.Surface.Frame.Codes.labelReader
      cases key.owner?.bind (fun owner => scope.declaration? owner.file) with
      | none => exact known
      | some ns =>
        dsimp only
        split
        · exact known
        · exact known.inDefinition ns
    · exact known

private theorem pieces {scope : Vive.Surface.Frame.Codes} (known : Books scope)
    (src : Written xs) (h : Parser.Family.Projection.Pieces scope sites inside xs ys) : Written ys := by
  induction xs generalizing sites inside ys with
  | nil => cases h; simp [Written]
  | cons x xs ih =>
    obtain ⟨_,_,rfl,one,rest⟩ := h
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp src
    refine List.forall_mem_cons.mpr ⟨?_,ih tail rest⟩
    split at one
    · exact part (nextPiece_books known sites x) here one
    · exact one ▸ here

section
open Vive.Surface.Frame

private theorem splitParts (h : Single text) (sep : Char) :
    Written (text.splitOn (String.singleton sep)) := by
  have ok {chars fields} (p : Text.Delimited sep chars fields) (clean : '\n' ∉ chars) : Written fields := by
    induction p with
    | last => simpa [Written,Single] using clean
    | more _ _ ih =>
      simp only [List.mem_append,List.mem_cons,not_or] at clean
      exact List.forall_mem_cons.mpr ⟨clean.1,ih clean.2.2⟩
  exact ok ((Text.splitOn_iff text sep).mp rfl) h

/-- Rendering a quoted component can erase backticks. The remaining
    characters all come from the original component. -/
private theorem quotedPart (ok : Single s) :
    Single (Logical.renderedName (Vive.Surface.Site.token default s)).text := by
  unfold Logical.renderedName
  split
  · exact ok
  · dsimp only
    split
    · exact ok
    · have sub {xs ys} (h : Text.Replaces ['`'] [] xs ys) : ys.Sublist xs := by
        induction h with
        | stop => exact .slnil
        | hit _ _ ih => exact ih.cons _
        | skip _ _ ih => exact ih.cons₂ _
      exact fun hit => ok ((sub (Text.replacement s "`" "" (by decide))).subset hit)

private theorem quotedPath (ok : Single path) :
    Single (if !path.contains '`' then path else
      ".".intercalate ((path.splitOn ".").map fun part =>
        (Logical.renderedName (Vive.Surface.Site.token default part)).text)) := by
  split
  · exact ok
  · apply Written.join _ (by decide : Single ".")
    intro _ h
    obtain ⟨part,hit,rfl⟩ := List.mem_map.mp h
    exact quotedPart (splitParts ok '.' part hit)

private theorem catalogOperandParts (ok : Single s) (hit : CodeColumns.operand? s = some (offset,book,key)) :
    Single (s.take offset) ∧ Single book ∧ Single key := by
  unfold CodeColumns.operand? Vive.Source.memberParts? at hit
  dsimp only at hit
  split at hit
  · cases hit
  · split at hit
    · cases hit
    · cases hit
      exact ⟨ok.extract _ _,(ok.extract _ _).extract _ _,ok.extract _ _⟩

private theorem selectedWord (ok : Single s) : Single (CodeProjection.selectedWord s) := by
  unfold CodeProjection.selectedWord
  dsimp only
  split
  · exact ok
  · split
    · exact Single.append (by decide : Single "..") (quotedPath (ok.drop 2))
    · split
      · rename_i hit
        obtain ⟨head,book,key⟩ := catalogOperandParts ok hit
        exact ((head.append (quotedPath book)).append (by decide : Single "::")).append (quotedPath key)
      · exact ok

private theorem selectedPieces (ok : Written xs) (quoted sites) :
    Written (CodeProjection.selectedPieces quoted sites xs).2 := by
  unfold CodeProjection.selectedPieces
  split
  · exact ok
  · intro _ h
    obtain ⟨word,hit,rfl⟩ := List.mem_map.mp h
    exact selectedWord (ok word hit)

end

private theorem rewritten {scope : Vive.Surface.Frame.Codes} (known : Books scope)
    (h : Parser.Family.Projection.Rewritten scope a b)
    (src : Single a.text) : Single b.text := by
  rcases h with rfl | ⟨_,joined,rfl⟩
  · exact src
  · have emitted := pieces known (selectedPieces (words src) _ _) joined
    exact Single.append (by decide) (emitted.join (by decide))

theorem file (h : Parser.Family.Projection.Expansion path lines pos previous fs books index stop ys outer move)
    (rows : Written lines.toList) (input : OutputRows previous.toList) (known : Books books.codes)
    (env : Environment outer.values := by intro k v eq; simp at eq) :
    OutputRows ys ∧ Books index.codes := by
  have scope : Books index.codes := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ok,_⟩ := h
    exact advance input known ok
  refine ⟨?_,scope⟩
  intro x m
  rcases row_origin h (binds scope) env m with hd|⟨_,_,_,s,rfl⟩|⟨j,hj,_,values,k,valid,old,_,entry,mark,piece⟩
  · exact title rows hd
  · unfold Vive.Surface.Frame.CodeProjection.bindColumns
    split
    · exact schema rows s
    · exact substituted_text (schema rows s) env
  · obtain ⟨_,frag,projected⟩ := piece
    apply rewritten scope projected
    rcases frag with rfl | ⟨src,ys,plan,y,hit,rfl⟩
    · rw [mark.text]
      apply leaf (rows _ (Array.mem_toList_iff.mpr (Array.getElem_mem hj))) valid entry
      rintro _ ⟨i,hi,rfl⟩
      exact rows _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
    · obtain ⟨r,mem,env,_,env_,_,_,entry,mark⟩ := Parser.Family.Projection.origin plan (binds scope) (by intro k v eq; simp at eq) hit
      obtain ⟨i,live,_,rfl⟩ := Parser.Family.Projection.physical_member mem
      have text : Written (Parser.Family.Projection.physical src.source).toList := by
        simpa [Parser.Family.Projection.physical,Written,Single] using ((Text.splitOn_iff src.source '\n').mp rfl).clean
      change Single y.text
      rw [mark.text]
      apply leaf (text _ (Array.mem_toList_iff.mpr (Array.getElem_mem live))) env_ entry
      intro a hit
      obtain ⟨j,hj,_,rfl⟩ := Parser.Family.Projection.physical_member hit
      exact text _ (Array.mem_toList_iff.mpr (Array.getElem_mem hj))

end Projection

end Lines

end ViveProofs.Parser.Family
