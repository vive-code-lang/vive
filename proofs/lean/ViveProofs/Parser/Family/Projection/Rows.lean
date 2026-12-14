-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Projection
import ViveProofs.Parser.Family.Whole
import ViveProofs.Parser.Family.Directive.Request
import ViveProofs.Parser.Family.Block.Capture
import ViveProofs.CoreSyntax.Delimiter

namespace ViveProofs.Parser.Family.Projection
open Vive.Surface Vive.Surface.Frame Vive.Surface.Frame.CodeProjection
open Vive.Core.Result (bind_ok)
open FamilyOutput (InstanceScope)

theorem index_eq (raw : Nat → α) (first stop) : (RowIndex.of raw first stop).read = raw := by
  funext i
  unfold RowIndex.read RowIndex.of
  dsimp only
  by_cases lower : i < first
  · simp [lower]
  have at_ : i-first+first = i := by omega
  by_cases live : i-first < stop-first <;> simp [lower,Array.getElem?_ofFn,live,at_]

theorem headers_eq (path lines first stop) : (headers path lines first stop).read = readHeader path lines :=
  index_eq _ _ _

/-- Projected rows use the same staged selector as assembly fragments. -/
def Selected (codes : Codes) (path : String) (row : ExpandedRow)
    (env : Substitution.Bindings) (f : Family) :=
  ∃ ts, lex path row.text row.origin.number = .ok ts ∧
    Staged.Loop (Thunk.pure (.ok codes)) path (rowTemplate ts) env f codes.fragmentSites

theorem selected_iff : select codes path row env = .ok f ↔ Selected codes path row env f := by
  simp only [select,selectTokens,Selected,Layout.bind_result,Staged.loop_iff]

/-- The selected header includes every authored row through its closing delimiter.
    A condition or binding sees the same preceding codebooks as a loop. -/
inductive Choice (codes : Codes) (path : String) (lines : Array String) (i : Nat)
    (env : Substitution.Bindings) (previous : Option Bool) : Option (Nat × FamilyDirective.Action) → Prop where
  | plain (loop_ : ¬ (keyword? lines i == some "for"))
      (other : ¬ (keyword? lines i).any (["let", "if", "else"].contains ·)) :
      Choice codes path lines i env previous none
  | loop (key : keyword? lines i == some "for")
      (capture : Block.Capture path lines i ts stop)
      (family : Selected codes path ⟨Block.source lines i stop,{number:=i+1}⟩ env f) :
      Choice codes path lines i env previous (some (stop, .rows f none))
  | staged (key : (keyword? lines i).any (["let", "if", "else"].contains ·))
      (use_ : Staged.Request path (FamilyBody.group lines i).2
        (1+i) env (Thunk.pure (.ok codes)) previous d codes.fragmentSites) :
      Choice codes path lines i env previous (some ((FamilyBody.group lines i).1,d))

/-- Reusing a parsed loop prefix preserves the complete result in every
    iteration, including errors in the header and the selected rows. -/
theorem loop_action (key : keyword? lines i == some "for") :
    action codes path lines i env prev = (do
      let (ts,stop) ← StaticBlock.header path lines i
      let f ← selectTokens codes path ts env
      return some (stop, .rows f none)) := by
  simp only [action,readHeader,Thunk.get,key,↓reduceIte,selectTokens,FamilyDirective.loop,
    bind_assoc,pure_bind]

theorem staged_action (outside : ¬ (keyword? lines i == some "for"))
    (key : FamilyDirective.staged (keyword? lines i)) :
    action codes path lines i env prev = (do
      let (stop,ts) := selectorInput path 1 lines i
      let d ← FamilyDirective.read path ts env (Thunk.pure (.ok codes)) prev codes.fragmentSites
      return some (stop,d)) := by
  simp only [action,readHeader,Thunk.get,if_neg outside,if_pos key,FamilyDirective.read]
  cases selectorInput path 1 lines i with
  | mk stop input => cases input <;> rfl

private theorem choice (h : action codes path lines i env prev = .ok d) (live : i < lines.size) :
    Choice codes path lines i env prev d := by
  by_cases sel : keyword? lines i == some "for"
  · rw [loop_action sel] at h
    obtain ⟨⟨ts,stop⟩,header_,h⟩ := bind_ok h
    have capture := (Block.capture_iff live).mp header_
    obtain ⟨f,parsed,h⟩ := bind_ok h
    cases h
    exact .loop sel capture
      (selected_iff.mp (by simpa only [select,scanned_iff.mpr (capture.scan live),bind,Except.bind] using parsed))
  · by_cases key : FamilyDirective.staged (keyword? lines i)
    · rw [staged_action sel key] at h
      obtain ⟨d,use_,h⟩ := bind_ok h
      cases h
      exact .staged key (Staged.read_iff.mp use_)
    · simp only [action,readHeader,if_neg sel,if_neg key] at h
      cases h
      exact .plain sel key

theorem choice_iff (live : i < lines.size) :
    action codes path lines i env previous = .ok d ↔ Choice codes path lines i env previous d := by
  refine ⟨fun h => choice h live,?_⟩
  intro selected
  cases selected with
  | plain outside none_ =>
    simp only [action,readHeader,Thunk.get,FamilyDirective.staged,if_neg outside,if_neg none_,pure_bind]; rfl
  | loop key capture header_ =>
    have ok := selected_iff.mpr header_
    simp only [select,scanned_iff.mpr (capture.scan live),bind,Except.bind] at ok
    simp only [loop_action key,(Block.capture_iff live).mpr capture,bind,Except.bind,ok]
    rfl
  | staged key use_ =>
    have outside : ¬ (keyword? lines i == some "for") := by
      intro h
      rw [beq_iff_eq.mp h] at key
      contradiction
    simp only [staged_action outside key,selectorInput,Staged.read_iff.mpr use_,
      bind,Except.bind,pure,Except.pure]

attribute [local irreducible] Substitution.instantiate

def boundRow (margin : Nat) (env : Substitution.Bindings) (r : ExpandedRow) :=
  Substitution.instantiate r.origin r.text margin env "  "

def rowBindings (grouped : Bool) (margin : Nat) (env : Substitution.Bindings) (r : ExpandedRow) :=
  (cellBindings grouped env (FamilyFragment.invokes (boundRow margin env r))).getD env

private theorem bound_eq (cells : Option Substitution.Bindings) (f : Substitution.Bindings → ExpandedRow) env :
    cells.elim (f env) f = f (cells.getD env) := by cases cells <;> rfl

def payload (scope : InstanceScope) (codes : Codes) (grouped : Bool) (margin : Nat) (env : Substitution.Bindings) (r : ExpandedRow) (body : List ExpandedRow) :=
  let bound := boundRow margin env r
  let more := body.map (bindMore margin env)
  if FamilyFragment.invokes bound then bound::more else members grouped bound more scope codes.fragmentSites

private theorem invocation_eq (cells : Option Substitution.Bindings) (f : Substitution.Bindings → ExpandedRow) env :
    (if cells.isSome then FamilyFragment.invokes (cells.elim (f env) f) else FamilyFragment.invokes (f env)) =
      FamilyFragment.invokes (cells.elim (f env) f) := by cases cells <;> rfl

def lexicalScope (codes : Codes) (env : InstanceScope) :=
  if env.source?.isSome then env.codes codes else codes

def placed (env : InstanceScope) (rows : List ExpandedRow) := rows.map env.locate

mutual
  /-- Nesting extends the bindings only within the indented body. -/
  inductive Rows (grouped : Bool) (codes : Codes) (path : String) (lines : Array String) (sites : Std.HashSet Nat) :
      InstanceScope → Option Bool → Nat → List ExpandedRow → List ExpandedRow → Prop where
    | nil : Rows grouped codes path lines sites env prev margin [] []
    | row (align : indent r = margin) (plain : Choice (lexicalScope codes env) path lines (r.origin.number-1) env.values prev none)
        (cut : CoreSyntax.Cut (follows sites (FamilyFragment.invokes (boundRow margin (rowBindings grouped margin env.values r) r)) margin) tail body next_)
        (rest : Rows grouped codes path lines sites env none margin next_ out) :
        Rows grouped codes path lines sites env prev margin (r::tail)
          (placed env (payload env codes grouped margin (rowBindings grouped margin env.values r) r body) ++ out)
    | binding (align : indent r = margin) (read : Choice (lexicalScope codes env) path lines (r.origin.number-1) env.values prev (some (stop, .binding key_ value_)))
        (rest : Rows grouped codes path lines sites (env.insert key_ value_) none margin (tail.dropWhile (·.origin.number ≤ stop)) out) :
        Rows grouped codes path lines sites env prev margin (r::tail) out
    | loop (align : indent r = margin) (read : Choice (lexicalScope codes env) path lines (r.origin.number-1) env.values prev (some (stop, .rows f test)))
        (cut : CoreSyntax.Cut (follows sites true margin)
          (tail.dropWhile (·.origin.number ≤ stop)) (first::body) next_)
        (each : Copies grouped codes path lines sites env f (indent first) (first::body) f.rows.toList.zipIdx expanded)
        (rest : Rows grouped codes path lines sites env test margin next_ out) :
        Rows grouped codes path lines sites env prev margin (r::tail) (expanded ++ out)

  inductive Copies (grouped : Bool) (codes : Codes) (path : String) (lines : Array String) (sites : Std.HashSet Nat) :
      InstanceScope → Family → Nat → List ExpandedRow →
        List (Array String × Nat) → List ExpandedRow → Prop where
    | nil : Copies grouped codes path lines sites env f m body [] []
    | cons (bound : Rows grouped codes path lines sites ((env.plan f lines).select values.1 values.2) none m body rows)
        (rest : Copies grouped codes path lines sites env f m body tail out) :
        Copies grouped codes path lines sites env f m body (values::tail) (rows ++ out)
end

private theorem pushed (env : InstanceScope) (xs : List ExpandedRow) (s : Array ExpandedRow) :
    (xs.foldl (fun acc r => acc.push (env.locate r)) s).toList = s.toList ++ placed env xs := by
  induction xs generalizing s with
  | nil => simp [placed]
  | cons x xs ih => simp [ih,placed,List.append_assoc]

private theorem choose (p : Bool) (a b : Except String α) (k : α → Except String β) :
    (if p then a >>= k else b >>= k) = (if p then a else b) >>= k := by cases p <;> rfl

private theorem indexed (env : InstanceScope) (f : Family) lines
    (k : Array ExpandedRow → InstanceScope → Except String (Array ExpandedRow)) (out : Array ExpandedRow) :
    let render := fun acc (row : Array String × Nat) => k acc ((env.plan f lines).select row.1 row.2)
    let shared := match f.sites with | .common .. => true | _ => env.source?.isNone
    (if shared then f.rows.foldlM (fun acc row => render acc (row,0)) out
      else f.rows.zipIdx.foldlM render out) = f.rows.zipIdx.foldlM render out := by
  dsimp only
  cases kind : f.sites <;> cases owner : env.source? <;> try rfl
  all_goals
    simp only [Option.isNone_none,↓reduceIte,←Array.foldlM_toList,Array.toList_zipIdx]
    conv => lhs; rw [←List.zipIdx_map_fst 0 f.rows.toList,List.foldlM_map]
    congr 1
    funext acc row
    simp [InstanceScope.plan, FamilyOutput.RowSelection.select,owner,kind]

private theorem copies (go : ∀ env acc out, emit grouped codes path lines sites env m body acc = .ok out →
    ∃ ys, Rows grouped codes path lines sites env none m body ys ∧ out.toList = acc.toList ++ ys)
    (h : List.foldlM (fun acc (values : Array String × Nat) =>
      emit grouped codes path lines sites ((env.plan f lines).select values.1 values.2) m body acc) acc vs = .ok out) :
    ∃ ys, Copies grouped codes path lines sites env f m body vs ys ∧ out.toList = acc.toList ++ ys := by
  induction vs generalizing acc with
  | nil => cases h; exact ⟨[],.nil,by simp⟩
  | cons v vs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨mid,one,more⟩ := bind_ok h
    obtain ⟨xs,bound,a⟩ := go _ _ _ one
    obtain ⟨ys,rest,b⟩ := ih more
    exact ⟨xs ++ ys,.cons bound rest,by rw [b,a,List.append_assoc]⟩

theorem emitted (h : emit grouped codes path lines sites env m rows acc prev = .ok out)
    (live : ∀ r ∈ rows, r.origin.number-1 < lines.size) :
    ∃ ys, Rows grouped codes path lines sites env prev m rows ys ∧ out.toList = acc.toList ++ ys := by
  cases rows with
  | nil =>
    rw [CodeProjection.emit] at h
    · cases h; exact ⟨[],.nil,by simp⟩
    · simp
  | cons r tail =>
    rw [CodeProjection.emit] at h
    dsimp only at h
    split at h
    next aligned =>
      simp only [pure_bind] at h
      obtain ⟨d,chosen,h⟩ := bind_ok h
      have step := choice chosen (live r (.head _))
      have tail_ : ∀ y ∈ tail, y.origin.number-1 < lines.size := fun y mem => live y (.tail r mem)
      cases d with
      | none =>
        dsimp only at h
        let bind := fun values => Substitution.instantiate r.origin r.text m values "  "
        let cells := cellBindings grouped env.values (FamilyFragment.invokes (bind env.values))
        have scope : cells.getD env.values = rowBindings grouped m env.values r := rfl
        rw [invocation_eq cells bind env.values, bound_eq cells bind env.values,scope] at h
        dsimp only [bind] at h
        generalize eq : tail.span (follows sites (FamilyFragment.invokes (Substitution.instantiate r.origin r.text m (rowBindings grouped m env.values r) "  ")) m) = pair at h
        obtain ⟨body,next⟩ := pair
        have cut := CoreSyntax.cut_iff.mp eq
        obtain ⟨ys,rest,b⟩ := emitted h (fun y mem => tail_ y (cut.source.symm ▸ List.mem_append_right _ mem))
        refine ⟨_,.row (beq_iff_eq.mp aligned) step cut rest,?_⟩
        rw [pushed,List.append_assoc] at b
        exact b
      | some pair =>
        obtain ⟨stop,op⟩ := pair
        cases op with
        | binding name value =>
          have shorter := (List.dropWhile_sublist (l:=tail) (fun r => r.origin.number ≤ stop)).length_le
          obtain ⟨ys,rest,b⟩ := emitted h (fun y mem => tail_ y (List.dropWhile_subset _ mem))
          exact ⟨ys,.binding (beq_iff_eq.mp aligned) step rest,b⟩
        | rows f test =>
          dsimp only at h
          generalize eq : (tail.dropWhile (·.origin.number ≤ stop)).span (follows sites true m) = pair at h
          obtain ⟨body,next⟩ := pair
          cases body with
          | nil => contradiction
          | cons first body =>
            have cut := CoreSyntax.cut_iff.mp eq
            have inside : ∀ y ∈ first :: body ++ next, y.origin.number-1 < lines.size := by
              intro y mem
              exact live y (.tail r (List.dropWhile_subset _ (cut.source.symm ▸ mem)))
            dsimp only at h
            rw [choose] at h
            obtain ⟨mid,all,more⟩ := bind_ok h
            erw [indexed env f lines (fun acc scope => emit grouped codes path lines sites scope (indent first) (first::body) acc),
              ←Array.foldlM_toList,Array.toList_zipIdx] at all
            obtain ⟨xs,each,a⟩ := copies (fun _ _ _ h =>
              emitted h (fun y mem => inside y (List.mem_append_left _ mem))) all
            obtain ⟨ys,rest,b⟩ := emitted more (fun y mem => inside y (List.mem_append_right _ mem))
            exact ⟨xs ++ ys,.loop (beq_iff_eq.mp aligned) step cut each rest,
              by rw [b,a,List.append_assoc]⟩
    next => contradiction
termination_by rows.length
decreasing_by
  all_goals
    subst_vars
    try have split_ := congrArg List.length cut.source; simp only [List.length_append] at split_
    try
      have shorter := (List.dropWhile_sublist (l:=tail) (fun r => r.origin.number ≤ stop)).length_le
      rw [cut.source, List.length_append, List.length_cons] at shorter
    simp only [List.length_cons, List.length_append]
    omega

end ViveProofs.Parser.Family.Projection
