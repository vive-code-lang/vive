-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Places
import ViveProofs.Parser.Pass

/-! Range expansion builds an ordered list of operands. It preserves
    the written expressions for overrides, including effectful ones. -/
namespace ViveProofs.Parser.Ranges
open Vive.Surface Vive.Surface.Frame
open Vive.Compiler.Correspondence.Framed (expandRangeM_iff)

private theorem refused : ¬Reads (Frame.problem mark msg : Compile α) s x t := by
  intro h; cases h

def positional (args : List Expr) := args.filter fun e => (namedArgument? e).isNone

private abbrev Parts := MProd Bool (MProd (Array (Token × Expr)) (Array Expr))

private theorem partitioned {step : Expr → Parts → Compile (ForInStep Parts)} {args : List Expr}
    (read : Reads (forIn args a step) s z t)
    (one : ∀ x a u r v, Reads (step x a) u r v →
      ∃ b, r = .yield b ∧ v = u ∧ b.2.1.toList = a.2.1.toList ++ (namedArgument? x).toList ∧
        b.2.2.toList = a.2.2.toList ++ positional [x]) :
    t = s ∧ z.2.1.toList = a.2.1.toList ++ args.filterMap namedArgument? ∧
    z.2.2.toList = a.2.2.toList ++ positional args := by
  induction args generalizing s a with
  | nil => cases read; simp [positional]
  | cons x xs ih =>
    rw [List.forIn_cons] at read
    obtain ⟨_,_,first,rest⟩ := (reads_bind ..).mp read
    obtain ⟨_,rfl,rfl,h,k⟩ := one _ _ _ _ _ first
    obtain ⟨rfl,left,right⟩ := ih rest
    rw [left,right,h,k]
    cases e : namedArgument? x <;> simp [e,positional,List.append_assoc]

def supplied (s : Cursor) (sources : String → Option OperandRange) (gap : Expr) (key : String)
    (mode : Expr → String) (initializing := true) : Option Expr := do
  let label := gap.site.token key
  let value ← match sources key with
    | some (.fill e) => some e
    | some (.fields source _) => some (.field source label)
    | _ => if s.hasPlace key then some (s.placeExpr label) else none
  let mode := operandMode (operandRange? gap initializing) (mode value)
  return if mode.isEmpty then value else .unary (gap.site.token mode) value

inductive Aligned (key : β → String) (supply : β → Option Expr) : List β → List (Token × Expr) → List Expr → Prop
  | done : Aligned key supply [] [] []
  | named (eq : label.text = key f) (rest : Aligned key supply fs labels ys) :
      Aligned key supply (f::fs) ((label,x)::labels) (x::ys)
  | supplied (found : supply f = some x) (rest : Aligned key supply fs labels ys) :
      Aligned key supply (f::fs) labels (x::ys)

theorem Aligned.width (h : Aligned key supply fs labels ys) : ys.length = fs.length := by induction h <;> simp_all

private abbrev Plan := MProd (Array Expr) (List (Token × Expr))

private theorem picks {supply : State → β → Option Expr} {step : β → Plan → Compile (ForInStep Plan)} {fields : List β}
    (read : Reads (forIn fields a step) s z t) (all : z.2 = [])
    (one : ∀ f a u r v, Reads (step f a) u r v →
      ∃ x more, r = .yield ⟨a.1.push x,more⟩ ∧ v = u ∧
        ((a.2 = more ∧ supply u f = some x) ∨ ∃ label, a.2 = (label,x)::more ∧ label.text = key f)) :
    t = s ∧ ∃ ys, z.1.toList = a.1.toList ++ ys ∧ Aligned key (supply s) fields a.2 ys := by
  induction fields generalizing s a with
  | nil => cases read; exact ⟨rfl,[],by simp,by rw [all]; exact .done⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at read
    obtain ⟨_,_,first,rest⟩ := (reads_bind ..).mp read
    obtain ⟨y,_,rfl,rfl,used⟩ := one _ _ _ _ _ first
    obtain ⟨rfl,ys,out,aligned⟩ := ih rest
    refine ⟨rfl,y::ys,by simpa using out,?_⟩
    rcases used with ⟨same,sent⟩ | ⟨label,eq,match_⟩
    · rw [same]; exact .supplied sent aligned
    · rw [eq]; exact .named match_ aligned

/-- Each named expression occupies its field in declaration order. The
    other fields are supplied from the original cursor, projection or
    literal. Expansion itself leaves the compiler state unchanged. -/
theorem ordered (site : Token) (args : List Expr) (fields : List β) (key : β → String) (mode : β → Expr → String)
    (seg : (positional args).span (!rangeArgument ·) = (pre,gap::post))
    (ok : Reads (expandArguments site args fields key mode initializing) s out t) :
    t = s ∧ out.length = fields.length ∧ ∃ sources ys,
      operandSources? (operandRange? gap initializing) s.sourceFields = some sources ∧ out = pre ++ ys ++ post ∧
      Aligned key (fun f => supplied s.cursor sources gap (key f) (mode f) initializing)
        ((fields.drop pre.length).take (fields.length - pre.length - post.length))
        (args.filterMap namedArgument?) ys := by
  unfold expandArguments at ok
  obtain ⟨⟨_,labels,slots⟩,_,scan,done⟩ := (reads_bind ..).mp ok
  obtain ⟨rfl,names,values⟩ := partitioned scan (by
    intro x a u r v h
    dsimp only at h
    cases e : namedArgument? x <;> simp [e,reads_ite,refused] at h
    · exact ⟨_,h.1.symm,h.2.symm,by simp [e,positional]⟩
    · exact ⟨_,h.2.1.symm,h.2.2.symm,by simp [e,positional]⟩)
  change slots.toList = positional args at values
  change labels.toList = args.filterMap namedArgument? at names
  dsimp only at done
  rw [values,names] at done
  obtain ⟨_,bound,ys,fill,eq⟩ := (expandRangeM_iff site _ fields _ _ seg).mp done
  obtain ⟨_,_,get_,fill⟩ := (reads_bind ..).mp fill
  obtain ⟨rfl,rfl⟩ := reads_get.mp get_
  split at fill <;> try exact (refused fill).elim
  rename_i sources find
  obtain ⟨⟨all,rest⟩,_,walk,tail⟩ := (reads_bind ..).mp fill
  cases rest with
  | cons pair more => cases pair; simp [reads_ite,refused] at tail
  | nil =>
    obtain ⟨same,rfl⟩ := (reads_pure _).mp tail
    let selected := fun (q : State) f => supplied q.cursor sources gap (key f) (mode f) initializing
    obtain ⟨rfl,zs,used,aligned⟩ := picks (key:=key) (supply:=selected) walk rfl (by
      intro f a u r v h
      simp only [pure_bind] at h
      split at h
      case' h_1 k value later eq =>
        split at h
        next name =>
          cases h
          exact ⟨value,later,rfl,rfl,.inr ⟨k,eq,beq_iff_eq.mp name⟩⟩
      all_goals
        unfold selected supplied
        generalize sources (key f) = choice at h ⊢
        rcases choice with _|(_|_|_)
        all_goals first
          | cases h; exact ⟨_,_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
          | obtain ⟨_,_,allowed,h⟩ := (reads_bind ..).mp h
            obtain ⟨_,_,get_,valid⟩ := (reads_bind ..).mp allowed
            obtain ⟨rfl,rfl⟩ := reads_get.mp get_
            split at valid <;> try exact (refused valid).elim
            rename_i visible
            change u.cursor.hasPlace (key f) = true at visible
            cases valid
            cases h
            exact ⟨_,_,rfl,rfl,.inl ⟨rfl,by simp [visible]⟩⟩)
    change all.toList = zs at used
    subst ys; subst zs
    refine ⟨rfl,?_,sources,_,find,eq,aligned⟩
    rw [eq,List.length_append,List.length_append,aligned.width]
    simp only [List.length_take,List.length_drop]
    omega
end ViveProofs.Parser.Ranges
