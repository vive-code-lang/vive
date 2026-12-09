-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Application
import ViveProofs.Arithmetic.Admission
import ViveProofs.Text.Natural

/-! Recursive storage-type syntax. Array lengths are positive decimal
    naturals. The prefix marker follows a complete array type. A range selects the requested or narrowest representation.
    A regular application retains its arguments in declaration order.
    Every argument spelling is shorter than its parent, so the production
    reader's length-derived fuel suffices for every well-formed type. -/
namespace ViveProofs.CoreSyntax.Types
open Vive.Core
open Header (bind_iff)

inductive Each (r : α → β → Prop) : List α → List β → Prop where
  | nil : Each r [] []
  | cons (first : r x y) (rest : Each r xs ys) : Each r (x::xs) (y::ys)

theorem Each.imp {r s : α → β → Prop} (xs_ : Each r xs ys) (h : ∀ x ∈ xs, ∀ y, r x y → s x y) :
    Each s xs ys := by
  induction xs_ with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons (h _ (by simp) _ first) (ih (fun x m => h x (List.mem_cons_of_mem _ m)))

theorem each_iff (f : α → Result β) : xs.mapM f = .ok ys ↔ Each (fun x y => f x = .ok y) xs ys := by
  constructor
  · intro h
    induction xs generalizing ys with
    | nil => cases h; exact .nil
    | cons a as ih =>
      rw [List.mapM_cons,bind_iff] at h
      obtain ⟨y,hy,tail⟩ := h
      obtain ⟨ys,ok,eq⟩ := bind_iff.mp tail
      cases eq
      exact .cons hy (ih ok)
  · intro e
    induction e with
    | nil => rfl
    | cons h _ ih => simp [List.mapM_cons,h,ih,bind,Except.bind,pure,Except.pure]

def Regular (name : String) (args : List String) := name ≠ "array" ∧ (name = "range" → args = [])

theorem prefixName : Header.Name "prefix" := by
  change Grammar.Lexical.Initial _ ∧ ∀ c ∈ (_ : List Char), Grammar.Lexical.Subsequent c true
  unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  decide

inductive Form : String → TypeExpr → Prop where
  | array (app : Application s "array" [elem,size]) (count : Text.Natural size n) (pos : 0 < n) (el : Form elem t) :
      Form s (.array n t)
  | arrayPrefix (app : Application s "array" [elem,"prefix"]) (el : Form elem t) :
      Form s (.app "array" [t])
  | range (app : Application s "range" args) (rep : Arithmetic.RangeAdmission args d) : Form s (.integer d)
  | named (app : Application s name args) (kind : Regular name args) (children : Each Form args ts) :
      Form s (.app name ts)

/-- Structural induction for the type reader, including all children of
    a generic application in their corresponding positions. -/
theorem Form.induct {P : String → TypeExpr → Prop} (h : Form s t)
    (array : ∀ {s elem size n t}, Application s "array" [elem,size] → Text.Natural size n → 0 < n →
      P elem t → P s (.array n t))
    (arrayPrefix : ∀ {s elem t}, Application s "array" [elem,"prefix"] → P elem t → P s (.app "array" [t]))
    (range : ∀ {s args d}, Application s "range" args → Arithmetic.RangeAdmission args d → P s (.integer d))
    (app : ∀ {s name args ts}, Application s name args → Regular name args → Each P args ts → P s (.app name ts)) : P s t := by
  cases h with
  | array a size pos child => exact array a size pos (child.induct array arrayPrefix range app)
  | arrayPrefix a child => exact arrayPrefix a (child.induct array arrayPrefix range app)
  | range a rep => exact range a rep
  | named a kind children => exact app a kind (children.imp (fun _ _ _ h => h.induct array arrayPrefix range app))
termination_by s.length
decreasing_by all_goals apply app.smaller <;> first | assumption | simp

theorem Each.left (h : Each r xs ys) (m : x ∈ xs) : ∃ y ∈ ys, r x y := by
  induction h with
  | nil => simp at m
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl | mem
    · exact ⟨_,by simp,a⟩
    obtain ⟨y,hit,val⟩ := ih mem
    exact ⟨_,List.mem_cons_of_mem _ hit,val⟩

theorem Each.right (h : Each r xs ys) (m : y ∈ ys) : ∃ x ∈ xs, r x y := by
  induction h with
  | nil => simp at m
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl | mem
    · exact ⟨_,by simp,a⟩
    obtain ⟨x,hit,val⟩ := ih mem
    exact ⟨_,List.mem_cons_of_mem _ hit,val⟩

private theorem nonempty (h : Arithmetic.RangeAdmission args d) : args ≠ [] := by
  rintro rfl; exact h

private theorem range (app : Application s "range" args) (yes : args ≠ []) :
    TypeExpr.parse (f+1) s = .ok t ↔ ∃ d, Arithmetic.RangeAdmission args d ∧ TypeExpr.integer d = t := by
  simp [TypeExpr.parse,typeApplication_iff.mpr app,yes,bind_iff,Arithmetic.parseRange_iff,pure,Except.pure]

private theorem named (app : Application s n args) (yes : Regular n args) :
    TypeExpr.parse (f+1) s = .ok t ↔ ∃ ts, args.mapM (TypeExpr.parse f) = .ok ts ∧ TypeExpr.app n ts = t := by
  have ordinary : ¬ (n = "range" ∧ args ≠ []) := fun h => h.2 (yes.2 h.1)
  simp [TypeExpr.parse,typeApplication_iff.mpr app,yes.1,ordinary,bind_iff,pure,Except.pure]

private theorem array (app : Application s "array" args) : TypeExpr.parse (f+1) s = .ok t ↔
    (∃ el size n child, args = [el,size] ∧ Text.Natural size n ∧ 0 < n ∧ TypeExpr.parse f el = .ok child ∧
      TypeExpr.array n child = t) ∨
    (∃ el child, args = [el,"prefix"] ∧ TypeExpr.parse f el = .ok child ∧ TypeExpr.app "array" [child] = t) := by
  match args with
  | [] | [_] | _::_::_::_ => simp [TypeExpr.parse,typeApplication_iff.mpr app,bind,Except.bind,throw]
  | [e,size] =>
    simp only [TypeExpr.parse,typeApplication_iff.mpr app,←Text.toNat_iff,bind_iff]
    by_cases mark : size = "prefix"
    · subst size
      have empty : "prefix".toNat? = none := by
        cases h : "prefix".toNat? with
        | none => rfl
        | some n =>
          have bad := ((Text.toNat_iff _).mp h).digits 'p' (by decide)
          exact ((by unfold Text.Digit; decide : ¬ Text.Digit 'p') bad).elim
      simp [empty,bind_iff,pure,Except.pure]
    simp only [beq_iff_eq,mark,↓reduceIte]
    cases h : size.toNat? with
    | none => simp [h,mark,and_assoc,pure,Except.pure,throw,throwThe,bind,Except.bind]
    | some n =>
      cases n <;> simp [h,mark,bind_iff,pure,Except.pure,throw,throwThe,and_assoc]

theorem parse_sound (h : TypeExpr.parse fuel s = .ok t) : Form s t := by
  induction fuel generalizing s t with
  | zero => cases h
  | succ fuel ih =>
    have done := h
    rw [TypeExpr.parse] at done
    obtain ⟨⟨name,args⟩,taken,_⟩ := Result.bind_ok done
    have app := typeApplication_iff.mp taken
    by_cases a : name = "array"
    · subst name
      rcases (array app).mp h with ⟨_,_,_,_,rfl,size,pos,el,rfl⟩ | ⟨_,_,rfl,el,rfl⟩
      · exact .array app size pos (ih el)
      · exact .arrayPrefix app (ih el)
    by_cases r : name = "range" ∧ args ≠ []
    · obtain ⟨rfl,full⟩ := r
      obtain ⟨_,rep,rfl⟩ := (range app full).mp h
      exact .range app rep
    · have reg : Regular name args := ⟨a,fun eq => Classical.byContradiction fun ne => r ⟨eq,ne⟩⟩
      obtain ⟨_,read,rfl⟩ := (named app reg).mp h
      exact .named app reg (((each_iff _).mp read).imp fun _ _ _ ok => ih ok)

theorem parse_complete (h : Form s t) (bound : s.length < fuel) : TypeExpr.parse fuel s = .ok t := by
  induction fuel generalizing s t with
  | zero => omega
  | succ fuel ih =>
    cases h with
    | @array _ el _ _ _ app size pos child =>
      have small : el.length < s.length := app.smaller (by simp)
      exact (array app).mpr (.inl ⟨_,_,_,_,rfl,size,pos,ih child (by omega),rfl⟩)
    | @arrayPrefix _ el _ app child =>
      have small : el.length < s.length := app.smaller (by simp)
      exact (array app).mpr (.inr ⟨_,_,rfl,ih child (by omega),rfl⟩)
    | range app rep =>
      exact (range app (nonempty rep)).mpr ⟨_,rep,rfl⟩
    | named app kind children =>
      refine (named app kind).mpr ⟨_,(each_iff _).mpr ?_,rfl⟩
      exact children.imp fun x mem _ child => ih child (by have := app.smaller mem; omega)

theorem read_iff : TypeExpr.read s = .ok t ↔ Form s t := ⟨parse_sound,fun form => parse_complete form (Nat.lt_succ_self _)⟩

theorem Form.unique (a : Form spelling t) (b : Form spelling u) : t = u :=
  Except.ok.inj ((read_iff.mpr a).symm.trans (read_iff.mpr b))

end ViveProofs.CoreSyntax.Types
