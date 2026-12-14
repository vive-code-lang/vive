-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.PolicyInputs
import ViveProofs.CoreSyntax.Call.Invocation
import ViveProofs.CoreSyntax.Body.Calls

/-! Scalar call lowering stages one place per input while keeping
    its location and policy. The proof follows both the shared-edge
    rewrite and the loops that insert copies and writebacks. -/
namespace ViveProofs.CoreSyntax.Call.Forwarding
open Vive.Core (Proc Line Result)
open Vive.Core.Syntax (appendCall)

private def token (w : String) := !["->","else","?"].contains w

theorem argument_iff : token w ↔ Argument w := by
  simp [token,Argument,List.contains_eq_mem,not_or]
  constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨z,y,x⟩

private theorem span (args : List String) :
    args.span (fun arg => arg != "?" && arg != "else" && arg != "->") =
      (before args, args.dropWhile token) := by
  have eq : (fun arg => arg != "?" && arg != "else" && arg != "->") = token := by
    funext s
    apply Bool.eq_iff_iff.mpr
    simp [argument_iff,Argument,and_assoc]
  rw [eq,span_eq]
  rfl

theorem take : ∀ w ∈ before args, Argument w := by
  have h := cut_iff.mp (span_eq token args)
  exact fun w m => argument_iff.mp (h.items w m)

theorem before_more (h : "->" ∈ xs) (ys : List String) : before (xs ++ ys) = before xs := by
  change (xs ++ ys).takeWhile token = xs.takeWhile token
  induction xs with
  | nil => simp at h
  | cons w ws ih =>
    cases match_ : token w
    · simp [match_]
    · have rest : "->" ∈ ws := (List.mem_cons.mp h).resolve_left (Ne.symm (argument_iff.mp match_).2.2)
      simp [match_,ih rest]

private theorem until_ (items : ∀ w ∈ front, Argument w) (stop : before last = []) :
    before (front ++ last) = front := by
  change (front ++ last).takeWhile token = _
  rw [List.takeWhile_append_of_pos (fun _ m => argument_iff.mpr (items _ m)),show last.takeWhile token = [] from stop,List.append_nil]

private theorem at_edge {args : List String} : before (args.dropWhile token) = [] := by
  have h := cut_iff.mp (span_eq token args)
  change (args.dropWhile token).takeWhile token = []
  cases eq : args.dropWhile token with
  | nil => rfl
  | cons w ws => simp [h.stop w ws eq]

theorem Groups.actuals (gs : Groups args xs) (items : ∀ w ∈ args, Argument w) :
    ∀ w ∈ xs.map (actual name pc), Argument w := by
  have temp (a b : String) : Argument (actual name pc (a,some b)) := by
    have starts_ : (actual name pc (a,some b)).toList.head? = some 'r' := rfl
    have d (s : String) (different : s.toList.head? ≠ some 'r') : actual name pc (a,some b) ≠ s :=
      fun e => different (e ▸ starts_)
    exact ⟨d _ (by decide),d _ (by decide),d _ (by decide)⟩
  induction gs with
  | nil => simp
  | pass _ _ _ ih =>
    obtain ⟨f,tail⟩ := List.forall_mem_cons.mp items
    exact List.forall_mem_cons.mpr ⟨f,ih tail⟩
  | copy _ _ _ ih =>
    have rest := (List.forall_mem_cons.mp (List.forall_mem_cons.mp (List.forall_mem_cons.mp items).2).2).2
    exact List.forall_mem_cons.mpr ⟨temp _ _,ih rest⟩

private def shared (line : Line) (callee : String) (args : List String) :=
  match args.dropWhile (· != "->") with
  | ["->", target] =>
    let args := args ++ [target]
    ({line with content := "call" :: callee :: args}, args)
  | _ => (line,args)

private theorem normal (shape : (line : Line).content = .text ("call" :: callee :: args))
    (split_ : shared line callee args = (target,ws)) :
    target.location = line.location ∧ target.effectLimit = line.effectLimit ∧
      target.content = .text ("call" :: callee :: ws) ∧ before ws = before args := by
  unfold shared at split_
  split at split_
  · rename_i t eq
    have mem : "->" ∈ args := by
      rw [←List.takeWhile_append_dropWhile (p := (· != "->")) (l := args),eq]
      simp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj split_
    exact ⟨rfl,rfl,rfl,before_more mem _⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj split_
    exact ⟨rfl,rfl,shape,rfl⟩

def Delivered (line : Line) (callee : String) (words : List String) :=
  (∃ printed, line.content = .text ("call" :: callee :: printed) ∧ before printed = words) ∨
    ∃ edge, line.content = .invoke ⟨callee,Vive.Source.Call.parse words,edge⟩

theorem Delivered.target (h : Delivered line name words) : ∃ args, line.words = "call" :: name :: args := by
  rcases h with ⟨args,shape,_⟩ | ⟨_,shape⟩
  all_goals rw [Line.words,shape]; exact ⟨_,rfl⟩

theorem Delivered.read (h : Delivered line name words) (read : line.content.call? = .ok (some c)) :
    c.target = name ∧ c.binding = Vive.Source.Call.parse words := by
  rcases h with ⟨args,shape,input⟩ | ⟨edge,shape⟩
  · rw [shape] at read
    obtain ⟨vals,e,keep,bind⟩ := call_iff.mp read
    obtain ⟨target,eq⟩ := List.cons.inj (List.cons.inj e).2
    have stop : before c.edge.words = [] := by cases c.edge <;> rfl
    rw [eq,until_ keep stop] at input
    exact ⟨target.symm,input ▸ (Call.parse_iff.mpr bind).symm⟩
  · rw [shape] at read
    cases read; exact ⟨rfl,rfl⟩

def Staged (pc : Nat) (line : Line) (callee : String) (gs : List Input) (out : Line) :=
  out.location = line.location ∧ out.effectLimit = line.effectLimit ∧
    Delivered out callee (gs.map (actual callee pc))

def Placement (start : Nat) (code : Array Line) (row : Line) := ∃ i, start ≤ i ∧ code[i]? = some row

theorem Placement.mem (h : Placement start code row) : row ∈ code := by
  obtain ⟨_,_,hit⟩ := h
  obtain ⟨ok,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  rw [←eq]
  exact Array.getElem_mem ..

theorem Placement.pushed {code : Array Line} (bound : start ≤ code.size) (row : Line) :
    Placement start (code.push row) row := ⟨code.size,bound,by simp⟩

theorem kept {i : Nat} {old new : Array Line} (hit : old[i]? = some x) (prev : old.toList <+: new.toList) :
    new[i]? = some x := by
  obtain ⟨tail,eq⟩ := prev
  have before_ : old.toList[i]? = some x := by simpa using hit
  have after_ : new.toList[i]? = some x := by rw [←eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp before_).1,before_]
  simpa using after_

theorem Placement.grow {later : Array Line} (h : Placement start code row) (prefix_ : code.toList <+: later.toList) :
    Placement start later row := by
  obtain ⟨i,lo,ok⟩ := h
  exact ⟨i,lo,kept ok prefix_⟩

def Emitted (pc : Nat) (line : Line) (callee : String) (args : List String) (out : Array Line) :=
  ∃ gs, Groups args gs ∧ ∃ l, Placement pc out l ∧ Staged pc line callee gs l

private abbrev State := MProd (Array String) (MProd Proc (Array (String × String)))

private theorem accumulated {step : Input → State → Result (ForInStep State)} {xs : List Input}
    (ok : forIn xs first step = .ok last)
    (one_ : ∀ x s t, step x s = .ok t → ∃ next, t = .yield next ∧ next.1 = s.1.push (actual name pc x) ∧
      s.2.1.body.size ≤ next.2.1.body.size) :
    last.1.toList = first.1.toList ++ xs.map (actual name pc) ∧ first.2.1.body.size ≤ last.2.1.body.size := by
  induction xs generalizing first with
  | nil => rw [List.forIn_nil] at ok; cases ok; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨tr,h,run⟩ := Result.bind_ok ok
    obtain ⟨next,rfl,eq,lo⟩ := one_ _ _ _ h
    obtain ⟨words,size⟩ := ih run
    exact ⟨by rw [words,eq]; simp,Nat.le_trans lo size⟩

private theorem Emitted.push (h : Emitted pc line callee args out) (x : Line) : Emitted pc line callee args (out.push x) := by
  obtain ⟨gs,g,row,mem,ok⟩ := h
  exact ⟨gs,g,row,mem.grow (by simp),ok⟩

private def failure (ws : List String) := (match ws with
  | ["->", yes, no] => (["else", no], some yes)
  | _ => (ws,none)).1

private theorem boundary {xs : List String} : before (failure (xs.dropWhile token)) = [] := by
  unfold failure
  split
  · rfl
  · exact at_edge

private theorem stage (ok : Vive.Core.Syntax.stageResults p row callee args edge emit = .ok q)
    (issued : ∀ gs suffix out, Groups args gs → (suffix = edge ∨ suffix = failure edge) →
      emit (gs.map (actual callee p.body.size)) suffix = .ok out → Staged p.body.size line callee gs out) :
    Emitted p.body.size line callee args q.body := by
  unfold Vive.Core.Syntax.stageResults at ok
  simp only [pure_bind] at ok
  obtain ⟨gs,result,ok⟩ := Result.bind_ok ok
  have gs_ := groups_iff.mp result
  obtain ⟨state,collect,ok⟩ := Result.bind_ok ok
  have mapped : state.1.toList = gs.map (actual callee p.body.size) ∧ p.body.size ≤ state.2.1.body.size := by
    apply accumulated collect
    intro x s t h
    obtain ⟨src,dst⟩ := x
    cases dst with
    | none =>
      cases h
      exact ⟨_,rfl,rfl,by simp⟩
    | some dst =>
      dsimp only at h
      split at h
      · cases h
      · cases h
        exact ⟨_,rfl,rfl,by simp⟩
  have produced (tail : List String) (out : Line) (suffix : tail = edge ∨ tail = failure edge)
      (make : emit state.1.toList tail = .ok out) : Emitted p.body.size line callee args (state.2.1.body.push out) := by
    rw [mapped.1] at make
    exact ⟨gs,gs_,_,.pushed mapped.2 _,issued gs _ _ gs_ suffix make⟩
  split at ok
  · obtain ⟨l,build,ok⟩ := Result.bind_ok ok
    cases ok; exact produced _ l (.inl rfl) build
  · obtain ⟨l,build,ok⟩ := Result.bind_ok ok
    obtain ⟨out,writes,ok⟩ := Result.bind_ok ok
    have final_ : Emitted p.body.size line callee args out := by
      rw [←Array.forIn_toList] at writes
      apply Body.forIn_keeps (inv := Emitted p.body.size line callee args) _ _ writes
      · exact produced _ l (.inr rfl) build
      · intro x s e tr h
        cases h; exact e.push _
    split at ok <;> cases ok
    all_goals first | exact final_ | exact final_.push _

theorem append (shape : (line : Line).content = .text ("call" :: callee :: args)) (ok : appendCall p line callee args = .ok q) :
    Emitted p.body.size line callee (before args) q.body := by
  unfold appendCall at ok
  split at ok
  rename_i row ws split_
  obtain ⟨loc,limit,printed,source⟩ := normal shape split_
  simp only [pure_bind] at ok
  split at ok
  case isFalse no =>
    cases ok
    have none_ : "=>" ∉ before ws := fun m => no (by
      have eq := (cut_iff.mp (span_eq token ws)).source
      rw [List.contains_eq_mem,decide_eq_true_eq,eq]
      exact List.mem_append_left _ m)
    refine ⟨_,source ▸ plain none_,row,.pushed (Nat.le_refl _) _,loc,limit,.inl ⟨ws,printed,?_⟩⟩
    simp [List.map_map,Function.comp_def,bare,actual,source]
  rw [span] at ok
  rw [←source]
  apply stage ok
  intro gs suffix out got ends make
  cases make
  refine ⟨loc,limit,.inl ⟨_,rfl,until_ (got.actuals take) ?_⟩⟩
  rcases ends with rfl | rfl
  · exact at_edge
  · exact boundary

private theorem sent (run : Vive.Core.Syntax.emitInvocation line callee args suffix = .ok out) :
    out.location = line.location ∧ out.effectLimit = line.effectLimit ∧ Delivered out callee args := by
  unfold Vive.Core.Syntax.emitInvocation at run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  cases run
  exact ⟨rfl,rfl,.inr ⟨_,rfl⟩⟩

theorem appendSupplied (ok : Vive.Core.Syntax.appendSupplied p line c = .ok q) :
    Emitted p.body.size line c.target c.inputs q.body := by
  unfold Vive.Core.Syntax.appendSupplied at ok
  dsimp only at ok
  split at ok
  · exact stage ok (fun _ _ _ _ _ emit => sent emit)
  · rename_i no
    have none_ : "=>" ∉ c.inputs := by
      unfold Vive.Source.SuppliedCall.inputs Vive.Source.Call.given
      split <;> simpa using no
    obtain ⟨l,put,ok⟩ := Result.bind_ok ok
    cases ok
    refine ⟨_,plain none_,l,.pushed (Nat.le_refl _) l,?_⟩
    simpa [Staged,List.map_map,Function.comp_def,bare,actual] using sent put

end ViveProofs.CoreSyntax.Call.Forwarding
