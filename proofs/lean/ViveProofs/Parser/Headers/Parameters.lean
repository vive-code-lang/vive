-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Selection
import ViveProofs.Parser.Declarations.Domain

namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor Token)
open Vive.Surface.Frame (PlaceTypes PlaceBinding)
open Vive.Surface.Frame.Logical (Parameter HeaderPart inputMode openingTarget openingBefore? openedParameter
  borrowedParameter parameterGroup ordinaryGroup capturedGroup receiverTypes namesGroup opensInput startsSelector readDefault)
open Grammar.Lexical (Name)

def Target (s : Cursor) (target : String × List String) (t : Cursor) :=
  ((token s).text = ".." ∧ ∃ n, Symbol (advance s) n t ∧ (n,[]) = target) ∨
  ((token s).text ≠ ".." ∧ ∃ n u, Symbol s n u ∧ (token u).text = "(" ∧
    ∃ fs v, OpeningFields (advance u) fs v ∧ (token v).text = ")" ∧ (n,fs) = target ∧ advance v = t)

theorem target_iff : Reads openingTarget s target t ↔ Target s target t := by
  simp [openingTarget,Target,accept_bind,symbol_iff,openingFields_iff,and_assoc,exists_and_left]
  simp only [or_comm,and_comm,and_left_comm]

theorem Target.valid (h : Target s target t) : Name target.1 true := by
  rcases h with ⟨_,_,n,rfl⟩ | ⟨_,_,_,n,_,_,_,_,_,rfl,_⟩ <;> exact n.2.1

theorem Target.span (h : Target s target t) : Span s t := by
  rcases h with ⟨_,_,n,_⟩ | ⟨_,_,_,n,_,_,_,fields,_,_,rfl⟩
  · exact Span.advance.trans n.span
  · exact n.span.trans (Span.advance.trans (fields.span.trans Span.advance))

private theorem openingBefore_eq (sep : Option String) (s : Cursor) :
    openingBefore? sep s =
      if (token s).text = ".." ∨ (token s 1).text = "(" then
        match openingTarget s with
        | .ok (name, fields) t =>
          if sep.all (fun required => t.tokens[t.pos]?.any (·.text == required)) then
            .ok (some ((token s).toSite.token name, [⟨(token s).toSite.token name,name,.fields fields,[]⟩])) t
          else .ok none s
        | .error .. => .ok none s
      else .ok none s := by
  unfold openingBefore?
  simp only [bind,EStateM.bind,peek_eq,peekAt_eq]
  by_cases h : (token s).text = ".." <;> by_cases h' : (token s 1).text = "(" <;> simp [h,h'] <;> try rfl
  all_goals simp only [pure,EStateM.pure,get,getThe,MonadStateOf.get,EStateM.get,set,EStateM.bind]
  all_goals cases hit : openingTarget s with
    | error _ _ => rfl
    | ok args q => cases args; simp only; split <;> rfl

theorem openingBefore_iff : Reads (openingBefore? sep) s (some out) t ↔
    ((token s).text = ".." ∨ (token s 1).text = "(") ∧
    ∃ target, Target s target t ∧ sep.all (fun required => t.tokens[t.pos]?.any (·.text == required)) ∧
      ((token s).toSite.token target.1, [⟨(token s).toSite.token target.1,target.1,.fields target.2,[]⟩]) = out := by
  simp only [← target_iff,Reads,openingBefore_eq]
  by_cases h : (token s).text = ".." ∨ (token s 1).text = "("
  · simp only [h,if_true,true_and]
    cases hit : openingTarget s with
    | error _ _ => simp
    | ok pair q =>
      cases pair
      by_cases eq : q = t
      · subst q; by_cases ok : sep.all (fun required => t.tokens[t.pos]?.any (·.text == required)) <;> simp [ok]
      · by_cases ok : sep.all (fun required => q.tokens[q.pos]?.any (·.text == required)) <;> simp [eq,ok]
  · simp [h]

theorem openingBefore_absent (h : Reads (openingBefore? sep) s none t) : t = s := by
  rw [Reads,openingBefore_eq] at h
  split at h
  · split at h
    · split at h <;> cases h; rfl
    · cases h; rfl
  · cases h; rfl

def Opening (s : Cursor) (n : String) (binding : PlaceBinding) (t : Cursor) :=
  let all := if (token s).text = ".." then true else false
  ∃ u, Symbol (if all then advance s else s) n u ∧
    Selection ((token s).toSite.token n) all none u binding t ∧ (token t).text ≠ "?"

theorem Opening.span (g : Opening s n binding t) : Span s t := by
  obtain ⟨_,root,tail,_⟩ := g
  split at root
  · exact Span.advance.trans (root.span.trans tail.span)
  · exact root.span.trans tail.span

theorem Opening.valid (g : Opening s n binding t) : Name n true :=
  let ⟨_,root,_⟩ := g; root.2.1

def Opened (stop : List String) (part : HeaderPart) (m : String) (defaults : PlaceTypes) (s : Cursor) (p : Parameter) (t : Cursor) :=
  ∃ n binding v, Opening s n binding v ∧ ∃ ann, Annotation stop v ann t ∧
    ∃ ty, lookup part {defaults with defaultType := none} ann n = some ty ∧
      ⟨[],n,ty,inputMode part {defaults with defaultType := none} m ann n,some binding,none,false⟩ = p

theorem opened_iff : Reads (openedParameter stop part m defaults) s p t ↔ Opened stop part m defaults s p t := by
  by_cases all : (token s).text = ".." <;>
    simp [openedParameter,Opened,Opening,reads_ite,accept_bind,all,symbol_iff,selection_iff,
      parameter_iff,annotation_iff,and_assoc,exists_and_left]
  all_goals
    constructor
    · rintro ⟨n,u,root,b,v,sel,live,ann,w,read,_,⟨ty,known,rfl,rfl⟩,eq⟩
      exact ⟨n,b,v,⟨u,root,sel,live⟩,ann,read,ty,known,eq⟩
    · rintro ⟨n,b,v,⟨u,root,sel,live⟩,ann,read,ty,known,eq⟩
      exact ⟨n,u,root,b,v,sel,live,ann,t,read,_,⟨ty,known,rfl,rfl⟩,eq⟩

theorem Opened.root (h : Opened stop part m defaults s p t) :
    ∃ b, p.opening? = some b ∧ b.target.text = p.name := by
  obtain ⟨n,b,_,⟨_,_,sel,_⟩,_,_,_,_,rfl⟩ := h
  exact ⟨b,rfl,congrArg Token.text sel.target⟩

def Defaulted (part : HeaderPart) (xs : List Parameter) (s : Cursor) (ys : List Parameter) (t : Cursor) :=
  let written := (part = .inputs ∨ (part matches .suffix _)) ∧ (token s).text = "="
  (¬written ∧ xs = ys ∧ s = t) ∨
    (written ∧ ∃ v, Declarations.DeclaredInteger (advance s) v t ∧
      (∀ p ∈ xs, p.acceptsDefault) ∧ (xs.map fun p => {p with defaultValue? := some v}) = ys)

theorem default_iff : Reads (readDefault part xs) s ys t ↔ Defaulted part xs s ys t := by
  by_cases mark : (token s).text = "=" <;> cases part <;>
    simp [readDefault,Vive.Surface.Frame.Logical.integerDefault?,Defaulted,accept_bind,
      Declarations.declared_iff,reads_ite,mark,and_assoc,exists_and_left]
  all_goals simp [exists_eq_left,exists_eq_right,and_left_comm,and_comm,and_assoc]
  all_goals
    constructor
    · rintro ⟨_,u,⟨v,rfl,read⟩,last⟩
      simp [reads_ite] at last
      obtain ⟨valid,eq,rfl⟩ := last
      exact ⟨v,read,eq,valid⟩
    · rintro ⟨v,read,eq,valid⟩
      refine ⟨_,t,⟨v,rfl,read⟩,?_⟩
      simpa [reads_ite,eq] using valid

theorem Defaulted.span (h : Defaulted part xs s ys t) : Span s t := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,v,_,_⟩
  · exact .refl
  · exact Span.advance.trans v.span

def NamedGroup (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) (m : String) (u : Cursor)
    (ps : List Parameter) (t : Cursor) :=
  let ends := if part matches .inputs then "=" :: stop else stop
  ∃ names v, Slots ends part m u names v ∧ ∃ ty w xs, Annotation ends v ty w ∧
    Typed part (receiverTypes part defaults names) ty names xs ∧ Defaulted part xs w ps t

theorem namedGroup_iff : Reads (namesGroup stop part defaults m) u ps t ↔ NamedGroup stop part defaults m u ps t := by
  unfold namesGroup NamedGroup
  simp only [reads_bind]
  constructor
  · rintro ⟨ns,v,names,ty,w,ann,xs,next,typed,last⟩
    obtain ⟨known,rfl⟩ := typed_iff.mp typed
    exact ⟨ns,v,(namesWith_iff namedSlot_iff).mp names,ty,w,xs,annotation_iff.mp ann,known,default_iff.mp last⟩
  · rintro ⟨ns,v,names,ty,w,xs,ann,typed,last⟩
    exact ⟨ns,v,(namesWith_iff namedSlot_iff).mpr names,ty,w,annotation_iff.mpr ann,xs,w,typed_iff.mpr ⟨typed,rfl⟩,default_iff.mpr last⟩

/-- A reader borrows one named type, retaining the role's field
    selection without its edit permission or an ambient type. -/
def Borrowed (d : PlaceTypes) (s : Cursor) (p : Parameter) (t : Cursor) :=
  (token s).text = "&" ∧ ∃ n, Symbol (advance s) n t ∧ ∃ ty, d.named? n = some ty ∧
    {name := n, ty := "ref<" ++ ty ++ ">", opening? := d.inputOpenings[n]?} = p

theorem borrowed_iff : Reads (borrowedParameter d) s p t ↔ Borrowed d s p t := by
  simp [borrowedParameter,Borrowed,symbol_iff,and_assoc,exists_and_left]
  intro _
  constructor
  · rintro ⟨n,u,name,read⟩
    cases e:d.named? n with
    | none => simp [e] at read
    | some ty =>
      simp [e] at read
      obtain ⟨rfl,rfl⟩ := read
      exact ⟨n,name,ty,e,rfl⟩
  · rintro ⟨n,name,ty,known,rfl⟩
    exact ⟨n,t,name,by simp [known]⟩

theorem Borrowed.role (h : Borrowed d s p t) :
    ∃ ty, d.named? p.name = some ty ∧ p.ty = "ref<" ++ ty ++ ">" ∧
      p.mode = "" ∧ p.opening? = d.inputOpenings[p.name]? := by
  obtain ⟨_,_,_,ty,known,rfl⟩ := h
  exact ⟨ty,known,rfl,rfl,rfl⟩

def OrdinaryGroup (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  let loan := part = .inputs ∧ (token s).text = "&"
  (loan ∧ ∃ p, Borrowed defaults s p t ∧ [p] = ps) ∨ (¬loan ∧ ∃ m u, mode part s m u ∧
    let marked := (part = .inputs ∨ part = .roles) ∧ ((token u).text = ".." ∨ (token u 1).text ∈ ["(", "[", "."])
    (marked ∧ ∃ p, Opened stop part m defaults u p t ∧ [p] = ps) ∨
    (¬marked ∧ NamedGroup stop part defaults m u ps t))

theorem ordinaryGroup_iff : Reads (ordinaryGroup stop part defaults) s ps t ↔ OrdinaryGroup stop part defaults s ps t := by
  unfold ordinaryGroup
  cases part <;> simp [OrdinaryGroup,borrowed_iff,opensInput,startsSelector,mode_iff,opened_iff,namedGroup_iff,reads_ite,and_assoc,exists_and_left]

def Captured (scope : Vive.Surface.Frame.InputScope) (params : List String) (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  ∃ inputs, scope.at? (token (advance s)) = some (.ok inputs) ∧ Vive.Surface.Frame.Logical.bindInputs params inputs.val = ps ∧ advance (advance s) = t

theorem captured_iff : Reads (capturedGroup scope params) s ps t ↔ Captured scope params s ps t := by
  unfold capturedGroup Captured
  simp [and_assoc,exists_and_left]
  cases eq : scope.at? (token (advance s)) with
  | none => simp [eq]
  | some r =>
    cases r with
    | error why => simp [eq]
    | ok inputs =>
      obtain ⟨xs,h⟩ := inputs
      simp [eq]
      constructor
      · intro yes; exact ⟨xs,⟨List.all_eq_true.mp h,rfl⟩,yes⟩
      · rintro ⟨_,⟨_,rfl⟩,yes⟩; exact yes

def Group (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  let captured := part = .inputs ∧ (token s).text = "<captured>"
  (captured ∧ Captured defaults.groups defaults.parameters s ps t) ∨ (¬captured ∧ OrdinaryGroup stop part defaults s ps t)

theorem group_iff : Reads (parameterGroup stop part defaults) s ps t ↔ Group stop part defaults s ps t := by
  unfold parameterGroup
  cases part <;> simp [Group,captured_iff,ordinaryGroup_iff,reads_ite,and_assoc,exists_and_left]

theorem Group.span (h : Group stop part defaults s ps t) : Span s t := by
  rcases h with ⟨_,_,_,_,rfl⟩ | ⟨_,h⟩
  · exact Span.advance.trans Span.advance
  rcases h with ⟨_,_,⟨_,_,name,_⟩,_⟩ | ⟨_,h⟩
  · exact Span.advance.trans name.span
  obtain ⟨_,_,m,⟨_,group⟩ | ⟨_,group⟩⟩ := h
  · obtain ⟨_,⟨_,_,_,n,_,ty,_⟩,_⟩ := group
    exact m.span.trans (n.span.trans ty.span)
  · obtain ⟨_,_,ns,_,_,_,ty,_,d⟩ := group
    exact ((m.span.trans ns.span).trans ty.span).trans d.span

end ViveProofs.Parser.Headers
