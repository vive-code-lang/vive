-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Parameters

/-! Parameter groups form a comma-delimited sequence. At a configured
    terminal the sequence may be empty, including after a final comma. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor Parse peek accept)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Parameter HeaderPart parameterGroup parameters)
open scoped Vive.Surface.Pass.Recursion

inductive Groups (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) : Cursor → List Parameter → Cursor → Prop
  | empty (done : (token s).text ∈ stop) : Groups stop part defaults s [] s
  | last (more : (token s).text ∉ stop) (fields : Group stop part defaults s xs t)
      (end_ : (token t).text ≠ ",") : Groups stop part defaults s xs t
  | next (more : (token s).text ∉ stop) (fields : Group stop part defaults s xs u)
      (comma : (token u).text = ",") (tail : Groups stop part defaults (advance u) ys t) :
      Groups stop part defaults s (xs ++ ys) t

private def step (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) (xs : Array Parameter) :
    Parse (ForInStep (Array Parameter)) := do
  if !stop.contains (← peek).text then
    let ys := xs ++ (← parameterGroup stop part defaults).toArray
    unless ← accept "," do return .done ys
    return .yield ys
  return .done xs

private theorem next : Reads (step stop part defaults prev) s (.yield ys) t ↔
    (token s).text ∉ stop ∧ ∃ xs u, Group stop part defaults s xs u ∧ (token u).text = "," ∧
      prev ++ xs.toArray = ys ∧ advance u = t := by
  simp [step,accept_bind,reads_ite,group_iff,and_assoc,exists_and_left]

private theorem done : Reads (step stop part defaults prev) s (.done ys) t ↔
    ((token s).text ∉ stop ∧ ∃ xs, Group stop part defaults s xs t ∧ (token t).text ≠ "," ∧ prev ++ xs.toArray = ys)
      ∨ ((token s).text ∈ stop ∧ prev = ys ∧ s = t) := by
  simp [step,accept_bind,reads_ite,group_iff,and_assoc,exists_and_left]
  constructor
  · rintro (stop | ⟨yes,_,_,group,no,e,rfl⟩)
    · exact .inr stop
    · exact .inl ⟨yes,_,group,no,e⟩
  · rintro (⟨yes,_,group,no,e⟩ | stop)
    · exact .inr ⟨yes,_,_,group,no,e,rfl⟩
    · exact .inl stop

private theorem gathered (h : Steps (fun a => Reads (step stop part defaults a)) prev s out t) :
    ∃ xs, Groups stop part defaults s xs t ∧ prev.toList ++ xs = out.toList := by
  induction h with
  | done end_ =>
    rcases done.mp end_ with ⟨go,_,fields,no,rfl⟩ | ⟨stop,rfl,rfl⟩
    · exact ⟨_,.last go fields no,by simp⟩
    · exact ⟨[],.empty stop,by simp⟩
  | more h _ ih =>
    obtain ⟨go,_,_,fields,comma,rfl,rfl⟩ := next.mp h
    obtain ⟨_,tail,vals⟩ := ih
    exact ⟨_,.next go fields comma tail,by simpa using vals⟩

private theorem Groups.steps (h : Groups stop part defaults s xs t) (prev : Array Parameter) :
    Steps (fun a => Reads (step stop part defaults a)) prev s (prev ++ xs.toArray) t := by
  induction h generalizing prev with
  | empty stop => exact .done (done.mpr (.inr ⟨stop,by simp,rfl⟩))
  | last yes fields no => exact .done (done.mpr (.inl ⟨yes,_,fields,no,rfl⟩))
  | @next _ xs u _ _ go fields comma _ ih =>
    have rest := ih (prev ++ xs.toArray)
    have more := (Headers.next (prev := prev)).mpr ⟨go,_,u,fields,comma,rfl,rfl⟩
    apply Steps.more more
    simpa using rest

theorem parameters_iff : Reads (parameters stop part defaults) s xs t ↔ Groups stop part defaults s xs t := by
  change Reads (forIn Lean.Loop.mk #[] (fun _ => step stop part defaults) >>= fun a => pure a.toList) s xs t ↔ _
  simp [forIn_iff]
  constructor
  · rintro ⟨_,walk,rfl⟩
    obtain ⟨_,groups,e⟩ := gathered walk
    simp at e
    rwa [←e]
  · intro h
    exact ⟨_,h.steps #[],by simp⟩

theorem Groups.span (h : Groups stop part defaults s ps t) : Span s t := by
  induction h with
  | empty => exact .refl
  | last _ g => exact g.span
  | next _ g _ _ ih => exact (g.span.trans .advance).trans ih

def permitted : HeaderPart → String → Prop
  | .inputs,m => m ∈ ["","out","edit","take","val"]
  | _,m => m = ""

theorem mode.allowed (h : mode part s m t) : permitted part m := by
  cases part with
  | places | roles | results | suffix => exact h.1
  | inputs =>
    simp only [mode] at h
    split at h
    · simp [permitted,h.1]
    · rcases h with ⟨active,rfl,_⟩ | ⟨_,rfl,_⟩
      · simp [permitted,active.2]
      · simp [permitted]

theorem Names.valid (h : Names stop s names t) : ∀ n ∈ names, Grammar.Lexical.Name n true := by
  have tail {u t xs} (h : Declarations.Series (further stop) Symbol u xs t) :
      ∀ n ∈ xs, Grammar.Lexical.Name n true := by
    induction h with
    | stop => simp
    | next _ field _ ih => exact List.forall_mem_cons.mpr ⟨field.2.1,ih⟩
  cases h with | group name others => exact List.forall_mem_cons.mpr ⟨name.2.1,tail others⟩

private theorem permitting (h : permitted part m) :
    permitted part (Vive.Surface.Frame.Logical.inputMode part defaults m ty name) := by
  cases part <;> simp [Vive.Surface.Frame.Logical.inputMode,permitted] at * <;> grind

theorem Group.valid (h : Group stop part defaults s ps t) :
    ∀ x ∈ ps, Grammar.Lexical.Name x.name true ∧ permitted part x.mode := by
  rcases h with ⟨⟨rfl,_⟩,_,⟨_,_,name,_,_,rfl⟩,rfl⟩ | ⟨_,h⟩
  · exact List.forall_mem_singleton.mpr ⟨name.2.1,by simp [permitted]⟩
  obtain ⟨_,_,m,⟨_,group⟩ | ⟨_,group⟩⟩ := h
  · obtain ⟨_,⟨_,_,_,_,n,_,_,_,_,rfl⟩,rfl⟩ := group
    exact List.forall_mem_singleton.mpr ⟨n.valid,permitting m.allowed⟩
  · obtain ⟨_,_,ns,_,_,xs,_,types,defaults⟩ := group
    have valid : ∀ x ∈ xs, Grammar.Lexical.Name x.name true ∧ permitted part x.mode := by
      intro x mem
      refine ⟨ns.valid _ (types.names ▸ List.mem_map.mpr ⟨x,mem,rfl⟩),?_⟩
      rw [(types.fields x mem).1]
      exact permitting m.allowed
    rcases defaults with ⟨_,rfl,_⟩ | ⟨_,_,_,_,rfl⟩
    · exact valid
    · intro x mem
      obtain ⟨y,inGroup,rfl⟩ := List.mem_map.mp mem
      exact valid y inGroup

theorem Groups.valid (h : Groups stop part defaults s ps t) :
    ∀ x ∈ ps, Grammar.Lexical.Name x.name true ∧ permitted part x.mode := by
  induction h with
  | empty => simp
  | last _ group => exact group.valid
  | next _ group _ _ ih => exact List.forall_mem_append.mpr ⟨group.valid,ih⟩

end ViveProofs.Parser.Headers
