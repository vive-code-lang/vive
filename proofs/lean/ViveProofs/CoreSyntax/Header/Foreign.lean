-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Physical
import ViveProofs.Text.Join

/-! VC-010. The trusted physical provider header names the ordinary
    call frame and its C symbol, vtable member or region fields. It
    identifies each mode, callback, effect and ABI clause. Target
    admission, ABI layout and provider behavior are subsequent obligations. -/

namespace ViveProofs.CoreSyntax.Header
open Vive.Source
open Vive.Core (ForeignMode NativeLeaf)

def providerMode : ForeignMode → List String
  | .localCall => ["nounwind"]
  | .threadSafe => ["threadsafe","nounwind"]
  | .noescape threadSafe ambient =>
    (if threadSafe then ["threadsafe"] else []) ++ ["nounwind","noescape"] ++ (if ambient then ["ambient"] else [])
  | .defaultFP threadSafe => (if threadSafe then ["threadsafe"] else []) ++ ["nounwind","noescape","default_fp"]
  | .savedFP threadSafe => (if threadSafe then ["threadsafe"] else []) ++ ["nounwind","noescape","saved_fp"]
  | .transport => ["transfer","nounwind"]

inductive ForeignHead (mode : ForeignMode) (name : String) (tail : List String) :
    List String → NativeLeaf → Prop where
  | external : ForeignHead mode name tail
      (["foreign","trusted"] ++ providerMode mode ++ ["proc",name,"c",symbol] ++ tail) (.external symbol)
  | indirect : ForeignHead mode name tail
      (["foreign","trusted"] ++ providerMode mode ++ ["proc",name,"vtable",member] ++ tail) (.indirect member)

/-- A bound prefix occupies one comma-separated physical word. -/
def callbackWords : Option (String × List String) → List String
  | none => []
  | some (via,names) => ["via",via] ++ if names = [] then [] else ["bind",String.intercalate "," names]

def Separated (cb : Option (String × List String)) :=
  ∀ c, cb = some c → ∀ name ∈ c.2, ',' ∉ name.toList

def effectWords : Option (Bool × String) → List String
  | none => []
  | some (false,spec) => ["effect",spec]
  | some (true,spec) => ["nowait",spec]

def abiWords : Option String → List String
  | none => []
  | some spec => ["abi",spec]

def annotations (cb : Option (String × List String)) (eff : Option (Bool × String)) (abi : Option String) :=
  callbackWords cb ++ (effectWords eff ++ abiWords abi)

/-- Grammar of a raw, unexpanded provider declaration. -/
inductive Foreign (words : List String) : ForeignBinding → Prop where
  | provider (head : ForeignHead mode name (annotations callback effect abi ++ body) words target)
      (split : Separated callback) (frame : Frame body sig) : Foreign words ⟨⟨name,sig,false⟩, target, mode, callback, effect, abi⟩
  | region (head : words = ["foreign","trusted","nounwind","noescape","proc",name,"region",address,extent] ++ callbackWords cb ++ body)
      (clean : Separated cb) (frame : Frame body sig) : Foreign words ⟨⟨name,sig,false⟩,.region (.ofFields address extent),.noescape,cb,none,none⟩

open ForeignBinding (readMode readTarget readCallback readEffect readABI)

private theorem prefix_mode (h : readMode d = .ok (mode,ws)) :
    d.words = ["foreign","trusted"] ++ providerMode mode ++ ws := by
  unfold readMode at h
  split at h
  · rename_i tail hp
    unfold ForeignBinding.readScope at h
    split at h <;> cases h <;> simpa [providerMode] using hp
  · rename_i tail hp
    unfold ForeignBinding.readScope at h
    split at h <;> cases h <;> simpa [providerMode] using hp
  · cases h; assumption
  · cases h

private theorem ForeignHead.of_parse (h : readMode d = .ok (mode,"proc" :: name :: kind :: sym :: tail))
    (target_ : readTarget d.header kind sym = .ok target) : ForeignHead mode name tail d.words target := by
  rw [prefix_mode h]
  unfold readTarget at target_
  split at target_ <;> cases target_
  · simpa [List.append_assoc] using
      (ForeignHead.external (mode := mode) (name := name) (tail := tail) (symbol := sym))
  · simpa [List.append_assoc] using
      (ForeignHead.indirect (mode := mode) (name := name) (tail := tail) (member := sym))

private theorem ForeignHead.read (h : ForeignHead mode name tail d.words target) :
    ∃ kind symbol, readMode d = .ok (mode, "proc" :: name :: kind :: symbol :: tail) ∧
      readTarget d.header kind symbol = .ok target := by
  generalize src : d.words = words at h
  cases h with
  | @external symbol =>
    refine ⟨"c",symbol,?_,rfl⟩
    unfold readMode
    rw [src]
    cases mode <;> try rfl
    case savedFP t => cases t <;> rfl
    case defaultFP t => cases t <;> rfl
    case noescape t a => cases t <;> cases a <;> rfl
  | @indirect member =>
    refine ⟨"vtable",member,?_,rfl⟩
    unfold readMode
    rw [src]
    cases mode <;> try rfl
    case savedFP t => cases t <;> rfl
    case defaultFP t => cases t <;> rfl
    case noescape t a => cases t <;> cases a <;> rfl

private theorem callback_split (ws : List String) :
    callbackWords (readCallback ws).1 ++ (readCallback ws).2 = ws ∧ Separated (readCallback ws).1 := by
  unfold readCallback
  split
  · rename_i via names rest
    have parts := (Text.splitOn_iff names ',').mp rfl
    have whole : ",".intercalate (names.splitOn ",") = names := parts.join
    have some_ : names.splitOn "," ≠ [] := parts.nonempty
    refine ⟨by simp [callbackWords,some_,whole],?_⟩
    rintro c eq
    cases Option.some.inj eq
    exact parts.clean
  · simp [callbackWords,Separated]
  · simp [callbackWords,Separated]

private theorem effect_split (ws : List String) :
    effectWords (readEffect ws).1 ++ (readEffect ws).2 = ws := by
  unfold readEffect
  split <;> rfl

private theorem abi_split (ws : List String) :
    abiWords (readABI ws).1 ++ (readABI ws).2 = ws := by
  unfold readABI
  split <;> rfl

private theorem from_binding (raw : d.procedure = none) (read : Declaration.foreignBinding d = .ok b) :
    Foreign d.words b := by
  unfold Declaration.foreignBinding at read
  rw [bind_iff] at read
  obtain ⟨⟨mode,words⟩,mode_,rest⟩ := read
  dsimp only at rest
  split at rest
  · rename_i name kind symbol sig
    split at rest
    · rename_i tag
      split at rest <;> try contradiction
      simp only [pure_bind] at rest
      split at rest <;> try contradiction
      rename_i extent body
      have contract : mode = .noescape := beq_iff_eq.mp (by assumption)
      subst mode
      have kind_ : kind = "region" := beq_iff_eq.mp tag
      subst kind
      simp only [raw,Declaration.readSignature,bind_iff,pure,Except.pure,Except.ok.injEq] at rest
      obtain ⟨_,⟨frame,parsed,rfl⟩,rfl⟩ := rest
      refine Foreign.region ?_ (callback_split body).2 (body := (readCallback body).2) ?_
      · simpa [providerMode,List.append_assoc,(callback_split body).1] using prefix_mode mode_
      apply signature_iff.mp
      cases h : Signature.parse (readCallback body).2 <;> simp_all [Except.mapError]
    simp only [pure_bind] at rest
    rw [bind_iff] at rest
    obtain ⟨target,decoded,parsed⟩ := rest
    have head := ForeignHead.of_parse mode_ decoded
    rw [raw] at parsed
    simp only [Declaration.readSignature,bind_iff,pure,Except.pure,Except.ok.injEq] at parsed
    obtain ⟨_,⟨frame,read,rfl⟩,rfl⟩ := parsed
    have result : Signature.parse (readABI (readEffect (readCallback sig).2).2).2 = .ok frame := by
      cases e : Signature.parse (readABI (readEffect (readCallback sig).2).2).2 <;> simp_all [Except.mapError]
    apply Foreign.provider _ (callback_split sig).2 (signature_iff.mp result)
    simpa [annotations,List.append_assoc,abi_split,effect_split,(callback_split sig).1] using head
  · contradiction

private theorem callback_read (cb : Option (String × List String)) (eff : Option (Bool × String)) (abi : Option String)
    (clean : Separated cb) (frame : Frame body s) : readCallback (annotations cb eff abi ++ body) =
      (cb,effectWords eff ++ (abiWords abi ++ body)) := by
  simp only [annotations,List.append_assoc]
  cases cb with
  | some pair =>
    obtain ⟨name,names⟩ := pair
    by_cases empty : names = []
    · subst names
      cases eff with
      | none => cases abi <;> cases frame <;> rfl
      | some eff => obtain ⟨flag,spec⟩ := eff; cases flag <;> rfl
    · have eq : (",".intercalate names).splitOn "," = names :=
        (Text.splitOn_iff _ ',').mpr (Text.Delimited.separate empty (clean _ rfl))
      simp [callbackWords,empty,readCallback,eq]
  | none =>
    cases eff with
    | none => cases abi <;> cases frame <;> rfl
    | some eff => obtain ⟨flag,spec⟩ := eff; cases flag <;> rfl

private theorem effect_read (eff : Option (Bool × String)) (abi : Option String) (frame : Frame body s) :
    readEffect (effectWords eff ++ (abiWords abi ++ body)) = (eff,abiWords abi ++ body) := by
  cases eff with
  | none => cases abi <;> cases frame <;> rfl
  | some eff => obtain ⟨flag,spec⟩ := eff; cases flag <;> rfl

private theorem abi_read (abi : Option String) (frame : Frame body s) :
    readABI (abiWords abi ++ body) = (abi,body) := by
  cases abi <;> cases frame <;> rfl

theorem foreignBinding_iff (raw : d.procedure = none) : Declaration.foreignBinding d = .ok b ↔ Foreign d.words b := by
  refine ⟨from_binding raw,?_⟩
  intro parsed
  cases parsed with
  | provider head clean frame =>
    obtain ⟨kind,sym,mode,target⟩ := head.read
    have ordinary : kind ≠ "region" := by intro e; subst kind; contradiction
    simp only [Declaration.foreignBinding,mode,beq_iff_eq,ordinary,↓reduceIte,bind,Except.bind,target,raw,
      Declaration.readSignature,callback_read _ _ _ clean frame,effect_read _ _ frame,abi_read _ frame,frame.read,Except.mapError,pure,Except.pure]
  | region head clean frame =>
    have cb := callback_read _ none none clean frame
    simp only [annotations,effectWords,abiWords,List.nil_append,List.append_nil] at cb
    have mode : (ForeignMode.noescape == ForeignMode.noescape) = true := rfl
    simp [Declaration.foreignBinding,readMode,ForeignBinding.readScope,mode,head,raw,List.append_assoc,cb,Declaration.readSignature,frame.read,Except.mapError,
      bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Header
