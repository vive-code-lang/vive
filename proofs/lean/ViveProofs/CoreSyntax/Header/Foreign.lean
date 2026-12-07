-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Physical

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
  | .transport => ["transfer","nounwind"]

inductive ForeignHead (mode : ForeignMode) (name : String) (tail : List String) :
    List String → NativeLeaf → Prop where
  | external : ForeignHead mode name tail
      (["foreign","trusted"] ++ providerMode mode ++ ["proc",name,"c",symbol] ++ tail) (.external symbol)
  | indirect : ForeignHead mode name tail
      (["foreign","trusted"] ++ providerMode mode ++ ["proc",name,"vtable",member] ++ tail) (.indirect member)

def callbackWords : Option String → List String
  | none => []
  | some via => ["via",via]

def effectWords : Option (Bool × String) → List String
  | none => []
  | some (false,spec) => ["effect",spec]
  | some (true,spec) => ["nowait",spec]

def abiWords : Option String → List String
  | none => []
  | some spec => ["abi",spec]

def annotations (cb : Option String) (eff : Option (Bool × String)) (abi : Option String) :=
  callbackWords cb ++ (effectWords eff ++ abiWords abi)

/-- Grammar of a raw, unexpanded provider declaration. -/
inductive Foreign (words : List String) : ForeignBinding → Prop where
  | provider (head : ForeignHead mode name (annotations callback effect abi ++ body) words target)
      (frame : Frame body sig) : Foreign words ⟨⟨name,sig,false⟩, target, mode, callback, effect, abi⟩
  | region (head : words = ["foreign","trusted","nounwind","noescape","proc",name,"region",address,extent] ++ body)
      (frame : Frame body sig) : Foreign words ⟨⟨name,sig,false⟩,.region address extent,.noescape,none,none,none⟩

open ForeignBinding (readMode readTarget readCallback readEffect readABI)

private theorem prefix_mode (h : readMode d = .ok (mode,ws)) :
    d.words = ["foreign","trusted"] ++ providerMode mode ++ ws := by
  unfold readMode at h
  split at h <;> cases h <;> assumption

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
    case noescape t a => cases t <;> cases a <;> rfl
  | @indirect member =>
    refine ⟨"vtable",member,?_,rfl⟩
    unfold readMode
    rw [src]
    cases mode <;> try rfl
    case noescape t a => cases t <;> cases a <;> rfl

private theorem callback_split (ws : List String) :
    callbackWords (readCallback ws).1 ++ (readCallback ws).2 = ws := by
  unfold readCallback
  split <;> rfl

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
      apply Foreign.region (prefix_mode mode_)
      apply signature_iff.mp
      cases h : Signature.parse body <;> simp_all [Except.mapError]
    simp only [pure_bind] at rest
    rw [bind_iff] at rest
    obtain ⟨target,decoded,parsed⟩ := rest
    have head := ForeignHead.of_parse mode_ decoded
    rw [raw] at parsed
    simp only [Declaration.readSignature,bind_iff,pure,Except.pure,Except.ok.injEq] at parsed
    obtain ⟨_,⟨frame,read,rfl⟩,rfl⟩ := parsed
    have result : Signature.parse (readABI (readEffect (readCallback sig).2).2).2 = .ok frame := by
      cases e : Signature.parse (readABI (readEffect (readCallback sig).2).2).2 <;> simp_all [Except.mapError]
    apply Foreign.provider _ (signature_iff.mp result)
    simpa [annotations,List.append_assoc,abi_split,effect_split,callback_split] using head
  · contradiction

private theorem callback_read (cb : Option String) (eff : Option (Bool × String)) (abi : Option String)
    (frame : Frame body s) : readCallback (annotations cb eff abi ++ body) =
      (cb,effectWords eff ++ (abiWords abi ++ body)) := by
  simp only [annotations,List.append_assoc]
  cases cb with
  | some cb => rfl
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
  | provider head frame =>
    obtain ⟨kind,sym,mode,target⟩ := head.read
    have ordinary : kind ≠ "region" := by intro e; subst kind; contradiction
    simp only [Declaration.foreignBinding,mode,beq_iff_eq,ordinary,↓reduceIte,bind,Except.bind,target,raw,
      Declaration.readSignature,callback_read _ _ _ frame,effect_read _ _ frame,abi_read _ frame,frame.read,Except.mapError,pure,Except.pure]
  | region head frame =>
    have mode : (ForeignMode.noescape == ForeignMode.noescape) = true := rfl
    simp [Declaration.foreignBinding,readMode,mode,head,raw,Declaration.readSignature,frame.read,Except.mapError,
      bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Header
