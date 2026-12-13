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
  | .localCall => []
  | .threadSafe => ["threadsafe"]
  | .noescape threadSafe ambient =>
    (if threadSafe then ["threadsafe"] else []) ++ ["noescape"] ++ (if ambient then ["ambient"] else [])
  | .defaultFP threadSafe => (if threadSafe then ["threadsafe"] else []) ++ ["noescape","default_fp"]
  | .savedFP threadSafe => (if threadSafe then ["threadsafe"] else []) ++ ["noescape","saved_fp"]
  | .transport => ["transfer"]

inductive ForeignHead (mode : ForeignMode) (name : String) (tail : List String) :
    List String → NativeLeaf → Prop where
  | external : ForeignHead mode name tail
      (["extern","c"] ++ providerMode mode ++ ["proc",name,"=",symbol] ++ tail) (.external symbol)
  | indirect : ForeignHead mode name tail
      (["extern","vtable"] ++ providerMode mode ++ ["proc",name,"=",member] ++ tail) (.indirect member)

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
  | region (head : words = ["extern","region","proc",name,"=",address,extent] ++ callbackWords cb ++ body)
      (clean : Separated cb) (frame : Frame body sig) : Foreign words ⟨⟨name,sig,false⟩,.region (.ofFields address extent),.noescape,cb,none,none⟩

open ForeignBinding (readMode readTarget readCallback readEffect readABI)

private theorem prefix_mode (h : readMode words = (mode,ws)) :
    words = providerMode mode ++ ws := by
  unfold readMode at h
  split at h
  · rename_i tail eq
    unfold ForeignBinding.readScope at h
    split at h <;> cases h <;> simp [providerMode]
  · cases h; rfl
  · unfold ForeignBinding.readScope at h
    split at h <;> cases h <;> simp_all [providerMode]

private theorem mode_read (mode : ForeignMode) (tail : List String) :
    readMode (providerMode mode ++ "proc" :: tail) = (mode, "proc" :: tail) := by
  cases mode <;> try rfl
  case savedFP t => cases t <;> rfl
  case defaultFP t => cases t <;> rfl
  case noescape t a => cases t <;> cases a <;> rfl

private theorem ForeignHead.of_parse {d : Declaration} (src : d.words = "extern" :: kind :: words)
    (h : readMode words = (mode,"proc" :: name :: "=" :: sym :: tail))
    (target_ : readTarget d.header kind sym = .ok target) : ForeignHead mode name tail d.words target := by
  rw [src, prefix_mode h]
  unfold readTarget at target_
  split at target_ <;> cases target_
  · simpa [List.append_assoc] using
      (ForeignHead.external (mode := mode) (name := name) (tail := tail) (symbol := sym))
  · simpa [List.append_assoc] using
      (ForeignHead.indirect (mode := mode) (name := name) (tail := tail) (member := sym))

private theorem ForeignHead.read {d : Declaration} (h : ForeignHead mode name tail d.words target) :
    ∃ kind symbol words, d.words = "extern" :: kind :: words ∧
      readMode words = (mode, "proc" :: name :: "=" :: symbol :: tail) ∧
      readTarget d.header kind symbol = .ok target := by
  generalize src : d.words = words at h
  cases h with
  | @external symbol =>
    exact ⟨"c",symbol,_,by simp [List.append_assoc],mode_read ..,rfl⟩
  | @indirect member =>
    exact ⟨"vtable",member,_,by simp [List.append_assoc],mode_read ..,rfl⟩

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
  split at read <;> try contradiction
  rename_i kind words src
  by_cases region_ : kind = "region"
  · subst kind
    simp only [beq_self_eq_true,↓reduceIte] at read
    split at read <;> try contradiction
    rename_i name address rest
    split at read <;> try contradiction
    rename_i extent body
    simp only [raw,Declaration.readSignature,bind_iff,pure,Except.pure,Except.ok.injEq] at read
    obtain ⟨_,⟨frame,parsed,rfl⟩,rfl⟩ := read
    refine Foreign.region ?_ (callback_split body).2 (body := (readCallback body).2) ?_
    · simpa [List.append_assoc,(callback_split body).1] using src
    apply signature_iff.mp
    cases h : Signature.parse (readCallback body).2 <;> simp_all [Except.mapError]
  simp only [beq_iff_eq,region_,↓reduceIte,pure_bind] at read
  split at read <;> try contradiction
  rename_i name symbol sig choice
  rw [bind_iff] at read
  obtain ⟨target,decoded,parsed⟩ := read
  have head := ForeignHead.of_parse (mode := (readMode words).1) src (Prod.ext rfl choice) decoded
  rw [raw] at parsed
  simp only [Declaration.readSignature,bind_iff,pure,Except.pure,Except.ok.injEq] at parsed
  obtain ⟨_,⟨frame,read,rfl⟩,rfl⟩ := parsed
  have result : Signature.parse (readABI (readEffect (readCallback sig).2).2).2 = .ok frame := by
    cases e : Signature.parse (readABI (readEffect (readCallback sig).2).2).2 <;> simp_all [Except.mapError]
  apply Foreign.provider _ (callback_split sig).2 (signature_iff.mp result)
  simpa [annotations,List.append_assoc,abi_split,effect_split,(callback_split sig).1] using head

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
    obtain ⟨kind,sym,words,src,mode,target⟩ := head.read
    have ordinary : kind ≠ "region" := by intro e; subst kind; contradiction
    simp only [Declaration.foreignBinding,src,mode,beq_iff_eq,ordinary,↓reduceIte,bind,Except.bind,target,raw,
      Declaration.readSignature,callback_read _ _ _ clean frame,effect_read _ _ frame,abi_read _ frame,frame.read,Except.mapError,pure,Except.pure]
  | region head clean frame =>
    have cb := callback_read _ none none clean frame
    simp only [annotations,effectWords,abiWords,List.nil_append,List.append_nil] at cb
    have mode : (ForeignMode.noescape == ForeignMode.noescape) = true := rfl
    simp [Declaration.foreignBinding,readMode,ForeignBinding.readScope,mode,head,raw,List.append_assoc,cb,Declaration.readSignature,frame.read,Except.mapError,
      bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Header
