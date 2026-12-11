-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Data
import ViveProofs.Parser.Declarations.Domain
import ViveProofs.Parser.Declarations.Forwarding
import ViveProofs.Parser.Declarations.Parts

/-! Declaration dispatch. The value reader treats proc followed by an
opening parenthesis as an ordinary callable name. The frame and package
branches depend on the following token and the module role. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Cursor Token DeclValue Parse ModuleRole Decl FunctionDecl reserved startsSum validName)
open Vive.Surface.Parser (itemBody functionDecl framedFunction nominal)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (ref literal optional)
local infixr:60 " ⋅ " => Rule.seq

abbrev BodyResult := Token × DeclValue × Option Token

def IsFrame (s : Cursor) := (token s).text = "proc" ∧ (token s 1).text ≠ "("
def IsImplementation (role : ModuleRole) (s : Cursor) := (token s).text = "implements" ∧ role = .implementation
def IsProjection (s : Cursor) := (token s).text = "core" ∧ (token s 1).text = "{"
def IsSum (s : Cursor) := (token s).text = "sum" ∧ validName (token s 1).text

def Callable (role : ModuleRole) (s : Cursor) :=
  ¬IsFrame s ∧ ¬IsImplementation role s ∧ ¬IsSum s ∧ ¬IsProjection s ∧ reserved (token s).text = false

inductive Nominal : String → Cursor → DeclValue → Cursor → Prop
  | domain (read : Domain s v t) : Nominal "domain" s v t
  | record (read : RecordDecl s v t) : Nominal "record" s v t
  | sum (read : SumDecl s v t) : Nominal "sum" s v t
  | resource (read : Resource s v t) : Nominal "resource" s v t

inductive Body (forms : BodyRules) (path : String) (role : ModuleRole) (pub : Bool) (start : Nat) (s : Cursor) :
    BodyResult → Cursor → Prop
  | nominal (kw : (token s).text = k ∧ (k = "sum" → validName (token s 1).text))
      (n : Named (advance s) (token (advance s)).text)
      (read : Nominal k (advance (advance s)) v t) : Body forms path role pub start s (token (advance s),v,none) t
  | projection (private_ : pub = false) (read : Projection s v t) : Body forms path role pub start s (token s,v,none) t
  | callable (ok : Callable role s) (name : Named s (token s).text)
      (read : Call forms pub start role (advance s) f t) :
      Body forms path role pub start s (token s,.function f,none) t
  | implementation (pkg : role = .implementation) (read : Implementation forms s v t) : Body forms path role pub start s v t
  | frame (use_ : IsFrame s) (read : forms.frame path s (n,v) t) :
      Body forms path role pub start s (n,v,none) t

private theorem nominal_iff : Reads (nominal p) s v t ↔
    Named (advance s) (token (advance s)).text ∧
      ∃ d, Reads (p (token (advance s))) (advance (advance s)) d t ∧ (token (advance s),d,none) = v := by
  simp [nominal,and_assoc,exists_and_left]

private theorem key_ne (plain : reserved x = false) :
    x ≠ "import" ∧ x ≠ "domain" ∧ x ≠ "record" ∧ x ≠ "resource" := by
  rw [Grammar.Lexical.reserved_eq] at plain
  repeat' constructor
  all_goals intro eq; subst x; simp [Grammar.Lexical.keywords] at plain

private theorem projection_prefix (r : Projection s v t) : IsProjection s := by
  cases r with
  | group kw op => exact ⟨kw,op⟩

private theorem impl_prefix (r : Implementation parserBodies s v t) : (token s).text = "implements" := by
  cases r; assumption

theorem body_sound (read : Reads (itemBody path role pub start) s v t) : Body parserBodies path role pub start s v t := by
  simp only [itemBody,startsSum,reads_bind,reads_peek,reads_peekAt,reads_ite,reads_error,reads_pure,
    Bool.and_eq_true,bne_iff_ne,beq_iff_eq,and_assoc,exists_and_left,exists_eq_left',and_false,false_or] at read
  simp [and_assoc,exists_and_left] at read
  obtain ⟨_,read⟩ := read
  rcases read with ⟨frame,look,n,d,r,rfl⟩ | ⟨plain,read⟩
  · exact .frame ⟨frame,look⟩ r
  rcases read with ⟨kw,role_,read⟩ | ⟨normal,read⟩
  · exact .implementation role_ (implementation_iff.mp read)
  rcases read with ⟨kw,valid,read⟩ | ⟨ordinary,read⟩
  · obtain ⟨n,d,value,rfl⟩ := nominal_iff.mp read
    exact .nominal ⟨kw,fun _ => valid⟩ n (.sum (sum_iff.mp value))
  split at read
  next kw =>
    obtain ⟨n,d,value,rfl⟩ := nominal_iff.mp read
    exact .nominal ⟨kw,by simp⟩ n (.domain (domain_iff.mp value))
  next kw =>
    obtain ⟨n,d,value,rfl⟩ := nominal_iff.mp read
    exact .nominal ⟨kw,by simp⟩ n (.record (record_iff.mp value))
  next kw =>
    obtain ⟨n,d,value,rfl⟩ := nominal_iff.mp read
    exact .nominal ⟨kw,by simp⟩ n (.resource (resource_iff.mp value))
  next =>
    simp [reads_ite,and_assoc,exists_and_left,projection_iff] at read
    rcases read with ⟨_,_,priv,d,body,rfl⟩ | ⟨no,allowed,n,f,body,rfl⟩
    · exact .projection priv body
    · refine .callable ?_ n (call_iff.mp body)
      simpa [Callable, IsFrame, IsImplementation, IsSum, IsProjection] using And.intro plain ⟨normal,ordinary,no,allowed⟩

theorem Body.read (r : Body parserBodies path role pub start s v t) : Reads (itemBody path role pub start) s v t := by
  cases r with
  | nominal kw n form =>
    obtain ⟨kw,valid⟩ := kw
    cases form <;> simp [itemBody,kw,startsSum,valid,nominal_iff,n,domain_iff,record_iff,sum_iff,resource_iff,and_assoc,exists_and_left] <;> assumption
  | projection priv read =>
    obtain ⟨kw,op⟩ := projection_prefix read
    simp [itemBody,kw,op,startsSum,priv,projection_iff,read,and_assoc,exists_and_left]
  | callable ok name read =>
    obtain ⟨noFrame,noImpl,noSum,noProj,unreserved⟩ := ok
    obtain ⟨early,dom,rec_,res⟩ := key_ne unreserved
    unfold IsFrame at noFrame
    unfold IsImplementation at noImpl
    unfold IsSum at noSum
    unfold IsProjection at noProj
    simp [itemBody,noFrame,noImpl,startsSum,noSum,noProj,early,dom,rec_,res,unreserved,name,call_iff,read,and_assoc,exists_and_left]
  | implementation pkg read =>
    have kw := impl_prefix read
    simp [itemBody,kw,pkg,implementation_iff,read,and_assoc,exists_and_left]
  | frame use_ read =>
    obtain ⟨kw,look⟩ := use_
    simp [itemBody,kw,look,and_assoc,exists_and_left]
    exact read

theorem body_iff : Reads (itemBody path role pub start) s v t ↔ Body parserBodies path role pub start s v t :=
  ⟨body_sound,Body.read⟩

end ViveProofs.Parser.Declarations
