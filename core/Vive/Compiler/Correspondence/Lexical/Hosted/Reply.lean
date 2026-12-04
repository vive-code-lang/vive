-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Scalar
import Vive.Compiler.Correspondence.Regions.Interpretation
import Vive.Compiler.Correspondence.Regions.Invocation

/-! A host observation binds the complete incoming word frame to one
    named symbol. Its reply records the status and the words live
    on that edge. Memory and host state come from the same dispatch. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference
namespace HostFrame

def initial (roles : List WordRole) (args : Packet) :=
  (roles.zipWith (fun f w => if f.entry then some (Value.word w) else none) args).toArray

def agrees : Bool → Option Value → Bool
  | true,some (.word _) | false,none => true
  | _,_ => false

def typed (f : HostFrame) (r : Effect) :=
  ∀ i : Fin f.formals.length, agrees ((f.formals[i.val]).live r.ok) r.slots[i.val]! = true

theorem observes_word {v : Option Value} (h : agrees true v) : ∃ x, v = some (.word x) := by
  cases v with
  | none => cases h
  | some a => cases a <;> first | exact ⟨_,rfl⟩ | cases h

theorem selected_vacancy (valid : typed f r) (i : Nat) (index : i < f.formals.length) (gone : ¬(f.formals[i]).live r.ok) :
    r.slots[i]! = none := by
  have h := valid ⟨i,index⟩
  have h' : agrees false r.slots[i]! := by simpa [Bool.eq_false_iff.mpr gone] using h
  cases eq : r.slots[i]! <;> simp [eq,agrees] at *

def contract (f : HostFrame) (oracle : Provider.Oracle σ) :=
  ∀ {args m a ret z}, args.length = f.formals.length →
    oracle (.external f.symbol) (initial f.formals args) m a ret z → f.typed ret

private def wordValue : Option Value → UInt64
  | some (.word x) => x
  | _ => 0

def words (f : HostFrame) (r : Effect) :=
  List.ofFn fun i : Fin f.formals.length =>
    if (f.formals[i.val]).live r.ok then wordValue r.slots[i.val]! else 0

@[simp] theorem words_length : (words f r).length = f.formals.length := by simp [words]

theorem selected_word (valid : typed f r) (i : Nat) (index : i < f.formals.length) (live : (f.formals[i]).live r.ok) :
    r.slots[i]! = some (.word (f.words r)[i]!) := by
  have hit := valid ⟨i,index⟩
  have typed : agrees true r.slots[i]! := by simpa [live] using hit
  obtain ⟨x,h⟩ := observes_word typed
  simp [words,index,live,h,wordValue]

def packet (f : HostFrame) (r : Effect) := boolWord r.ok :: f.words r

def response (f : HostFrame) (oracle : Provider.Oracle σ) (args : Packet)
    (before : World σ) (value : Option Packet) (after_ : World σ) :=
  args.length = f.formals.length ∧ ∃ ret,
    oracle (.external f.symbol) (initial f.formals args) before.1 before.2 ret after_.2 ∧
    f.typed ret ∧ value = some (f.packet ret) ∧ after_.1 = ret.mem

abbrev Table := String → Option HostFrame
def empty : Table := fun _ => none

def offered (p : Checked) : Table := fun n => (p.findProc? n).bind (identify ∘ CheckedProc.decl)

/-- A verifier may reserve a symbol for its private controller.
    The ordinary host table remains visible by default. -/
def visible (p : Checked) (reserved : Option String) : Table :=
  match reserved with
  | none => offered p
  | some key => fun n => (offered p n).filter (·.symbol != key)

theorem public_service {reserved : Option String} (h : visible p reserved n = some f) : offered p n = some f ∧ reserved ≠ some f.symbol := by
  cases reserved with
  | none => exact ⟨h,by simp⟩
  | some k =>
    cases hit : offered p n <;> simp [visible,hit] at h
    rename_i hdr
    obtain ⟨rfl,diff⟩ := h
    exact ⟨rfl,by simpa [eq_comm] using diff⟩

def conforms (p : Checked) (oracle : Provider.Oracle σ) :=
  ∀ {n f}, offered p n = some f → f.contract oracle

def delegates (d : Table) (p : Checked) (oracle : Provider.Oracle σ) (r : Region.Meaning Event (World σ)) :=
  ∀ {name f}, d name = some f → (∃ q, Machine.findProc p name = .ok q ∧ q.decl.nativeLeaf = some (.external f.symbol)) ∧
    f.contract oracle ∧ ∀ args v a z, r ⟨.foreign f,args,v⟩ a z ↔ f.response oracle args a v z

theorem no_calls : delegates empty p oracle r := fun h => by cases h

theorem selected (key : offered p n = some f) : ∃ q, Machine.findProc p n = .ok q ∧ identify q.decl = some f := by
  change (p.findProc? n).bind _ = some f at key
  cases sel : p.findProc? n <;> rw [sel] at key
  · cases key
  rename_i q
  exact ⟨q,by rw [Machine.findProc,sel],key⟩

theorem dispatch {oracle : Provider.Oracle σ} (h : conforms p oracle)
    (r : Region.Meaning Event (World σ))
    (ok : ∀ f args v a z, r ⟨.foreign f,args,v⟩ a z ↔ f.response oracle args a v z) :
    delegates (offered p) p oracle r := by
  intro n f key
  refine ⟨?_,h key,ok f⟩
  obtain ⟨q,found,native⟩ := selected key
  exact ⟨q,found,leaf native⟩

end HostFrame

end Vive.Compiler.Correspondence.Lexical
