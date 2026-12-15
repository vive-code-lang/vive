-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Emission

/-! Single assignment forms of the word renderer. Pairing a full
    product and recognizing a rotation can also fuse instructions. -/
namespace ViveProofs.Renderer.Words.Width
open Vive.Core Native
open Vive.C.Scalar (Expr)
open ScalarC.Workers (wordBinary small shift32)
open Emission (smallShift)

inductive Form where
  | scalar
  | product
  | truncated
  | literal (n : UInt64)
  | bounded

def raw (e : Emitter) := Vive.C.word e.place
def cut (s : String) := "(uint32_t)(" ++ s ++ ")"

def Form.spelling (v : Form) (e : Emitter) (op : Bin) (x y : Arg) : String :=
  let prefix_ := e.helperPrefix
  match v with
  | .scalar => Vive.C.binary op (e.arg x) (e.arg y) prefix_
  | .product => s!"vv_word_product({e.arg x}, {e.arg y}).lo"
  | .truncated => Vive.C.binary op (cut (raw e x)) (cut (raw e y)) prefix_
  | .literal k =>
    let n := k.toNat % 64
    if n < 32 then cut (raw e x) ++ " >> " ++ toString n else "UINT64_C(0)"
  | .bounded => cut (e.arg x) ++ " >> " ++ cut (e.arg y)

def Form.term (v : Form) (op : Bin) (x y : Expr) : Expr :=
  match v with
  | .scalar => wordBinary op x y
  | .product => Vive.C.Scalar.WordProduct.low (Vive.C.Scalar.WordProduct.full x y)
  | .truncated => wordBinary op (small x) (small y)
  | .literal k => shift32 x k
  | .bounded => .binary .shr (small x) (small y)

def Form.homes (v : Form) (e : Emitter) : ScalarC.Homes :=
  match v with
  | .scalar | .product | .bounded => ScalarC.homes e
  | .truncated | .literal _ => { ScalarC.homes e with widen := fun _ => false }

def Form.statement (v : Form) (e : Emitter) (f : Bin) (dst : Nat) (x y : Arg) (yes : Nat) : Vive.C.Statement :=
  Emission.line (e.place dst) (v.spelling e f x y) yes

def Form.applies (v : Form) (e : Emitter) (pc dst : Nat) (op : Bin) (x y : Arg) : Prop :=
  match v with
  | .scalar => True
  | .product => op = .mul
  | .truncated => e.narrowBinary pc dst op x y
  | .literal k => op = .shr ∧ y = .lit k ∧ ∃ i ∈ e.narrowWords, x = .reg i
  | .bounded => op = .shr ∧ (∃ i, y = .reg i) ∧ smallShift e pc x y

def single (e : Emitter) (dst : Nat) (op : Bin) (x y : Arg) (yes : Nat) :=
  e.debugInfo.any (·.stepping) ∨
  WordProducts.followedBy? e.proc op dst x y yes = none ∧ MaskedRotate.afterShift? e.proc op dst x y yes = none

private theorem text (s : String) : toString s = s := rfl

private theorem spelled_cut (s : String) : s!"(uint32_t)({s})" = cut s := rfl

private theorem bounded_spelling (x y dest : String) :
    s!"{dest} = (uint32_t)({x}) >> (uint32_t)({y});" = dest ++ " = " ++ (cut x ++ " >> " ++ cut y) ++ ";" := by
  simp only [text,cut,String.append_assoc,String.empty_append]
  rfl

variable {e : Emitter} {pc dst yes no : Nat} {x y : Arg}

theorem selected (h : single e dst f x y yes) :
    ∃ v : Form, v.applies e pc dst f x y ∧
      Instructions.emitOp e plans pc (.bin f dst x y) yes no body gate fp window =
        .ok (v.statement e f dst x y yes) := by
  cases step_ : e.debugInfo.any (·.stepping)
  · obtain ⟨pair,rotation⟩ := h.resolve_left (by simp [step_])
    unfold Instructions.emitOp Emitter.wordBinary
    simp only [step_,Bool.false_eq_true,↓reduceIte,pair,rotation,Bool.true_and,
      show (Instructions.Arithmetic.scalar != .wideProduct) = true from rfl]
    cases low : e.narrowBinary pc dst f x y
    · simp only [low,Bool.false_eq_true,↓reduceIte]
      cases f <;> try exact ⟨.scalar,True.intro,rfl⟩
      case mul =>
        cases proj : e.afterHigh pc x y <;> simp only [proj,Bool.false_eq_true,↓reduceIte]
        · exact ⟨.scalar,True.intro,rfl⟩
        · exact ⟨.product,rfl,rfl⟩
      cases y with
      | lit k =>
        cases x with
        | lit => exact ⟨.scalar,True.intro,rfl⟩
        | reg i =>
          by_cases take : i ∈ e.narrowWords
          · refine ⟨.literal k,⟨rfl,rfl,i,take,rfl⟩,?_⟩
            by_cases within : k.toNat % 64 < 32 <;>
              simp only [WordNarrow.shift?,WordNarrow.Selection.contains_iff_mem,take,within,↓reduceIte,Form.statement,Emission.line,
                Form.spelling,cut,raw,Vive.C.word,Edges.assign,Edges.success,String.append_assoc] <;> rfl
          · refine ⟨.scalar,True.intro,?_⟩
            simp only [WordNarrow.shift?,WordNarrow.Selection.contains_iff_mem,take,↓reduceIte]; rfl
      | reg i =>
        cases smaller : smallShift e pc x (.reg i)
        · refine ⟨.scalar,True.intro,?_⟩
          unfold smallShift at smaller
          simp only [smaller,Bool.false_eq_true,↓reduceIte]; rfl
        · refine ⟨.bounded,⟨rfl,⟨i,rfl⟩,smaller⟩,?_⟩
          unfold smallShift at smaller
          simp only [smaller,↓reduceIte,bounded_spelling]; rfl
    · refine ⟨.truncated,low,?_⟩
      simp only [low,↓reduceIte,spelled_cut]; rfl
  · exact ⟨.scalar,True.intro,Emission.emits (.inl step_)⟩

end ViveProofs.Renderer.Words.Width
