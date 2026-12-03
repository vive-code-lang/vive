-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Score.Handler

/-! Describe the scanner’s complete public transcript.
    Its accepted prefix contributes the row weights in
    order. At the first oversized line only the refusal
    and current receiver are visible, and the suffix stops. -/
namespace Vive.Core.Reference.Library.VisitLines.Score

def accepted (lim : UInt64) (xs : List ByteView) := xs.takeWhile (fits lim)
def rest (lim : UInt64) (xs : List ByteView) := xs.dropWhile (fits lim)
def row (c : Config) (first : UInt64) (i : Nat) := first + i.toUInt64 * c.step
def weighted (c : Config) (before : UInt64) : List ByteView → UInt64
  | [] => 0
  | a::tail => weight c before a + weighted c (before+c.step) tail

def note (c : Config) (lim before : UInt64) (part : ByteView) (ok : Bool) :=
  Turn.mk part (c.capture lim before) (reply c ok lim before part)

def record (c : Config) (lim before : UInt64) : List ByteView → List Turn
  | [] => []
  | a::tail => note c lim before a true :: record c lim (before+c.step) tail

def notice (c : Config) (lim before : UInt64) : List ByteView → List Turn
  | [] => []
  | a::_ => [note c lim before a false]

def amount (lim : UInt64) (xs : List ByteView) (total : UInt64) := if (rest lim xs).isEmpty then some total else none

def survey (c : Config) (lim before total : UInt64) (m : Memory) (xs : List ByteView) : Journal :=
  let done_ := accepted lim xs
  let last := row c before done_.length
  let turns := record c lim before done_ ++ notice c lim last (rest lim xs)
  let result := amount lim xs (total + weighted c before done_)
  ⟨turns,.returned (c.capture lim last) result,m⟩

variable {c : Config} (s : Handler c p q) (enough : s.bound ≤ fuel)

@[simp] theorem row_zero : row c before 0 = before := by simp [row]
theorem shifted : row c (before+c.step) n = row c before (n+1) := by
  unfold row
  rw [show (n+1).toUInt64 = 1 + n.toUInt64 by simp [UInt64.add_comm]]
  rw [UInt64.add_mul,UInt64.one_mul,UInt64.add_assoc]

include enough in
theorem Handler.survey (xs : List ByteView) :
    issue (VisitLines.invoke p policy q fuel) (c.capture lim before) m total xs = .ok (Score.survey c lim before total m xs) := by
  induction xs generalizing total before with
  | nil => simp [issue,Score.survey,amount,accepted,rest,record,notice,weighted,row_zero]
  | cons v xs ih =>
    rw [issue,s.invoke enough]
    cases h : fits lim v
    · simp [h,reply,value,update,Score.survey,amount,accepted,rest,record,notice,note,bind,Except.bind,pure,Except.pure]
    · simp only [reply,value,update,↓reduceIte,bind,Except.bind,pure,Except.pure,ih]
      simp [h,Score.survey,amount,accepted,rest,record,note,weighted,shifted,UInt64.add_assoc,
        Journal.before,reply,value,update]
      rw [List.dropWhile_cons,h]; rfl

def initial (c : Config) (lim : UInt64) (m : Memory) (data : ByteView) :=
  survey c lim c.first 0 m (views m data)

include enough in
theorem Handler.scanned : walk p policy q fuel (c.capture lim c.first) data m = .ok (initial c lim m data) :=
  s.survey enough _

end Vive.Core.Reference.Library.VisitLines.Score
