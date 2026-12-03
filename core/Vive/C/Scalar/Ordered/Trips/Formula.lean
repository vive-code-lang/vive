-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Runtime.Model

/-! Count the admitted comparisons and distinguish a rejected count
    from a rejected final position. The latter writes the proposed
    count into the caller's local before returning false. -/
namespace Vive.C.Scalar.Ordered.Trips
open Runtime (Outcome room shift?)
open Forward (maximum)

def delta (reverse : Bool) (first limit : UInt64) := if reverse then first-limit else limit-first

def live (reverse inclusive : Bool) (first limit : UInt64) :=
  let (lo,hi) := if reverse then (limit,first) else (first,limit)
  (Forward.cmp inclusive).eval lo hi

def quotient (reverse inclusive : Bool) (first limit step : UInt64) :=
  let gap := delta reverse first limit
  (if inclusive then gap else gap-1)/step

def comparison (reverse inclusive : Bool) (first limit : UInt64) (p : CountParams) : Option UInt64 :=
  if live reverse inclusive first limit then
    let q := quotient reverse inclusive first limit p.step
    if p.down != reverse || (inclusive && q == maximum) then none else some (q+1)
  else some 0

def seek (first limit : UInt64) (p : CountParams) : Option UInt64 :=
  if first = limit then some 0 else
    let distance := delta p.down first limit
    if p.down != decide (limit < first) || distance % p.step != 0 then none else some (distance / p.step)

def candidate (first limit : UInt64) (p : CountParams) : Option UInt64 :=
  match p.relation with
  | .less => comparison false false first limit p
  | .atMost => comparison false true first limit p
  | .greater => comparison true false first limit p
  | .atLeast => comparison true true first limit p
  | .equal => some (if first = limit then 1 else 0)
  | .different => seek first limit p

def total (k : UInt64) (post : Bool) := if post then k+1 else k

def published (start first step : UInt64) (down post : Bool) (k : UInt64) : Outcome :=
  if room down first / step < k || (post && k == maximum) then ⟨false,none⟩
  else
    let v := total k post
    ⟨v ≤ room down start / step,some v⟩

def finish (start first : UInt64) (p : CountParams) := published start first p.step p.down p.post

def complete (start first : UInt64) (p : CountParams) (candidate : Option UInt64) :=
  candidate.elim ⟨false,none⟩ (finish start first p)

def result (start limit : UInt64) (p : CountParams) : Outcome :=
  match shift? start p.negativePhase p.phase with
  | none => ⟨false,none⟩
  | some first => complete start first p (candidate first limit p)

def admitted (o : Outcome) := if o.admitted then o.value.map UInt64.toNat else none

end Vive.C.Scalar.Ordered.Trips
