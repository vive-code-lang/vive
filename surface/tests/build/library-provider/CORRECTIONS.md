# Provider prototype correction

The original b3f1579bb Source fixture declared a plain numeric Core prototype.
Existing Source admission requires explicit Result/outcome contracts. The first
synthetic admission checks correctly reject that shape with S_LIBRARY. Change
only the Source prototype/consumer to Result[N,Error] with singleton Error0 and
an explicit match. Do not weaken the checker or alter Core/numerical expectations.

The provider still returns42+2n; C calls0/1 succeed42/44,30traps on N output
range and101traps on input range. Core error0 remains an ordinary tagged Result;
the wrapper chooses scalar0 on that otherwise-unreached branch. Original frozen
files/failed checks remain historical; this correction is separate from a later
runtime qualification.
