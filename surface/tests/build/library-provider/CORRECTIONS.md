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

## Absolute-import diagnostic correction

The first full receiver at `35a69ddf0` exits 1 after twelve successful library
consumers. Its absolute-import actor is rejected correctly, before publication,
but the receiver expected the later staged-closure diagnostic. Core's import
grammar already requires a standard-library or relative `.vive` import. The
receiver now checks that earlier refusal. No production rule, frozen input or
expected numerical result changes. The original report and actual child and
supervisor exit 1 remain under `/tmp/vive-provider-build-runtime-404`.
