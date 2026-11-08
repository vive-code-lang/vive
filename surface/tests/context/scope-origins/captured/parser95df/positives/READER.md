# Closed packet reader qualification

`reader.py` accepts only the eight frozen actors and exact sent requests. It
reconstructs complete expected replies from the pre-code packet, applies the
separately qualified pure structural consumer and compares all typed fields with
the manual expectation before returning a fresh facts value. It grants no
authority for arbitrary programs, runtime, freshness or public custody.

The independently frozen `check_reader.py` controls pass normally and under
`-O`: eight actors, 141 positive receives, 58 adjacent-positive refusals, one
exact 16 KiB frame and five zero effect counters. The original missing-reader
test failure and first functional pass remain separate in retained local test
receipts. No compiler, worker, query, capture, encoding or real process ran.

The checker deliberately compiles the known pure `custody_observation` consumer
from its verified source before activating effect guards. This explicit setup
is not a claim of importing no code. The reader itself then compiles under the
guards without bytecode cache. Constructor reads use bounded nonblocking regular
file descriptors and pinned data; they promise no atomic multi-file snapshot.

Canonical byte counts/hashes constrain expected data assembly. Received
equivalent single-line JSON whitespace remains valid within the full cap;
actual bytes are never normalized. A later closed-bootstrap run must retain
original streams and separately report their exact canonical correspondence.

```sh
python3 -B surface/tests/context/scope-origins/captured/parser95df/positives/check_reader.py --root .
python3 -O -B surface/tests/context/scope-origins/captured/parser95df/positives/check_reader.py --root .
```

No live interpreter/tool/input selection or worker run is supplied by these pure
checks. Frozen data, captured helper revisions and both language specs remain
unchanged.
