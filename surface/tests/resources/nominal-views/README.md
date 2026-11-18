# Nominal resource view packet

Eight independent preimplementation histories exercise Deque<word> through two
private Source resource nominals. Control uses successful FIFO mutations and
finite scalar bookkeeping; candidate reads actual borrowed length/capacity.
Both return the same four-word scalar report.

- Empty and rounded spare backing; one and two FIFO pops; clear a resident word.
- Empty growth to capacity four; denied second-push growth preserves first word.
- Queue and Mirror coexist with the same physical Deque<word> carrier while
  retaining distinct Source names and exact finalizers; Mirror closes first.

CASES.json contains literal whole Reference/native tuples authored before any
runtime. INPUTS.json pins Source, real producer/header, model and unchanged
physical allocation/free observer, plus Root's checked query frame shapes.
FENCES.json gives separate readonly and cross-nominal Source recipes; their
actual diagnostics must be established by Root before claiming qualification.

check.py defaults to preparation and requires explicit --execute. Standard flags:

```sh
python3 check.py --root /absolute/vive --output /tmp/fresh-nominal-view-run \
  --revision FULL_SOURCE --tools-source FULL_TOOLS --packet-revision FULL_PACKET \
  --lake /absolute/lake --cc /usr/sbin/cc --execute
```

Forecast: 36 commands, 32 Reference observations, 64 native observations,
4 actual Source maps and 8 owned ELF hosts retired after complete success.
The eight manual histories are reused across matched treatments, inline/shared
calls and native O0/O2; repetition is not new independent history credit.

The genuine readers always succeed, so their ordinary Err exits are checked but
not runtime-exercised. Native callbacks observe backing allocations and frees,
not logical Source owner counts or Source identity. No output-vector internals,
performance, binary-size, token, compiler-proof or database-parity claim follows.
No compiler, Core, Reference or native target was executed by this helper.
