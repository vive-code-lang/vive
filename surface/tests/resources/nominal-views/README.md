# Read deque storage through a nominal owner

The [measured worker](candidate.vive) borrows a deque through its
private owner. The [control](control.vive) tracks size and capacity from
successful mutations. They instantiate the same [policy](policy.vive).
`Queue` and `Mirror` both contain a deque of words. Passing a mirror to
a queue reader fails because the two owners have different nominal types.
A read-only owner can grant a shared reference to the deque. A writer or
a consuming helper needs stronger authority. Trying to call
`d.clear(edit queue.backing)?` from `inspect` produces an `S_CALL`
diagnostic. It names `d.clear` and locates the read-only input in
`policy.vive`, where the family declares `inspect`.

```sh
./vive check surface/tests/resources/nominal-views/observe.vive
python3 -m unittest surface.tests.component.test_resource_view_adapter
python3 surface/tests/resources/nominal-views/check.py
python3 surface/tests/resources/nominal-views/check.py --migrated
```

The last command [migrates](../../../../docs/migration.md) the draft
workers against the current SDK. Each replay checks the eight original
[cases](CASES.json) for both workers. Reference records the returned
words, allocation attempts and held elements. The C observer records
allocations and releases at O0 and O2. A test that reads the wrong
live owner changes the reported capacity.

## Historical qualification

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
