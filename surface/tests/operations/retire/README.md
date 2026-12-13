# Consume a permit and retain its view

The [client](../../../../core/bench/resource/owned-read/retire.vive)
imports the opaque `Ready` type and `close_ready` from the
[read protocol](../../../../core/bench/resource/owned-read/protocol.vive).
Its private helper receives a borrowed slot and the duty tied to it.

```vive
fn retire(slot:word[], take ready:Ready@slot):Reply
  if try invoke close_ready(slot, ready)
    return Reply.Ok(0)
  return Reply.Err(0)
```

Both ordinary exits of `close_ready` consume `ready` and retain
`slot`. The helper turns the choice of exit into a returned value.
It needs no host wrapper for `Ready`. Only the protocol module can
mint the permit or open its private representation.

## Inspect the two exits

Run these commands from the repository root.

```sh
./vive check core/bench/resource/owned-read/retire.vive
./vive signature core/bench/resource/owned-read/retire.vive --entry retire
```

In `signatures[0]`, `public` is false and the `take` parameter has
type `Ready@slot`. The physical frame keeps the slot on both exits.
Reordering the parameters or renaming the slot preserves the
obligation as long as the origin names the same backing.

To perform a fallible operation before closing, provide a refusal
path that settles the permit. An early return that leaves it live,
a second close, and a close through a different view all fail
admission. `drop ready` fails because the permit has no implicit
disposer.

## Reproduce both controls

After [building the tools](../../../../core/README.md#try-it), run

```sh
python3 -m unittest surface.tests.component.test_operation_units
```

The [replay](../../component/test_operation_units.py) appends a
scripted caller to a temporary copy of the provider, where its
private issuer is visible. The original terminal consumes the permit
and succeeds. The second provider consumes the same permit and
returns on the refusal edge.

For each of the [five generations](cases.json), `report` checks a
singleton domain after the terminal call. Adding zero preserves
the payload. Adding one refuses. The Reference machine returns no
value on refusal. Native C leaves both output pointers at 777 and
888, as in the [earlier scalar caller](observer.c). The case file calls this outcome `trapped`.

The same suite runs the [independent allocation observer](peer/README.md)
against both terminal policies. It checks the scalar result and the
release count when allocation succeeds, and an unchanged destination
when allocation is denied.

## Earlier receivers

The [original private-unit study](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/operations/retire/README.md)
records the two source origins, emitted units and independent
zero-step holdout at their original revision. The current replay
uses the same literal case file with typed imports.
