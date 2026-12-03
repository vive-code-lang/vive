# One opaque owner, explicit ordinary finalization

In the [direct client](direct.vive), `resource ExitResource using close_owner;` selects the finalizer for modeled traps. Follow `run` from `open_owner` to `close_owner`. Acquisition refusal creates no cleanup obligation. After acquisition, `read_owner(edit …)` leaves the handle live and `close_owner(take …)` consumes it on either ordinary exit. The client chooses how to report an operation error together with a close error. On a trap, lowering must finalize the live handle exactly once and leave the caller's outputs untouched. [Owner rule](../../../spec/SPEC.md#s-owner-001)

## Reproduce

Run from the repository root after `./dev build`. For a change to how Surface matches its owner parameter to the provider's nominal type and exit slots, run the focused [binding tests](../../component/test_owner_bindings.py). To inspect the generated client, emit it and run Core's checker.

```sh
python3 -m unittest surface.tests.component.test_owner_bindings
out=$(mktemp -d)
./surface/vive emit-core-export surface/tests/resources/owned/direct.vive --entry run \
  --core-library surface/tests/resources/exit-policy-foreign.vive --output "$out/owner.vive"
core/.lake/build/bin/vive check "$out/owner.vive"
```

The checker validates the generated procedures. To observe read and close events independently, run the [handwritten Core control](../README.md#early-returns-and-modeled-traps) with the same [thirteen inputs](../exit-policy.json). Compare the [forwarding client](program.vive) and [wrapper library](library.vive) when investigating parameter order. The direct binding finds an owner by nominal type and custody mode, while scalar inputs bind by name.

## Original qualification

The [original guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/resources/owned/README.md) gives the source freezes, both compiler matrices and the later holdouts. The [direct-owner report](../../../../docs/spec/results/surface-owner-direct.json) records the generated client's reference results and native events at its recorded revisions.

Two old drivers need their historical environment. At `6110b25923`, [replay.py](replay.py) reaches the [owner-public-parameter case](rejections.json) and receives `S_VISIBILITY` for a public signature exposing a private type. The frozen diagnostic is `S_RESOURCE`. [holdouts.py](holdouts.py) imports `Checked` from the retired Python frontend. Use the original revisions when reproducing those observations. For a new qualification, record the current diagnostic and provider alongside the independent expected events.
