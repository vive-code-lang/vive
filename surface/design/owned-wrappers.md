# Move a resource with its metadata

Put a resource and its metadata in a record when they need to move together. In the vector example, `Bundle` holds a `Numbers` resource, a numeric stamp and a flag. The resource makes the entire record owning. A caller can read copyable metadata, pass the record to a `take` parameter or unpack it to recover the resource. [Complete vector example](../tests/records/owned-wrappers/source-candidate/source.vive) · [Record ownership rule](../spec/SPEC.md#s-record-012)

```vive
record Bundle { data:Numbers; stamp:Meta; ready:Bool; }
```

## Who owns the vector?

After acquiring `owner`, the example constructs and then unpacks a bundle.

```vive
bundle := Bundle(owner,Meta(n),flag);
(child,stamp,ready) := bundle;
```

| Point in the program | Live binding | What happens on a modeled trap |
| --- | --- | --- |
| Evaluating `Meta(n)` | `owner` | The constructor has yet to take its arguments. Cleanup finalizes the vector through `owner`. |
| After construction | `bundle` | Cleanup unpacks the record and finalizes its vector field. |
| After unpacking | `child` | The vector belongs to `child`. The stamp and flag are independent values. |
| After `release(child)` returns | None | The terminal has consumed the vector on either exit. |

The declaration `resource Numbers using discard` selects the terminal for trap cleanup. The program calls `release` explicitly when it finishes using the vector. Both operations use `vector_drop[word]` in this example. A resource with an external protocol can select a terminal that performs other work, such as closing a handle. The generated record carries that obligation with the field. [Declarations and explicit releases](../tests/records/owned-wrappers/source-candidate/source.vive) · [Cleanup lowering](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Ownership/Lower.lean)

## Compose larger products

A product can itself own another product or an alternative. In the module example, `Inner` contains two boxes and a stamp, `Batch` contains `Inner`, and `Returned` either owns a batch or has no payload. Matching `BatchReady` opens the batch. `settleBatch` reads `inner.stamp`, unpacks both boxes and transfers them to `finish`. Generated cleanup visits active owning fields in reverse declaration order. [Product declarations and consumer](../tests/modules/composition/boxes.vive) · [Client construction](../tests/modules/composition/entry.vive)

The [layout](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Layout/Values.lean) adds the owner counts of a record’s fields and takes the largest count across alternatives. For `Returned`, that count is two. The [ownership rules](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Ownership/Shape.lean) therefore classify the type as linear. Its [generated Core declaration](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Ownership/Carriers.lean) still gives `NoBatch` an empty payload.

When only one arm owns the product, follow the [factory example](owned-result-factories.md). For a nested `take` argument, follow the [argument evaluation trace](owning-call-arguments.md). For public declarations and provider authority, see [module ownership](owning-module-contracts.md).

## Replayable concrete Core control

The buffer probe exercises pack, unpack and a terminal on a concrete buffer. The companion resource probe adds a declared lifecycle obligation. Its negative case attempts to drop the wrapper while that obligation is live. The current worker query derives a product's physical representation from its checked fields and provider. [Buffer probe](probes/owned-buffer.vive) · [Resource probe](probes/owned-resource.vive) · [Drop refusal](probes/owned-resource-drop.vive) · [Product query](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Ownership/Product.lean)

## What the product studies exercised

The original SF-007 private profile covered one child and up to four scalar metadata fields. Its successive qualifications used separate revisions and controls. Pick the receipt for the operation under review. [Original intake and descriptor study](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/owned-wrappers.md#original-intake-and-implementation-rationale)

| Operation | Qualification |
| --- | --- |
| Construct and unpack a local record | [S-RECORD-012](../tests/records/owned-wrappers/source-candidate/QUALIFIED.json) |
| Move across a private helper boundary | [Consuming input](../tests/records/owned-wrappers/take-helpers/QUALIFIED.json) · [Named return](../tests/records/owned-wrappers/returns/QUALIFIED.json) · [Factory](../tests/records/owned-wrappers/factories/QUALIFIED.json) |
| Repackage a child or return a call directly | [Conversion](../tests/records/owned-wrappers/rewrap/QUALIFIED.json) · [Call return](../tests/records/owned-wrappers/call-returns/QUALIFIED.json) |
| Put the product in a `Result` | [Immediate match](../tests/records/owned-wrappers/result-candidate/QUALIFIED.json) · [Stored value](../tests/records/owned-wrappers/result-stored/QUALIFIED.json) · [Consumer](../tests/records/owned-wrappers/result-consumers/QUALIFIED.json) |
| Forward or propagate the result | [Forwarding](../tests/records/owned-wrappers/result-forwarders/QUALIFIED.json) · [Propagation](../tests/records/owned-wrappers/result-propagation/QUALIFIED.json) |
| Store a record as metadata | [Record metadata](../tests/records/owned-wrappers/record-metadata/QUALIFIED.json) |
