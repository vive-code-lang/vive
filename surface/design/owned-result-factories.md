# Return a resource from a fallible factory

A factory can prepare a resource, package it with metadata and return it in the success arm of a `Result`. In the vector example, `make` returns `Result[Bundle,Code]`. On `Ok`, the caller becomes responsible for the vector inside `Bundle`. On `Err`, the caller receives only the code. The factory settles any resource it acquired before returning an error. [Complete factory and consumer](../tests/records/owned-wrappers/result-candidate/source.vive) · [Owning result rule](../spec/SPEC.md#s-record-018)

## Choose where to handle failure

Choose the call form according to where the program handles failure.

| How the caller uses the result | Example |
| --- | --- |
| Choose a policy immediately | [Match `make(...)`](../tests/records/owned-wrappers/result-candidate/source.vive). The `Ok(bundle)` arm passes the bundle to `consume`. |
| Hold it across another operation | [Store the result](../tests/records/owned-wrappers/result-stored/source.vive). If the intervening operation traps, cleanup opens the active alternative. |
| Delegate the decision | [Forward the entire result](../tests/records/owned-wrappers/result-forwarders/source.vive). `relay` takes the pending result and returns it to the caller, which passes it to `settle`. |
| Return the same error to the caller | [Propagate with `?`](../tests/records/owned-wrappers/result-propagation/source.vive). The success path binds the bundle directly. |

The propagation example shows who owns the bundle if a later check traps.

```vive
pub run(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Result[Wide,Code] {
    bundle := make(n,flag,policy,0)?;
    if flow == 1 { checked := Small(n); }
    return consume(bundle);
}
```

An `Err(0)` from `make` leaves the function at `?`. On success, the caller holds the bundle during `Small(n)`. If that conversion fails, cleanup finalizes the vector. If it succeeds, the `take` parameter of `consume` transfers responsibility to the callee, which unpacks the bundle and releases the vector. [Propagation fixture](../tests/records/owned-wrappers/result-propagation/source.vive) · [Product ownership](owned-wrappers.md)

## What the factory studies exercised

The handwritten Core witness uses a typed variant with a product in `Ok` and a word in `Err`. Both alternatives are successful Core returns. A trap takes the Core failure exit and leaves the result vacant. The first Surface study exercised immediate matches, including deliberate refusal before acquisition and a later consumer error. Allocator refusal was outside that study. Stored results, forwarding and propagation have their own cases and receipts. [Core witness](../tests/records/owned-wrappers/result-candidate/core/QUALIFIED.json) · [Immediate-match qualification](../tests/records/owned-wrappers/result-candidate/QUALIFIED.json) · [Stored results](../tests/records/owned-wrappers/result-stored/QUALIFIED.json) · [Forwarding](../tests/records/owned-wrappers/result-forwarders/QUALIFIED.json) · [Propagation](../tests/records/owned-wrappers/result-propagation/QUALIFIED.json) · [Original design](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/owned-result-factories.md)
