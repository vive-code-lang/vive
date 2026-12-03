# Proposed program examples and agent failure modes

These sketches use the [proposed grammar](06-language-specification.md) to illustrate data transformation, effects, resources and concurrency. To check and run source, start with the [Surface examples](../../surface/README.md) or the [Core examples](../../core/examples/README.md). The [numeric control guide](../numeric-control.md) covers the arithmetic prototype from this study.

## Data transformation

```vive
module examples.transform;

pub struct Reading {
    pub value: i64;
    pub valid: bool;
}

pub fn total(readings: &Span[Reading]) -> i64 {
    var result = 0;
    for reading in readings {
        if reading.valid {
            result = result + reading.value;
        }
    }
    return result;
}
```

Agent risks: assuming implicit field conversions, unchecked overflow, or iterator mutation. Tests: empty input, all invalid, negative values, and overflow. A large-input streaming test must check memory separately from arithmetic correctness.

## Typed API and recoverable error

```vive
module examples.api;

pub enum ParseError { Invalid, OutOfRange }

pub fn bounded(value: i64) -> Result[i64, ParseError] {
    if value < 0 {
        return Err(ParseError.Invalid);
    }
    if value > 10000 {
        return Err(ParseError.OutOfRange);
    }
    return Ok(value);
}

pub fn twice(value: i64) -> Result[i64, ParseError] {
    let valid = bounded(value)?;
    return Ok(valid * 2);
}
```

Agent risks: inventing a conversion, discarding Err, or changing error cases during refactoring. Tests use independent expected alternatives. Adding a new enum case must expose non-exhaustive matches.

## Resource lifetimes

The complete accepted/rejected SSH examples and error/close/cancellation policy are in [the SSH study](07-resources-and-ssh.md). A driver that consumes a connected session during authentication must clean or return that owner on failure. `using` is an obligation boundary, not a promise of remote network completion.

## Parallel ownership transfer

```vive
module examples.parallel;
import std.tasks;

pub async fn pair(left: i64, right: i64) -> Result[i64, tasks.Error] !{spawn, alloc} {
    var answer = 0;
    scope group {
        let a = spawn group move [left] { return left * left; };
        let b = spawn group move [right] { return right * right; };
        let first = (await a)?;
        let second = (await b)?;
        answer = first + second;
    }
    return Ok(answer);
}
```

Parentheses explicitly apply `?` to the result of awaiting the task. Captured scalars are copy-safe; resource captures transfer ownership. No child may capture `&mut answer`. Tasks must join before the enclosing scope releases resources.

Agent risks: confusing async with parallel CPU work, borrowing mutable parent state, or silently detaching a child. Tests must force child failure, cancellation and backpressure. This runtime example is unimplemented.

## Multi-file maintenance

```vive
module domain.ids;
import std.bytes;

pub struct DocumentId {
    pub bytes: Bytes;
}

pub fn same(left: &DocumentId, right: &DocumentId) -> bool {
    return bytes.equal(&left.bytes, &right.bytes);
}
```

Required edit protocol: change the exported signature in the defining module, retrieve affected interface summaries, update all callers against a source revision, run dependent checks and independent behavior fixtures. A private implementation change should not invalidate unrelated callers; an exported resource/effect change must invalidate them. Agents must not update only the first textual occurrence or treat a stale symbol edit as accepted.

## Deliberately rejected patterns

Implicit `null`, string-to-number conversion, mutation through a shared reference, ownership duplication, unmatched enum alternatives, discarded must-finalize resources, undeclared I/O, an unbounded detached task, and a foreign pointer labeled safe without validation all need explicit diagnostics. Source-level rejection for these patterns remains unrun; the separate IR checker covers only its documented finite resource cases.
