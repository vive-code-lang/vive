# Run a child task alongside foreground work

Use a scope when two computations can start from the same inputs and the caller needs both results. In this example, `right` runs as a child and `left` runs in the foreground. The caller declares its launch capability with `!{spawn}` and returns a `Result` whose error domain contains only zero. [Complete ordered example](../tests/concurrency/scalar-pair/ordered.vive) · [Scoped task rule](../spec/SPEC.md#s-task-001)

```vive
pub run(n:Wide,m:Wide,seed:Wide)->Result[Wide,SpawnError] !{spawn} {
    scope jobs {
        child := (spawn jobs { return right(m,seed); })?;
        foreground := left(n,seed);
        background := await child;
        return Ok(foreground*2+background);
    }
}
```

## When the caller can use each result

1. Before launch, the compiler arranges a separate scalar snapshot for each worker argument. Both workers receive the original `seed`. A trap preparing the captures starts neither worker.
2. If the launch is refused, `?` returns `Err(0)` and skips the foreground. After a successful launch the caller runs `left` while `right` can make progress.
3. The scope joins the started work before running its continuation. A worker trap makes the caller trap after the join. On success, `await child` consumes the observation and yields the result of `right`. Each ordinary path must consume the observation exactly once.

For `run(0,2,4)`, `left` returns 4 and `right` returns 7. The result is `Ok(15)` because the caller computes `4*2+7`. Swapping the results would give 18. The earlier example used addition alone, which made this routing error invisible. [Original pair](../tests/concurrency/scalar-pair/source.vive) · [Ordered expectation](../tests/concurrency/scalar-pair/ORDERED.json)

## Larger groups

Each `spawn` can fail independently. With two children, a refusal of the second launch still requires joining the first. If that child traps, the trap takes precedence. Otherwise the caller returns the launch error. Use the group example for several result types and the window example for children editing adjacent parts of one byte buffer. [Group](../tests/concurrency/scopes/source.vive) · [Windows](../tests/concurrency/scopes/partition.vive) · [Window rule](../spec/SPEC.md#s-task-002) · [Launch and join tests](../tests/component/test_scoped_tasks.py)

The original scalar-pair qualification records its own worker values, traps and injected native launch refusal. The separate joined-control study exercises branches and loops after the observation has been consumed. [Pair qualification](../tests/concurrency/scalar-pair/QUALIFIED.json) · [Joined control](../tests/concurrency/joined-control/README.md) · [Original design](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/bounded-scoped-pair.md)
