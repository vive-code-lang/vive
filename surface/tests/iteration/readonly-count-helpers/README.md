# Read-only count helper integration

The caller lends a vector to a helper that searches a prefix. The helper returns a hit, an absent result or a read failure. If the requested endpoint exceeds the vector length, a hit at an earlier valid index succeeds, while a reached out-of-bounds read fails. The caller can still mutate and drain the vector after the helper returns. [Ten expected histories](CASES.json) · [Iteration rules](../../../spec/SPEC.md#s-iter-004)

Run the [typed search](current.vive) after `./dev build`. The test replays
all ten manual cases through Reference and C for both loop forms. The
native observer checks result words, allocation sizes, release order
and remaining live blocks. Two negative clients try to modify or drop
the borrowed vector. A chain of twelve readers also returns the first
hit without reading a later out-of-bounds index.

```sh
python3 -m unittest surface.tests.component.test_count_resource_views
```

The original runtime replay pins the source, vector provider, model, observer and tools. It compares both loop forms with inline and shared calls. The caller pops the remaining contents, checks their order and finalizes its owner once. At `55e9df605` the replay produced 40 Reference and 80 native O0/O2 observations from the ten inputs. The runner prepares inputs by default. Use `--execute` with the recorded pins for the historical execution. [Run summary and source pins](QUALIFIED.md) · [Input manifest](INPUTS.json) · [Historical reproduction command](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/iteration/readonly-count-helpers/README.md)
