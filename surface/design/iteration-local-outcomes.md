# Report both read and cleanup failures

A read and its cleanup can both fail. The [reader loop](iteration-local-owners.md) returns the read error in that case. To let the caller inspect both codes, give the enclosing function a named result with a two-field alternative. The program still closes each acquired reader before it leaves the iteration. [Report source](../tests/resources/iteration-local-outcomes/sources.py) · [Ownership rule](../spec/SPEC.md#s-owner-014)

```vive
pub sum Report { Ok(Total), Read(Code), Cleanup(Code), Both(Code,Code), Open(Code) }
```

On a read failure, `code` holds the read error and `h` is still live. This match consumes `h` on either exit of `close_reader`. Both branches can therefore return immediately.

```vive
match close_reader(h) {
    Ok(_) => { return Read(code); }
    Err(cause) => { return Both(code,cause); }
}
```

## What the caller receives

The native value wrapper stores the zero-based tag, then the payload words in declaration order. The widest arm, `Both`, has two fields, so every report uses three words. The wrapper zeroes the unused second field for the other arms. [Value transport](../spec/SPEC.md#s-record-006) · [Literal cases](../tests/resources/iteration-local-outcomes/CASES.json)

| Reader history | Surface result | Native words |
| --- | --- | --- |
| Three reads sum to 6 | `Ok(6)` | `[0,6,0]` |
| Read fails, close succeeds | `Read(6)` | `[1,6,0]` |
| Read succeeds, close fails | `Cleanup(7)` | `[2,7,0]` |
| Read and close fail | `Both(6,7)` | `[3,6,7]` |
| Open fails | `Open(5)` | `[4,5,0]` |

The wrapper reports successful publication for all five rows. In the sixth case a domain check traps while the handle is live. Cleanup consumes the reader and returns code 7, the wrapper returns false, and all three caller words keep their initial values.

## Development checkpoint

The historical study reused five reader histories and added the simultaneous failure. Its reference and native runs cover counted and unrolled loops. The while form was checked through Core admission. The component tests also exercise nested outcomes and record payloads. [Study contract](../tests/resources/iteration-local-outcomes/CONTRACT.md) · [Qualification and corrections](../../docs/research/results/iteration-local-outcomes-linux-20261117.json) · [Component tests](../tests/component/test_iteration_local_outcomes.py) · [Original design](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/iteration-local-outcomes.md)
