# Calls and tags with the same name

The [55 cases](cases.json) and [65 isolated cases](isolated/cases.json)
retain their original inputs and word outcomes. The typed clients declare
the private helpers' input contracts. In [unknown.vive](unknown.vive),
`accept` takes an `s.Report`, so `Value(n)` constructs its tag. In
[scalar.vive](scalar.vive), `Value(s.make(n)?)?` calls the private
procedure. Changing its name or moving it below a caller does not
change the tag.

After building the Core test tools, run these commands from the repository
root. Set `CC` to a C compiler with address and undefined behavior sanitizers.

```sh
python3 -m unittest surface.tests.component.test_inference_contexts
python3 -m surface.tests.inference.contexts.replay
```

The first command compares Reference and native outcomes, including a
renamed helper, a changed helper result and a rejected bare constructor.
The second runs the two original input sets at O0, O2 and with sanitizers.
Each client checks the input through `s.N` and projects a returned variant
into the tag and payload words in the case file. A refusal must leave each
native output word untouched. The adapter fixes this observation format
independently of the representation of a variant.

The [original sources](https://github.com/vive-code-lang/vive/tree/539f17782db7b1a034d9db102ba57f9be31d28ab/surface/tests/inference/contexts)
and [isolated sources](https://github.com/vive-code-lang/vive/tree/be58c27c8bf0c82656a968fd790cc54c55ef5adc/surface/tests/inference/contexts/isolated)
used inferred private inputs. The [historical receipts](../../retained_evidence/test_inference_context_evidence.py)
distinguish the former inline and shared strategies. The current replay
runs the checked procedures directly.
