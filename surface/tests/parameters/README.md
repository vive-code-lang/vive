# Copyable variant parameters

A `val` input gives the callee a private copy. In the
[checked client](checked.vive), `replace(work)?` changes that copy.
The caller can still pass its original `work` to `join`. In
`second(work, work)?`, editing the first parameter leaves the second
unchanged. A declared variant input supplies the expected type for
a bare tag and its payload.

After building the Core test tools, run both suites from the repository
root. The standalone replay needs a C compiler with address and
undefined behavior sanitizers. Set `CC` to select the compiler.

```sh
python3 -m unittest surface.tests.component.test_parameters surface.tests.component.test_outcome_inference
python3 -m surface.tests.parameters.holdouts
```

The first command tests the [176 original outcomes](cases.json), eight
[private helper cases](../inference/outcomes/cases.json) in both
declaration orders, and the later mixed-width inputs. Each program
converts the raw input words to its declared types. It projects a variant
into the original tag and payload words for comparison. A refused call
must leave every native output word untouched.

The second command runs the twelve [later cases](holdouts.py) with
Reference and native C at O0, O2 and with sanitizers. It also checks six
direct Reference calls without the word adapters.

The [original replay and program](https://github.com/vive-code-lang/vive/tree/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/parameters)
targeted a narrower draft. The [rejections](rejections.json) record the
old decisions about public and nested variant parameters. Typed public
and nested variants are supported. Private parameters require types.
The current negative cases cover missing contracts, tag arity, input
access and incompatible payload types.
