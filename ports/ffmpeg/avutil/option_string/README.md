# AVOption string parsing

`av_opt_get_key_value` and `av_opt_set_from_string` share the explicit key scanner.
A named key ends shorthand use for the rest of the string. The older
`av_set_options_string` accepts quoted keys and searches child objects.
Both setters keep successful assignments when a later pair fails.
[Parser](option.vive) · [Key scanner](key.vive)

The parser borrows its input for one clause and returns owned tokens before
calling a setter. FFmpeg resolves the destination object and option once.
For a later clause, Surface checks whether the remaining text, either
separator, or a still-usable shorthand name occupies storage the selected
setter can change. It copies only those inputs. A borrowed pointer table
is copied separately if the setter can release the table itself. Short copies
stay in local storage, and the parser releases heap copies on every exit.
[Input ownership](input.vive) · [FFmpeg field layouts](optstr_storage.h)

The package also repairs the FFmpeg 8.1.1 element size for arrays of binary
options. Each element contains a data pointer followed by its signed byte
length. The scalar field layout is identical. The standalone regression covers
typed insertion and retrieval, deep copying, rejected replacement and clearing.
Its `parser` argument also exercises a source in a binary-array element through
both public setters. [Upstream repair](binary-array-layout.patch) · [Public regression](binary_array.c)

Run the original FATE test and the public API comparisons from a combined build.
In this example `B` contains its `stock`, `vive` and `link` directories.

```sh
make -C "$B/vive" fate-opt
set --
for library in "$B"/link/libvive_*.a; do
  set -- "$@" --library "$library"
done
python3 ports/ffmpeg/avutil/options_check.py --stock "$B/stock" --vive "$B/vive" \
  --work "$B/option-checks" "$@"
```

The lifetime comparisons give stock FFmpeg independent input storage and
give the Surface parser the original borrowed arguments. They compare the
return code, diagnostic text and option values after successful and failed
assignments. [Lifetime cases](lifetime.c)
