# Writing your first Vive program

Start with a loop that adds the integers from 1 through `n`. Then write
the same calculation as a formula and find the largest intermediate value
it needs. Follow the [build instructions](../README.md#run-a-program)
and run the commands from the checkout root.

## Trace the loop

The [example](../surface/spec/examples/sum.vive) accepts counts from 0
through 20. In `0..=20`, both endpoints are included. The largest sum
is 210.

<!-- vive:check -->
```vive
pub domain Count = 0..=20
pub domain Total = 0..=210

pub fn sum_to(n:Count):Total
  i:Count := 0
  total:Total := 0
  while i < n
    i += 1
    total += Total(i)
  return total
```

The local `i` has type `Count` and starts at zero. Each iteration adds
one to `i`, converts it to a `Total` and adds it to `total`. When `n`
is 3, the successive totals are 1, 3 and 6. When `n` is zero the loop
does nothing and the function returns zero.

<!-- vive:run -->
```sh
./vive check surface/spec/examples/sum.vive
./vive api surface/spec/examples/sum.vive --entry sum_to
```

The checker reports one procedure. In the API, `domains` gives the
inclusive bounds of `Count` and `Total`. Run the public function with
an input in that range.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/sum.vive --entry sum_to --inputs 3
```

```json
{"status":"ok","result":6}
```

Try 21. The command reports `S_INPUT` and exits with status 2 because
the input is outside `Count`. The function never starts.

<!-- vive:run exit=2 -->
```sh
./vive run surface/spec/examples/sum.vive --entry sum_to --inputs 21
```

## Write the sum as a formula

The sum is `n * (n + 1) / 2`. At the largest input, `n + 1` exceeds
`Count` and `20 * 21` exceeds `Total`. Use `Product` to hold values
through 420. After division, `Total(...)` checks that the result fits.
If the conversion refuses, `sum_to` returns an error.

<!-- vive:run -->
```sh
lesson=$(mktemp -d)
cat > "$lesson/sum.vive" <<'VIVE'
pub domain Count = 0..=20
pub domain Total = 0..=210
domain Product = 0..=420

pub fn sum_to(n:Count):Total
  x := Product(n)
  return Total(x * (x + 1) / 2)
VIVE
./vive run "$lesson/sum.vive" --entry sum_to --inputs 20
```

```json
{"status":"ok","result":210}
```

## Find the first product that exceeds its domain

In the same shell, `echo "$lesson/sum.vive"` shows the path to your
copy. Change `Product` to `0..=210` and save the file. Try the two
inputs on either side of the limit.

```sh
./vive check "$lesson/sum.vive"
./vive run "$lesson/sum.vive" --entry sum_to --inputs 14
./vive run "$lesson/sum.vive" --entry sum_to --inputs 15
```

Both inputs fit `Count`. For 14, the product is 210 and the result is
105. For 15, the product would be 240. The checked multiplication fails
before division. The command reports `{"status":"err","result":null}`
for the function’s failure exit. Restore `Product = 0..=420` and run
the last command again to get 120.

To build this function as an executable or give a host program a callable entry, follow the [build and export guide](../surface/BUILDING.md). For the language rules behind the loop, read the [annotated source example](../surface/spec/SPEC.md#a-complete-source-example).
