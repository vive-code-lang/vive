# Write your first Surface program

Start with a function that adds the integers from 1 through `n`. Run its loop, then write a version that computes the same sum in a single expression. You’ll use numeric domains to describe how large each value can get.

Follow the [checkout and build instructions](../README.md#run-a-program) to install the prerequisites and run `./dev build`. Keep your shell at the checkout root throughout the lesson.

## Trace the loop

The [example module](../surface/spec/examples/sum.vive) defines `Count` as `0..20` and `Total` as `0..210`. Both endpoints are included. Its public function takes a `Count` and returns a `Total`.

```vive
pub sum_to(n: Count) -> Total {
    i := 0;
    total := 0;
    while i < n {
        i = i + 1;
        total = total + Total(i);
    }
    return total;
}
```

`i := 0` and `total := 0` introduce local variables. The compiler infers that `i` is a `Count` from the comparison `i < n` and that `total` is a `Total` from the return. Inside the loop, `=` updates a variable. Each iteration increments `i` and adds `Total(i)` to the running sum. The explicit conversion gives both operands of the addition the same domain.

Check that the function body agrees with its declared types.

<!-- vive:run -->
```sh
./surface/vive check surface/spec/examples/sum.vive
```

```json
{"status":"checked","profile":"scalar-0","functions":1,"core_admission":"not-run"}
```

The `core_admission` field tells you that `check` stopped after analyzing the Surface source. `run` lowers it to Core, checks the resulting program and executes it. `--entry` selects the public function and `--inputs` supplies its arguments as a JSON array in parameter order. For `n = 3`, the loop adds 1, 2 and 3. The successive totals are 1, 3 and 6.

<!-- vive:run -->
```sh
./surface/vive run surface/spec/examples/sum.vive --entry sum_to --inputs '[3]'
```

```json
{"value":6,"status":"ok"}
```

Try 21, one past the largest `Count`. The input violates the contract before the loop starts. This command prints a trap and exits with status 1.

<!-- vive:run exit=1 -->
```sh
./surface/vive run surface/spec/examples/sum.vive --entry sum_to --inputs '[21]'
```

```json
{"status":"trap"}
```

## Write the sum as a formula

The sum is `n * (n + 1) / 2`. At the largest input, `n + 1` is already outside `Count`, and `20 * 21 = 420` exceeds `Total`. Give the arithmetic its own domain, `Product`. Convert `n` to `Product` before adding 1 and convert the quotient to `Total` after dividing by 2.

This shell block writes the new module to `sum.vive` in a fresh directory and runs it at the upper bound.

<!-- vive:run -->
```sh
lesson=$(mktemp -d)
cat > "$lesson/sum.vive" <<'VIVE'
module lesson.triangle;

domain Count = 0..20;
domain Total = 0..210;
domain Product = 0..420;

pub sum_to(n: Count) -> Total {
    x := Product(n);
    return Total(x * (x + 1) / 2);
}
VIVE
./surface/vive run "$lesson/sum.vive" --entry sum_to --inputs '[20]'
```

```json
{"value":210,"status":"ok"}
```

## Find the first input that traps

Run `echo "$lesson/sum.vive"` in the same shell to get the path to your copy. Open it in your editor, change the `Product` range to `0..210` and save. Which input first makes the product too large? Test your prediction.

```sh
./surface/vive check "$lesson/sum.vive"
./surface/vive run "$lesson/sum.vive" --entry sum_to --inputs '[14]'
./surface/vive run "$lesson/sum.vive" --entry sum_to --inputs '[15]'
```

The type check succeeds. For 14, the product is exactly 210 and the function returns 105. For 15, the product is 240 and the multiplication traps before division. Restore `Product = 0..420` and run the last command again to get 120.

To build this function as an executable or give a host program a callable entry, follow the [build and export guide](../surface/BUILDING.md). For the language rules behind the loop, read the [annotated source example](../surface/spec/SPEC.md#a-complete-source-example).
