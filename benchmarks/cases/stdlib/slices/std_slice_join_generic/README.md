# Join nested word slices with generic per-item cloning

The historical template constructs the same rows and separator in each language, joins them into a reserved destination, then folds every output word. Both shapes contain 256 payload words. Varying row width changes the number of row and separator copies. The common clock starts after the rows and separator are built and stops before the digest or any destruction.

[Original workload and evidence](../../../../../core/bench/slice-join/README.md)
