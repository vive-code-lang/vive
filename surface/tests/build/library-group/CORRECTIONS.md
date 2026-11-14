# Dependency declaration correction

The original packet at `8cdac0e74` declares its imported file as `group_values`
while the import names `values`. The existing checker correctly refuses this
with S_IMPORT before group production changes. The separate correction names
that module `values`, matching its existing path. The C consumer, 22 literal
assertions and production module rules remain unchanged.

The original Source baseline is saved in
`/tmp/vive-native-group-source-baseline.json`: plain check exits 0, imported
check exits 2. Preserve that first failure separately from later qualification.
