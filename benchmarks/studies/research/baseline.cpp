// Checked i64 sum of squares. This control uses the same two public roots and
// overflow boundary as the prototype, and has no C++ runtime dependency.
using Word = long long;

extern "C" Word bl_fn_square(Word n) {
    if (n < -3037000499LL || n > 3037000499LL) __builtin_trap();
    return n * n;
}

extern "C" Word bl_fn_kernel(Word n) {
    Word total = 0;
    for (Word i = 0; i < n; ++i) {
        Word value = bl_fn_square(i);
        if (total > __LONG_LONG_MAX__ - value) __builtin_trap();
        total += value;
    }
    return total;
}
