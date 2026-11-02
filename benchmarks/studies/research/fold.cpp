// The host supplies little-endian records. LAYOUTS selects the number of
// distinct record layouts in this binary. Check the running total after each
// load so a later cancellation cannot hide a prefix overflow.
using Size = __SIZE_TYPE__;
using Word = long long;

static int fold_at(const unsigned char *data, Size len, unsigned kind, Word *out) {
    const Size offset = 8 * Size(kind);
    const Size stride = 16 + offset;
    if (len % stride) return 2;
    if (!data && len) return 4;
    Word sum = 0;
    for (Size base = 0; base < len; base += stride) {
        Word value;
        __builtin_memcpy(&value, data + base + offset, sizeof(value));
        if (__builtin_add_overflow(sum, value, &sum)) return 3;
    }
    *out = sum;
    return 0;
}

template <unsigned Kind>
static int select_layout(const unsigned char *data, Size len, unsigned kind, Word *out) {
    if (kind == Kind) return fold_at(data, len, Kind, out);
    if constexpr (Kind + 1 < LAYOUTS) return select_layout<Kind + 1>(data, len, kind, out);
    return 1;
}

extern "C" int fold(const unsigned char *data, Size len, unsigned kind, Word *out) {
    if (!out) return 4;
    if (kind >= LAYOUTS) return 1;
#ifdef SPECIALIZE
    return select_layout<0>(data, len, kind, out);
#else
    return fold_at(data, len, kind, out);
#endif
}
