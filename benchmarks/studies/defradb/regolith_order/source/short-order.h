static inline int vv_screen_order(const uint8_t *a, const uint8_t *b, size_t n) {
    if (n >= 8) {
        int first = __builtin_memcmp(a, b, 8);
        if (first || n == 8) return first;
#if SHORT_LIMIT >= 32
        if (n > 16 && n <= 32) {
            int next = __builtin_memcmp(a + 8, b + 8, 8);
            if (next) return next;
            next = __builtin_memcmp(a + n - 16, b + n - 16, 8);
            if (next) return next;
            return __builtin_memcmp(a + n - 8, b + n - 8, 8);
        }
#endif
        if (n <= 16) return __builtin_memcmp(a + n - 8, b + n - 8, 8);
        return (memcmp)(a + 8, b + 8, n - 8);
    }
    if (n >= 4) {
        int first = __builtin_memcmp(a, b, 4);
        if (first || n == 4) return first;
        return __builtin_memcmp(a + n - 4, b + n - 4, 4);
    }
    if (n >= 2) {
        int first = __builtin_memcmp(a, b, 2);
        if (first || n == 2) return first;
    }
    return n ? (int)a[n-1] - (int)b[n-1] : 0;
}
