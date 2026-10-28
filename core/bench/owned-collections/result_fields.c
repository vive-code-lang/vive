#include <assert.h>

int main(void) {
    uint64_t marker = 37;
    for (uint64_t mode = 0; mode <= 1 + RECURSIVE; ++mode) {
        bool takes = mode == 0 || (RECURSIVE && mode == 2);
        uint64_t value = UINT64_MAX;
        assert(vive_results(mode, &value) && value == (takes ? mode : mode + 10));
        uint64_t *backing = malloc(sizeof *backing);
        assert(backing);
        *backing = 53;
        vv_owner source = {backing, 1};
        RECORD out = {.f0 = {&marker, 7}};
        uint64_t input = mode;
        bool ok = WORKER(&source, MODE(input), &out);
        assert(ok == takes && input == (mode == 2 ? 0 : mode));
        if (ok) {
            assert(out.f0.data == backing && out.f0.len == 1);
            assert(*(uint64_t *)out.f0.data == 53);
            vv_owner_drop(&out.f0);
        } else {
            assert(out.f0.data == &marker && out.f0.len == 7);
            assert(source.data == backing && source.len == 1);
            assert(*(uint64_t *)source.data == 53);
            vv_owner_drop(&source);
        }
    }
}
