#include <cstdint>
#include <cstdlib>
#include <cstring>

extern "C" void copy_input_words(std::uint64_t *, const std::uint64_t *, std::size_t);
extern "C" bool cpp_copy_entry(const std::uint64_t *src, std::size_t n, std::uint64_t *out) {
    if (!n || !src || !out || n > SIZE_MAX / sizeof(*src)) return false;
    auto *copy = static_cast<std::uint64_t *>(std::malloc(n * sizeof(*src)));
    if (!copy) return false;
    copy_input_words(copy, src, n);
    ++copy[0];
    if (n < 4) {
        auto *grown = static_cast<std::uint64_t *>(std::realloc(copy, 4 * sizeof(*src)));
        if (!grown) { std::free(copy); return false; }
        copy = grown;
        std::memset(copy + n, 0, (4 - n) * sizeof(*src));
    }
    copy[3] = copy[0];
    *out = copy[3];
    std::free(copy);
    return true;
}
