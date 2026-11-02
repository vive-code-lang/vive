#include <algorithm>
#include <cstddef>
#include <cstdint>

extern "C" void cpp_stable_child(std::uint64_t *begin, std::size_t length, bool reverse) {
    std::stable_sort(begin, begin + length, [reverse](std::uint64_t left, std::uint64_t right) {
        return reverse ? (left >> 32) > (right >> 32) : (left >> 32) < (right >> 32);
    });
}
