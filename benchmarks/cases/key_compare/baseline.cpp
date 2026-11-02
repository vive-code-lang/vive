// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>

namespace {
bool admits_input(const std::uint8_t *data, std::size_t size,
                  std::uintptr_t output, std::uintptr_t output_last) {
    if (size == 0) return true;
    const auto first = reinterpret_cast<std::uintptr_t>(data);
    if (!data || size - 1 > UINTPTR_MAX - first) return false;
    return first + (size - 1) < output || first > output_last;
}
}

extern "C" bool cpp_key_compare(const std::uint8_t *left, std::size_t left_size,
                                const std::uint8_t *right, std::size_t right_size,
                                std::uint64_t *order) {
    const auto output = reinterpret_cast<std::uintptr_t>(order);
    if (!order || sizeof(*order) - 1 > UINTPTR_MAX - output) return false;
    const auto output_last = output + sizeof(*order) - 1;
    if (!admits_input(left, left_size, output, output_last) ||
        !admits_input(right, right_size, output, output_last)) return false;

    const auto shared = std::min(left_size, right_size);
    int relation = shared == 0 ? 0 : std::memcmp(left, right, shared);
    if (relation == 0) relation = (left_size > right_size) - (left_size < right_size);
    *order = 1 + (relation > 0) - (relation < 0);
    return true;
}
