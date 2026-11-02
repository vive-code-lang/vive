// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstdint>

extern "C" bool cpp_db_head_compose(std::uint64_t slot, std::uint64_t first, std::uint64_t absent,
        std::uint64_t ahead, std::uint64_t live, std::uint64_t *source) {
    if (!first) { *source = slot; return true; }
    const std::uint64_t next[] = {absent, ahead, live};
    if (first > 3) return false;
    *source = next[first - 1] ? first : 0;
    return true;
}
