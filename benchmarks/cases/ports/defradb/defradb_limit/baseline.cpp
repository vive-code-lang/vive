// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "borrowed_frame.hpp"

extern "C" bool cpp_defradb_limit(const std::uint64_t *frame, std::size_t count,
                                 std::uint64_t *action) {
    if (!admits_word_frame(frame, count, 5, action)) return false;
    const auto bounded = frame[0], limit = frame[1], offset = frame[2];
    const auto row = frame[3], returned = frame[4];
    if (bounded && returned >= limit) *action = 0;
    else *action = row + 1 <= offset ? 1 : 2;
    return true;
}
