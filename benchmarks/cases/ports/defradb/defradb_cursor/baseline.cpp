// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "borrowed_frame.hpp"

extern "C" bool cpp_defradb_cursor(const std::uint64_t *frame, std::size_t count,
                                  std::uint64_t *action) {
    if (!admits_word_frame(frame, count, 4, action)) return false;
    const auto populated = frame[0], state = frame[1], indexed = frame[2], buffered = frame[3];
    if (!populated) *action = indexed ? 0 : 1;
    else if (state == 0) *action = buffered ? 2 : 3;
    else if (state == 1) *action = 3;
    else return false;
    return true;
}
